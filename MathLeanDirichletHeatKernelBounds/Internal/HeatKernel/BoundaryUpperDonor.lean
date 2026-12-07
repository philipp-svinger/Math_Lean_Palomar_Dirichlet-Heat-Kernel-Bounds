/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.BoundaryDonorProfile
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Scalar profile and boundary-factor comparisons for the upper-bound donor
steps. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

private theorem min_one_le_mul_min_one
    {a b K : ℝ} (hK : 1 ≤ K) (hab : a ≤ K * b) :
    min 1 a ≤ K * min 1 b := by
  by_cases hb : 1 ≤ b
  · calc
      min 1 a ≤ 1 := min_le_left _ _
      _ ≤ K := hK
      _ = K * min 1 b := by rw [min_eq_left hb]; ring
  · have hb' : b < 1 := lt_of_not_ge hb
    calc
      min 1 a ≤ a := min_le_right _ _
      _ ≤ K * b := hab
      _ = K * min 1 b := by rw [min_eq_right hb'.le]

/-- On the donor cylinder, the exact whole-space profile is controlled by
the profile at the final time and center. The constant depends only on `d`
and `s`; the comparison uses the max formula for the profile and the triangle
inequality. -/
theorem wholeSpace_heat_kernel_profile_boundary_donor_upper
    {d : ℕ} {s ell t : ℝ}
    (hs : 0 < s) (hell : 0 < ell)
    (ht : ell / 2 ≤ t ∧ t ≤ ell)
    {x₀ w y : Space d}
    (hMove : dist x₀ w ≤ 2 * ell ^ (1 / (2 * s))) :
    wholeSpaceHeatKernelProfile s t w y ≤
      (2 * 2 ^ (1 / (2 * s)) + 1) ^ ((d : ℝ) + 2 * s) *
        wholeSpaceHeatKernelProfile s ell x₀ y := by
  let e : ℝ := 1 / (2 * s)
  let q : ℝ := (d : ℝ) + 2 * s
  let K : ℝ := 2 ^ e
  let D : ℝ := 2 * K + 1
  let Lt : ℝ := t ^ e
  let Lell : ℝ := ell ^ e
  let Mt : ℝ := max Lt ‖w - y‖
  let Mell : ℝ := max Lell ‖x₀ - y‖
  let C : ℝ := D ^ q
  have he : 0 < e := by
    dsimp [e]
    positivity
  have hq : 0 < q := by
    dsimp [q]
    positivity
  have htpos : 0 < t := (half_pos hell).trans_le ht.1
  have hLt : 0 < Lt := by
    dsimp [Lt]
    exact Real.rpow_pos_of_pos htpos _
  have hLell : 0 < Lell := by
    dsimp [Lell]
    exact Real.rpow_pos_of_pos hell _
  have hK : 0 < K := by
    dsimp [K]
    exact Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _
  have hKone : 1 ≤ K := by
    dsimp [K]
    simpa only [Real.one_rpow] using
      (Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 1)
        (by norm_num : (1 : ℝ) ≤ 2) he.le)
  have hKId : K * (1 / 2 : ℝ) ^ e = 1 := by
    dsimp [K]
    rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2)
      (by norm_num : (0 : ℝ) ≤ (1 / 2 : ℝ))]
    rw [show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, Real.one_rpow]
  have hHalfScale : (ell / 2) ^ e = (1 / 2 : ℝ) ^ e * Lell := by
    calc
      (ell / 2) ^ e = ((1 / 2 : ℝ) * ell) ^ e := by congr 1; ring
      _ = (1 / 2 : ℝ) ^ e * ell ^ e :=
        Real.mul_rpow (by norm_num) hell.le
      _ = (1 / 2 : ℝ) ^ e * Lell := rfl
  have hHalfTime : (ell / 2) ^ e ≤ Lt := by
    dsimp [Lt]
    exact Real.rpow_le_rpow (by positivity) ht.1 he.le
  have hLellK : Lell ≤ K * Lt := by
    have hScaled : (1 / 2 : ℝ) ^ e * Lell ≤ Lt := by
      rw [← hHalfScale]
      exact hHalfTime
    calc
      Lell = (K * (1 / 2 : ℝ) ^ e) * Lell := by rw [hKId]; ring
      _ = K * ((1 / 2 : ℝ) ^ e * Lell) := by ring
      _ ≤ K * Lt := mul_le_mul_of_nonneg_left hScaled hK.le
  have hMt : 0 < Mt := lt_of_lt_of_le hLt (le_max_left _ _)
  have hMell : 0 < Mell := lt_of_lt_of_le hLell (le_max_left _ _)
  have hMoveNorm : ‖x₀ - y‖ ≤ D * Mt := by
    have hTriangle : ‖x₀ - y‖ ≤ 2 * Lell + ‖w - y‖ := by
      rw [← dist_eq_norm x₀ y, ← dist_eq_norm w y]
      exact (dist_triangle x₀ w y).trans (add_le_add hMove le_rfl)
    calc
      ‖x₀ - y‖ ≤ 2 * Lell + ‖w - y‖ := hTriangle
      _ ≤ 2 * (K * Mt) + Mt := by
        exact add_le_add
          (mul_le_mul_of_nonneg_left
            (hLellK.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) hK.le))
            (by norm_num))
          (le_max_right _ _)
      _ = D * Mt := by dsimp [D, K]; ring
  have hLellD : Lell ≤ D * Mt := by
    have hKD : K ≤ D := by
      dsimp [D]
      linarith
    calc
      Lell ≤ K * Lt := hLellK
      _ ≤ K * Mt := mul_le_mul_of_nonneg_left (le_max_left _ _) hK.le
      _ ≤ D * Mt := mul_le_mul_of_nonneg_right hKD hMt.le
  have hMellBound : Mell ≤ D * Mt := max_le hLellD hMoveNorm
  have hD : 0 < D := by
    dsimp [D, K]
    positivity
  have hC : 0 < C := by
    dsimp [C]
    exact Real.rpow_pos_of_pos hD _
  have hMtPow : 0 < Mt ^ q := Real.rpow_pos_of_pos hMt _
  have hMellPow : 0 < Mell ^ q := Real.rpow_pos_of_pos hMell _
  have hMellPowLe : Mell ^ q ≤ C * Mt ^ q := by
    calc
      Mell ^ q ≤ (D * Mt) ^ q := Real.rpow_le_rpow hMell.le hMellBound hq.le
      _ = D ^ q * Mt ^ q := Real.mul_rpow hD.le hMt.le
      _ = C * Mt ^ q := rfl
  have hProfileT : wholeSpaceHeatKernelProfile s t w y = t / Mt ^ q := by
    simpa [Mt, Lt, e, q] using
      (wholeSpaceHeatKernelProfile_eq_div_max hs htpos w y)
  have hProfileEll : wholeSpaceHeatKernelProfile s ell x₀ y = ell / Mell ^ q := by
    simpa [Mell, Lell, e, q] using
      (wholeSpaceHeatKernelProfile_eq_div_max hs hell x₀ y)
  have hDenomCompare : ell / (C * Mt ^ q) ≤ ell / Mell ^ q :=
    div_le_div_of_nonneg_left hell.le hMellPow hMellPowLe
  have hScaleIdentity : C * (ell / (C * Mt ^ q)) = ell / Mt ^ q := by
    field_simp [ne_of_gt hC, ne_of_gt hMtPow]
  have hCoreCompare : ell / Mt ^ q ≤ C * (ell / Mell ^ q) := by
    calc
      ell / Mt ^ q = C * (ell / (C * Mt ^ q)) := hScaleIdentity.symm
      _ ≤ C * (ell / Mell ^ q) :=
        mul_le_mul_of_nonneg_left hDenomCompare hC.le
  calc
    wholeSpaceHeatKernelProfile s t w y = t / Mt ^ q := hProfileT
    _ ≤ ell / Mt ^ q := div_le_div_of_nonneg_right ht.2 hMtPow.le
    _ ≤ C * (ell / Mell ^ q) := hCoreCompare
    _ = (2 * 2 ^ (1 / (2 * s)) + 1) ^ ((d : ℝ) + 2 * s) *
        wholeSpaceHeatKernelProfile s ell x₀ y := by
      rw [hProfileEll]

/-- The explicit second-boundary factor at a donor time is controlled by its
value at the final time, uniformly for every nonnegative height. -/
theorem boundary_factor_scale_comparison
    {s ell t h : ℝ}
    (hs : 0 < s) (hell : 0 < ell)
    (ht : ell / 2 ≤ t ∧ t ≤ ell) (hh : 0 ≤ h) :
    (min (1 : ℝ) (h / t ^ (1 / (2 * s)))) ^ s ≤
      Real.sqrt 2 * (min (1 : ℝ) (h / ell ^ (1 / (2 * s)))) ^ s := by
  let e : ℝ := 1 / (2 * s)
  let K : ℝ := 2 ^ e
  let Lt : ℝ := t ^ e
  let Lell : ℝ := ell ^ e
  have he : 0 < e := by
    dsimp [e]
    positivity
  have htpos : 0 < t := (half_pos hell).trans_le ht.1
  have hLt : 0 < Lt := by
    dsimp [Lt]
    exact Real.rpow_pos_of_pos htpos _
  have hLell : 0 < Lell := by
    dsimp [Lell]
    exact Real.rpow_pos_of_pos hell _
  have hK : 0 < K := by
    dsimp [K]
    exact Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _
  have hKone : 1 ≤ K := by
    dsimp [K]
    simpa only [Real.one_rpow] using
      (Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 1)
        (by norm_num : (1 : ℝ) ≤ 2) he.le)
  have hKId : K * (1 / 2 : ℝ) ^ e = 1 := by
    dsimp [K]
    rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2)
      (by norm_num : (0 : ℝ) ≤ (1 / 2 : ℝ))]
    rw [show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, Real.one_rpow]
  have hHalfScale : (ell / 2) ^ e = (1 / 2 : ℝ) ^ e * Lell := by
    calc
      (ell / 2) ^ e = ((1 / 2 : ℝ) * ell) ^ e := by congr 1; ring
      _ = (1 / 2 : ℝ) ^ e * ell ^ e :=
        Real.mul_rpow (by norm_num) hell.le
      _ = (1 / 2 : ℝ) ^ e * Lell := rfl
  have hHalfTime : (ell / 2) ^ e ≤ Lt := by
    dsimp [Lt]
    exact Real.rpow_le_rpow (by positivity) ht.1 he.le
  have hRatio : h / Lt ≤ K * (h / Lell) := by
    have hden : (1 / 2 : ℝ) ^ e * Lell ≤ Lt := by
      rw [← hHalfScale]
      exact hHalfTime
    have hInv : ((1 / 2 : ℝ) ^ e)⁻¹ = K := by
      have ha : 0 < (1 / 2 : ℝ) ^ e :=
        Real.rpow_pos_of_pos (by norm_num) e
      calc
        ((1 / 2 : ℝ) ^ e)⁻¹ =
            (K * (1 / 2 : ℝ) ^ e) * ((1 / 2 : ℝ) ^ e)⁻¹ := by
          rw [hKId]
          ring
        _ = K := by
          field_simp [ne_of_gt ha]
    calc
      h / Lt ≤ h / ((1 / 2 : ℝ) ^ e * Lell) :=
        div_le_div_of_nonneg_left hh
          (mul_pos (Real.rpow_pos_of_pos (by norm_num) e) hLell) hden
      _ = K * (h / Lell) := by
        calc
          h / ((1 / 2 : ℝ) ^ e * Lell) =
              h * (((1 / 2 : ℝ) ^ e)⁻¹ * Lell⁻¹) := by
            rw [div_eq_mul_inv, mul_inv]
          _ = h * (K * Lell⁻¹) := by rw [hInv]
          _ = K * (h / Lell) := by rw [div_eq_mul_inv]; ring
  have hMinCompare :
      min 1 (h / Lt) ≤ K * min 1 (h / Lell) :=
    min_one_le_mul_min_one hKone hRatio
  have hMinTNonneg : 0 ≤ min 1 (h / Lt) :=
    le_min (by norm_num) (div_nonneg hh hLt.le)
  have hMinEllNonneg : 0 ≤ min 1 (h / Lell) :=
    le_min (by norm_num) (div_nonneg hh hLell.le)
  have hKpow : K ^ s = Real.sqrt 2 := by
    change (2 ^ e) ^ s = Real.sqrt 2
    calc
      (2 ^ e) ^ s = 2 ^ (e * s) :=
        (Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2) e s).symm
      _ = 2 ^ (1 / 2 : ℝ) := by
        congr 1
        dsimp [e]
        field_simp [ne_of_gt hs]
      _ = Real.sqrt 2 := (Real.sqrt_eq_rpow _).symm
  calc
    (min 1 (h / Lt)) ^ s ≤ (K * min 1 (h / Lell)) ^ s :=
      Real.rpow_le_rpow hMinTNonneg hMinCompare hs.le
    _ = Real.sqrt 2 * (min 1 (h / Lell)) ^ s := by
      rw [Real.mul_rpow hK.le hMinEllNonneg, hKpow]
    _ = Real.sqrt 2 * (min 1 (h / ell ^ (1 / (2 * s)))) ^ s := by
      simp [Lell, e]

end MathLeanDirichletHeatKernelBounds.Internal.HeatKernel
