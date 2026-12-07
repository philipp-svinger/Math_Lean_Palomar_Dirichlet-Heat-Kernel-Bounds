/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Interior.UnitPositiveCaccioppoliInputs
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! Scaling of the short-jump local energy coefficients. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

open Set Interior

/-- The two nested time radii in the normalized cylinder have a separation
comparable to the separation of their spatial radii. -/
theorem shortJump_time_radius_gap_exists {s : ℝ} (hs : 0 < s) :
    ∃ c : ℝ, 0 < c ∧ ∀ r R : ℝ, 1 / 2 ≤ r → r < R → R ≤ 1 →
      c * (R - r) ≤ R ^ (2 * s) - r ^ (2 * s) := by
  let p := 2 * s
  let m := max (p - 1) 0
  have hp : 0 < p := mul_pos zero_lt_two hs
  have hm : 0 ≤ m := le_max_right _ _
  refine ⟨p * (1 / 2 : ℝ) ^ m, mul_pos hp (Real.rpow_pos_of_pos (by norm_num) _), ?_⟩
  intro r R hr hlt hR
  have hr0 : 0 < r := lt_of_lt_of_le (by norm_num) hr
  have hcont : ContinuousOn (fun x : ℝ => x ^ p) (Icc r R) :=
    (continuous_id.rpow_const (fun _ => Or.inr hp.le)).continuousOn
  have hderiv : ∀ x ∈ Ioo r R, HasDerivAt (fun y : ℝ => y ^ p)
      (p * x ^ (p - 1)) x := fun x hx =>
    Real.hasDerivAt_rpow_const (Or.inl (hr0.trans hx.1).ne')
  obtain ⟨x, hx, hSlope⟩ := exists_hasDerivAt_eq_slope _ _ hlt hcont hderiv
  have hx0 := hr0.trans hx.1
  have hx1 := hx.2.le.trans hR
  have hxhalf : (1 / 2 : ℝ) ≤ x := hr.trans hx.1.le
  have hbase : (1 / 2 : ℝ) ^ m ≤ x ^ (p - 1) :=
    (Real.rpow_le_rpow (by norm_num) hxhalf hm).trans
      (Real.rpow_le_rpow_of_exponent_ge hx0 hx1 (le_max_left _ _))
  have hLower := mul_le_mul_of_nonneg_left hbase hp.le
  change p * (1 / 2 : ℝ) ^ m * (R - r) ≤ R ^ p - r ^ p
  exact (le_div_iff₀ (sub_pos.mpr hlt)).mp (hLower.trans_eq hSlope)

/-- The physical energy coefficients have a common factor equal to the
inverse time scale. The far coefficient also contains the local tail height. -/
theorem shortJump_local_coefficient_bounds_exist {d : ℕ} {s : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) {C F : ℝ} (hC : 0 < C) (hF : 0 < F) :
    ∃ A : ℝ, 0 < A ∧ ∀ L ρ r R : ℝ, 0 < L → 0 < ρ →
      1 / 2 ≤ r → r < R → R ≤ 1 → ∀ M : ℝ, 0 ≤ M →
      let gap := L * R - L * r
      let dt := (L * R) ^ (2 * s) - (L * r) ^ (2 * s)
      let scale := L ^ (-2 * s) * (R - r) ^ (-((d : ℝ) + 2))
      let tailHeight := ρ ^ ((d : ℝ) / 2) * L ^ (-(d : ℝ)) * M
      1 / (2 * dt) + C * gap ^ (-2 * s) ≤ A * scale ∧
      F * gap ^ (-((d : ℝ) + 2 * s)) * ρ ^ ((d : ℝ) / 2) * M ≤
        A * scale * tailHeight := by
  obtain ⟨c, hc, hTime⟩ := shortJump_time_radius_gap_exists hs
  refine ⟨1 / (2 * c) + C + F, by positivity, ?_⟩
  intro L ρ r R hL hρ hr hlt hR M hM gap dt scale tailHeight
  let A₀ := 1 / (2 * c)
  let m := (d : ℝ) + 2
  let p := 2 * s
  have hp : 0 < p := mul_pos zero_lt_two hs
  have hr0 : 0 < r := lt_of_lt_of_le (by norm_num) hr
  have hR0 := hr0.trans hlt
  have hg : 0 < R - r := sub_pos.mpr hlt
  have hg1 : R - r ≤ 1 := by linarith only [hr, hR]
  have hAEq : 1 / (2 * c) + C + F = A₀ + C + F := rfl
  have hGap : gap = L * (R - r) := (mul_sub _ _ _).symm
  have hdtEq : dt = L ^ p * (R ^ p - r ^ p) := by
    dsimp only [dt]
    rw [Real.mul_rpow hL.le hR0.le, Real.mul_rpow hL.le hr0.le, mul_sub]
  have hdtLower : L ^ p * (c * (R - r)) ≤ dt :=
    hdtEq ▸ mul_le_mul_of_nonneg_left (hTime r R hr hlt hR) (Real.rpow_nonneg hL.le _)
  have hdt0 : 0 < L ^ p * (c * (R - r)) :=
    mul_pos (Real.rpow_pos_of_pos hL _) (mul_pos hc hg)
  have hScale : 0 ≤ scale := mul_nonneg (Real.rpow_nonneg hL.le _) (Real.rpow_nonneg hg.le _)
  have hdomTime : (R - r) ^ (-1 : ℝ) ≤ (R - r) ^ (-m) :=
    Real.rpow_le_rpow_of_exponent_ge hg hg1 (by
      dsimp only [m]
      linarith only [Nat.cast_nonneg (α := ℝ) d])
  have hdom := unit_positiveLevel_gap_powers_le (d := d) s hs₁ r R hr hlt hR
  have hTimeBound : 1 / (2 * dt) ≤ A₀ * scale := by
    calc
      _ ≤ 1 / (2 * (L ^ p * (c * (R - r)))) :=
        one_div_le_one_div_of_le (mul_pos zero_lt_two hdt0)
          (mul_le_mul_of_nonneg_left hdtLower zero_le_two)
      _ = A₀ * (L ^ (-p) * (R - r) ^ (-1 : ℝ)) := by
        rw [Real.rpow_neg hL.le, Real.rpow_neg_one]
        dsimp only [A₀]
        simp only [div_eq_mul_inv, one_mul, mul_inv_rev]
        ring
      _ ≤ A₀ * scale := by
        dsimp only [scale, p, m] at *
        rw [show -(2 * s) = -2 * s by ring]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hdomTime (Real.rpow_nonneg hL.le _))
          (one_div_nonneg.mpr (mul_nonneg zero_le_two hc.le))
  have hNear : C * gap ^ (-2 * s) ≤ C * scale := by
    rw [hGap, Real.mul_rpow hL.le hg.le]
    apply mul_le_mul_of_nonneg_left _ hC.le
    exact mul_le_mul_of_nonneg_left hdom.2.1 (Real.rpow_nonneg hL.le _)
  have hTail : 0 ≤ tailHeight :=
    mul_nonneg (mul_nonneg (Real.rpow_nonneg hρ.le _) (Real.rpow_nonneg hL.le _)) hM
  refine ⟨?_, ?_⟩
  · calc
      _ ≤ A₀ * scale + C * scale := add_le_add hTimeBound hNear
      _ = (A₀ + C) * scale := (add_mul _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hF.le) hScale
  · have hPower : L ^ (-((d : ℝ) + 2 * s)) = L ^ (-2 * s) * L ^ (-(d : ℝ)) := by
      rw [← Real.rpow_add hL]
      congr 1
      ring
    calc
      _ = (F * (L ^ (-2 * s) * (R - r) ^ (-((d : ℝ) + 2 * s)))) * tailHeight := by
        rw [hGap, Real.mul_rpow hL.le hg.le, hPower]
        dsimp only [tailHeight]
        ring
      _ ≤ (F * scale) * tailHeight := by
        apply mul_le_mul_of_nonneg_right _ hTail
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hdom.2.2 (Real.rpow_nonneg hL.le _)) hF.le
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith only [hc, hC, show 0 ≤ A₀ by positivity])
          hScale) hTail

end MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

end
