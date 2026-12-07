/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Interface.Definitions
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A scale-stable comparison for the whole-space part of the heat-kernel
profile, uniform over a boundary donor ball. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

/-- The whole-space piece of the frozen heat-kernel profile. -/
def wholeSpaceHeatKernelProfile {d : ℕ} (s t : ℝ) (x y : Space d) : ℝ :=
  if x = y then t ^ (-(d : ℝ) / (2 * s))
  else min (t ^ (-(d : ℝ) / (2 * s)))
    (t / ‖x - y‖ ^ ((d : ℝ) + 2 * s))

/-- Including the diagonal case, the profile is the scale divided by the
larger of the diffusion length and the spatial separation. -/
theorem wholeSpaceHeatKernelProfile_eq_div_max
    {d : ℕ} {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (x y : Space d) :
    wholeSpaceHeatKernelProfile s t x y =
      t / max (t ^ (1 / (2 * s))) (‖x - y‖) ^ ((d : ℝ) + 2 * s) := by
  let e : ℝ := 1 / (2 * s)
  let q : ℝ := (d : ℝ) + 2 * s
  let b : ℝ := (d : ℝ) / (2 * s)
  have he : 0 < e := by
    dsimp [e]
    positivity
  have hq : 0 < q := by
    dsimp [q]
    positivity
  have hL : 0 < t ^ e := Real.rpow_pos_of_pos ht _
  have heq : e * q = 1 + b := by
    dsimp [e, q, b]
    field_simp [ne_of_gt hs]
    ring
  have hLpow : (t ^ e) ^ q = t ^ (1 + b) := by
    calc
      (t ^ e) ^ q = t ^ (e * q) := (Real.rpow_mul ht.le e q).symm
      _ = t ^ (1 + b) := by rw [heq]
  have hDiag : t ^ (-b) = t / (t ^ e) ^ q := by
    rw [hLpow, Real.rpow_add ht 1 b, Real.rpow_one, Real.rpow_neg ht.le b]
    field_simp [ne_of_gt ht, ne_of_gt (Real.rpow_pos_of_pos ht b)]
  have hProfileExponent : -(d : ℝ) / (2 * s) = -b := by
    dsimp [b]
    ring
  change (if x = y then t ^ (-(d : ℝ) / (2 * s)) else
    min (t ^ (-(d : ℝ) / (2 * s)))
      (t / ‖x - y‖ ^ ((d : ℝ) + 2 * s))) = _
  by_cases hxy : x = y
  · subst y
    rw [hProfileExponent, hDiag]
    simp only [ite_true, sub_self, norm_zero]
    change t / (t ^ e) ^ q = t / (max (t ^ e) 0) ^ q
    rw [max_eq_left hL.le]
  · have hr : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
    have hLp : 0 < (t ^ e) ^ q := Real.rpow_pos_of_pos hL _
    have hrp : 0 < ‖x - y‖ ^ q := Real.rpow_pos_of_pos hr _
    rw [ite_eq_right hxy, hProfileExponent, hDiag]
    rcases le_total (t ^ e) ‖x - y‖ with hLr | hrL
    · rw [max_eq_right hLr]
      have hpow : (t ^ e) ^ q ≤ ‖x - y‖ ^ q :=
        Real.rpow_le_rpow hL.le hLr hq.le
      exact min_eq_right (div_le_div_of_nonneg_left ht.le hLp hpow)
    · rw [max_eq_left hrL]
      have hpow : ‖x - y‖ ^ q ≤ (t ^ e) ^ q :=
        Real.rpow_le_rpow hr.le hrL hq.le
      exact min_eq_left (div_le_div_of_nonneg_left ht.le hrp hpow)

/-- A whole-space heat-kernel profile at a donor point is bounded below by
the profile at a nearby point and a comparable time. The constant depends
only on the dimension, the order, and the normalized donor radius. -/
theorem wholeSpace_heat_kernel_profile_boundary_donor_lower
    {d : ℕ} {s A t0 t : ℝ}
    (hs : 0 < s) (hA : 0 ≤ A) (ht0 : 0 < t0)
    (htLower : t0 / 2 ≤ t) (htUpper : t ≤ t0)
    {x y z : Space d}
    (hMove : dist x z ≤ A * t0 ^ (1 / (2 * s))) :
    (1 / (2 * (A + 1) ^ ((d : ℝ) + 2 * s))) * wholeSpaceHeatKernelProfile s t0 x y ≤
      wholeSpaceHeatKernelProfile s t z y := by
  let e : ℝ := 1 / (2 * s)
  let q : ℝ := (d : ℝ) + 2 * s
  let L0 : ℝ := t0 ^ e
  let Lt : ℝ := t ^ e
  let M0 : ℝ := max L0 ‖x - y‖
  let M1 : ℝ := max Lt ‖z - y‖
  let C : ℝ := 1 / (2 * (A + 1) ^ q)
  have he : 0 < e := by
    dsimp [e]
    positivity
  have hq : 0 < q := by
    dsimp [q]
    positivity
  have ht : 0 < t := by
    linarith
  have hL0 : 0 < L0 := by
    dsimp [L0]
    exact Real.rpow_pos_of_pos ht0 _
  have hLt : 0 < Lt := by
    dsimp [Lt]
    exact Real.rpow_pos_of_pos ht _
  have hM0 : 0 < M0 := lt_of_lt_of_le hL0 (le_max_left _ _)
  have hM1 : 0 < M1 := lt_of_lt_of_le hLt (le_max_left _ _)
  have hA1 : 0 < A + 1 := by linarith
  have hA1pow : 0 < (A + 1) ^ q := Real.rpow_pos_of_pos hA1 _
  have hTimeScale : Lt ≤ L0 := by
    dsimp [Lt, L0]
    exact Real.rpow_le_rpow ht.le htUpper he.le
  have hMove' : dist z x ≤ A * L0 := by
    simpa only [L0, dist_comm] using hMove
  have hMovedDistance : dist z y ≤ (A + 1) * max L0 (dist x y) := by
    calc
      dist z y ≤ dist z x + dist x y := dist_triangle z x y
      _ ≤ A * L0 + dist x y := add_le_add hMove' le_rfl
      _ ≤ A * max L0 (dist x y) + max L0 (dist x y) := by
        exact add_le_add
          (mul_le_mul_of_nonneg_left (le_max_left _ _) hA)
          (le_max_right _ _)
      _ = (A + 1) * max L0 (dist x y) := by ring
  have hMovedNorm : ‖z - y‖ ≤ (A + 1) * M0 := by
    calc
      ‖z - y‖ = dist z y := (dist_eq_norm z y).symm
      _ ≤ (A + 1) * max L0 (dist x y) := hMovedDistance
      _ = (A + 1) * M0 := by simp [M0, dist_eq_norm]
  have hScale : M0 ≤ (A + 1) * M0 := by
    calc
      M0 = 1 * M0 := by ring
      _ ≤ (A + 1) * M0 :=
        mul_le_mul_of_nonneg_right (by linarith : 1 ≤ A + 1) hM0.le
  have hM1le : M1 ≤ (A + 1) * M0 := by
    apply max_le
    · exact (hTimeScale.trans (le_max_left _ _)).trans hScale
    · exact hMovedNorm
  have hM1pow : M1 ^ q ≤ ((A + 1) * M0) ^ q :=
    Real.rpow_le_rpow hM1.le hM1le hq.le
  have hM0pow : 0 < M0 ^ q := Real.rpow_pos_of_pos hM0 _
  have hM1powPos : 0 < M1 ^ q := Real.rpow_pos_of_pos hM1 _
  have hD : 0 < (A + 1) ^ q * M0 ^ q := mul_pos hA1pow hM0pow
  have hDpow : ((A + 1) * M0) ^ q = (A + 1) ^ q * M0 ^ q :=
    Real.mul_rpow hA1.le hM0.le
  have hDenomCompare :
      t / ((A + 1) ^ q * M0 ^ q) ≤ t / M1 ^ q := by
    rw [← hDpow]
    exact div_le_div_of_nonneg_left ht.le hM1powPos hM1pow
  have hTimeCompare :
      (t0 / 2) / ((A + 1) ^ q * M0 ^ q) ≤
        t / ((A + 1) ^ q * M0 ^ q) :=
    div_le_div_of_nonneg_right htLower hD.le
  have hProfileOld :
      wholeSpaceHeatKernelProfile s t0 x y = t0 / M0 ^ q := by
    simpa [M0, L0, e, q] using
      wholeSpaceHeatKernelProfile_eq_div_max hs ht0 x y
  have hProfileNew :
      wholeSpaceHeatKernelProfile s t z y = t / M1 ^ q := by
    simpa [M1, Lt, e, q] using
      wholeSpaceHeatKernelProfile_eq_div_max hs ht z y
  have hCIdentity :
      C * (t0 / M0 ^ q) =
        (t0 / 2) / ((A + 1) ^ q * M0 ^ q) := by
    dsimp [C]
    field_simp [ne_of_gt hA1pow, ne_of_gt hM0pow]
  change C * wholeSpaceHeatKernelProfile s t0 x y ≤ _
  rw [hProfileOld, hProfileNew, hCIdentity]
  exact hTimeCompare.trans hDenomCompare

end MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

