/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.BoundaryDonorProfile
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.RadialIntegrals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The exact whole-space profile has finite, scale-independent mass. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

open MeasureTheory Set Metric

/-- The exact profile is integrable, and its mass is the sum of the ball and
radial-tail contributions at the diffusion length. -/
theorem wholeSpaceHeatKernelProfile_integrable_and_mass_eq
    {d : ℕ} (hd : 0 < d) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (y : Space d) :
    Integrable (fun x : Space d => wholeSpaceHeatKernelProfile s t x y) volume ∧
      (∫ x : Space d, wholeSpaceHeatKernelProfile s t x y) =
        (volume : Measure (Space d)).real (ball 0 1) +
          (d : ℝ) * (volume : Measure (Space d)).real (ball 0 1) / (2 * s) := by
  let q : ℝ := (d : ℝ) + 2 * s
  let L : ℝ := t ^ (1 / (2 * s))
  let B : Set (Space d) := ball y L
  let c : ℝ := t / L ^ q
  let tail : Space d → ℝ := fun x => t * ‖x - y‖ ^ (-q)
  let V : ℝ := (volume : Measure (Space d)).real (ball 0 1)
  have hq : 0 < q := by
    dsimp [q]
    positivity
  have hL : 0 < L := by
    dsimp [L]
    exact Real.rpow_pos_of_pos ht _
  have hTailExponent : -q < -(d : ℝ) := by
    dsimp [q]
    linarith
  have hLpow : L ^ (2 * s) = t := by
    dsimp [L]
    calc
      (t ^ (1 / (2 * s))) ^ (2 * s) = t ^ ((1 / (2 * s)) * (2 * s)) :=
        (Real.rpow_mul ht.le _ _).symm
      _ = t := by
        rw [show (1 / (2 * s)) * (2 * s) = 1 by
          field_simp [ne_of_gt (mul_pos (by norm_num : (0 : ℝ) < 2) hs)]
          ]
        rw [Real.rpow_one]
  have hLneg : L ^ (-(2 * s)) = 1 / t := by
    rw [Real.rpow_neg hL.le (2 * s), hLpow]
    field_simp [ne_of_gt ht]
  have hLq : L ^ q = L ^ (d : ℝ) * t := by
    dsimp [q]
    rw [Real.rpow_add hL, hLpow]
  have hNearEq (x : Space d) (hx : x ∈ B) :
      wholeSpaceHeatKernelProfile s t x y = c := by
    have hmem : dist x y < L := by
      change x ∈ ball y L at hx
      exact Metric.mem_ball.mp hx
    have hnorm : ‖x - y‖ < L := (dist_eq_norm x y).symm ▸ hmem
    rw [wholeSpaceHeatKernelProfile_eq_div_max hs ht x y,
      max_eq_left hnorm.le]
  have hFarEq (x : Space d) (hx : x ∈ Bᶜ) :
      wholeSpaceHeatKernelProfile s t x y = tail x := by
    have hnot : x ∉ B := hx
    have hdist : L ≤ ‖x - y‖ := by
      apply le_of_not_gt
      intro hlt
      apply hnot
      change x ∈ ball y L
      exact Metric.mem_ball.mpr ((dist_eq_norm x y).symm ▸ hlt)
    rw [wholeSpaceHeatKernelProfile_eq_div_max hs ht x y,
      max_eq_right hdist]
    change t / ‖x - y‖ ^ q = t * ‖x - y‖ ^ (-q)
    calc
      t / ‖x - y‖ ^ q = t * (‖x - y‖ ^ q)⁻¹ := by
        rw [div_eq_mul_inv]
      _ = t * ‖x - y‖ ^ (-q) := by
        rw [Real.rpow_neg (norm_nonneg _) q]
  have hB : MeasurableSet B := by
    dsimp [B]
    exact measurableSet_ball
  have hBc : MeasurableSet Bᶜ := hB.compl
  have hNearIndicator : Integrable (B.indicator (fun _ : Space d => c)) volume := by
    rw [integrable_indicator_iff hB]
    exact integrableOn_const measure_ball_lt_top.ne
  have hFarIndicator : Integrable (Bᶜ.indicator tail) volume := by
    rw [integrable_indicator_iff hBc]
    change Integrable (fun x : Space d => t * ‖x - y‖ ^ (-q))
      (volume.restrict (ball y L)ᶜ)
    exact (integrableOn_norm_rpow_compl_ball hd hTailExponent y hL).const_mul t
  have hSplit :
      (fun x : Space d => wholeSpaceHeatKernelProfile s t x y) =
        B.indicator (fun _ => c) + Bᶜ.indicator tail := by
    funext x
    by_cases hx : x ∈ B
    · rw [hNearEq x hx]
      simp [hx]
    · rw [hFarEq x (show x ∈ Bᶜ from hx)]
      simp [hx]
  have hIntegrable :
      Integrable (fun x : Space d => wholeSpaceHeatKernelProfile s t x y) volume := by
    rw [hSplit]
    exact hNearIndicator.add hFarIndicator
  have hBallOne : (∫ x : Space d in B, (1 : ℝ)) = V * L ^ (d : ℝ) := by
    rw [integral_const, smul_eq_mul, measureReal_restrict_apply_univ,
      ball_volume_real_eq_radius_pow hd y hL, Real.rpow_natCast]
    simpa only [mul_one, V] using (mul_comm (L ^ d) V)
  have hNearIntegral :
      (∫ x : Space d in B, wholeSpaceHeatKernelProfile s t x y) = V := by
    calc
      _ = ∫ x : Space d in B, c := by
        apply setIntegral_congr_fun hB
        intro x hx
        exact hNearEq x hx
      _ = c * (∫ x : Space d in B, (1 : ℝ)) := by
        rw [integral_const, integral_const, smul_eq_mul]
        ring
      _ = c * (V * L ^ (d : ℝ)) := by rw [hBallOne]
      _ = V := by
        change (t / L ^ q) * (V * L ^ (d : ℝ)) = V
        rw [hLq]
        field_simp [ne_of_gt (Real.rpow_pos_of_pos hL _), ne_of_gt ht]
  have hFarRadial :
      (∫ x : Space d in Bᶜ, ‖x - y‖ ^ (-q)) =
        (d : ℝ) * V * (L ^ (-(2 * s)) / (2 * s)) := by
    have hnum : (d : ℝ) + (-q) = -(2 * s) := by
      dsimp [q]
      ring
    have hden : -(d : ℝ) - (-q) = 2 * s := by
      dsimp [q]
      ring
    rw [integral_norm_rpow_compl_ball hd hTailExponent y hL, hnum, hden]
  have hFarIntegral :
      (∫ x : Space d in Bᶜ, wholeSpaceHeatKernelProfile s t x y) =
        (d : ℝ) * V / (2 * s) := by
    calc
      _ = ∫ x : Space d in Bᶜ, tail x := by
        apply setIntegral_congr_fun hBc
        intro x hx
        exact hFarEq x hx
      _ = t * (∫ x : Space d in Bᶜ, ‖x - y‖ ^ (-q)) := by
        dsimp [tail]
        rw [integral_const_mul]
      _ = (d : ℝ) * V / (2 * s) := by
        rw [hFarRadial, hLneg]
        field_simp [ne_of_gt ht,
          ne_of_gt (mul_pos (by norm_num : (0 : ℝ) < 2) hs)]
  have hMass :
      (∫ x : Space d, wholeSpaceHeatKernelProfile s t x y) = V +
        (d : ℝ) * V / (2 * s) := by
    calc
      _ = (∫ x : Space d in B, wholeSpaceHeatKernelProfile s t x y) +
          (∫ x : Space d in Bᶜ, wholeSpaceHeatKernelProfile s t x y) := by
        rw [← integral_add_compl hB hIntegrable]
      _ = V + (d : ℝ) * V / (2 * s) := by
        rw [hNearIntegral, hFarIntegral]
  exact ⟨hIntegrable, by simpa [V] using hMass⟩

/-- The exact whole-space profile is globally integrable for every positive
time. -/
theorem wholeSpaceHeatKernelProfile_integrable
    {d : ℕ} (hd : 0 < d) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (y : Space d) :
    Integrable (fun x : Space d => wholeSpaceHeatKernelProfile s t x y) volume :=
  (wholeSpaceHeatKernelProfile_integrable_and_mass_eq hd hs ht y).1

/-- The exact profile mass is independent of the time and center. -/
theorem wholeSpaceHeatKernelProfile_integral_eq
    {d : ℕ} (hd : 0 < d) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (y : Space d) :
    (∫ x : Space d, wholeSpaceHeatKernelProfile s t x y) =
      (volume : Measure (Space d)).real (ball 0 1) +
        (d : ℝ) * (volume : Measure (Space d)).real (ball 0 1) / (2 * s) :=
  (wholeSpaceHeatKernelProfile_integrable_and_mass_eq hd hs ht y).2

/-- A uniform explicit mass bound for the exact whole-space profile. -/
theorem wholeSpaceHeatKernelProfile_integral_le
    {d : ℕ} (hd : 0 < d) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (y : Space d) :
    (∫ x : Space d, wholeSpaceHeatKernelProfile s t x y) ≤
      (volume : Measure (Space d)).real (ball 0 1) +
        (d : ℝ) * (volume : Measure (Space d)).real (ball 0 1) / (2 * s) := by
  rw [wholeSpaceHeatKernelProfile_integral_eq hd hs ht y]

end MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

end
