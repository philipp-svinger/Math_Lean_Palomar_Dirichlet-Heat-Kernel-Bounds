/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.FractionalEnergy
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.RadialIntegrals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Near and far radial bounds for the pointwise fractional energy density. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open Metric Set MeasureTheory
open scoped ENNReal

private theorem fractionalEnergyDensity_le_rpow {d : ℕ} {s : ℝ}
    (u : Space d → ℝ) (x y : Space d) (h : y ≠ x) {C β : ℝ}
    (hbound : |u x - u y| ≤ C * ‖y - x‖ ^ β) :
    (u x - u y) ^ 2 / ‖y - x‖ ^ ((d : ℝ) + 2 * s) ≤
      C ^ 2 * ‖y - x‖ ^ (2 * β - ((d : ℝ) + 2 * s)) := by
  have hpos : 0 < ‖y - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h)
  have hsq := pow_le_pow_left₀ (abs_nonneg _) hbound 2
  have hpow : (‖y - x‖ ^ β) ^ 2 = ‖y - x‖ ^ (2 * β) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hpos.le]
    congr 1
    ring
  rw [sq_abs, mul_pow, hpow] at hsq
  rw [Real.rpow_sub hpos, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right hsq (Real.rpow_nonneg hpos.le _)

/-- Improved Hölder control at scale `r` bounds the inner part of the density.
A fixed weaker exponent at distances at least `r` gives the outer power loss. -/
theorem fractionalEnergyDensity_integrable_bound_exists
    {d : ℕ} (hd : 0 < d) {s α ε : ℝ} (hα : s < α) (hε : 0 < ε) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧
      ∀ (u : Space d → ℝ), AEMeasurable u volume → ∀ (x : Space d) (r a b : ℝ),
      0 < r →
      (∀ y ∈ ball x r, |u x - u y| ≤ a * r ^ (s - α) * ‖y - x‖ ^ α) →
      (∀ y ∉ ball x r, |u x - u y| ≤ b * ‖y - x‖ ^ (s - ε / 2)) →
      let F : Space d → ℝ := fun y => (u x - u y) ^ 2 / ‖y - x‖ ^ ((d : ℝ) + 2 * s)
      Integrable F volume ∧ (∫ y, F y) ≤ A * a ^ 2 + B * b ^ 2 * r ^ (-ε) := by
  let p : ℝ := 2 * α - ((d : ℝ) + 2 * s)
  let q : ℝ := -(d : ℝ) - ε
  have hp : -(d : ℝ) < p := by dsimp [p]; linarith
  have hq : q < -(d : ℝ) := by dsimp [q]; linarith
  obtain ⟨A, hA, hNearRadial⟩ := integral_norm_rpow_ball_bound hd hp
  obtain ⟨B, hB, hFarRadial⟩ := integral_norm_rpow_compl_ball_bound hd hq
  refine ⟨A, B, hA, hB, ?_⟩
  intro u hu x r a b hr hNear hFar F
  let c := a * r ^ (s - α)
  have hFmeas : AEStronglyMeasurable F volume := by
    have hDen : Measurable (fun y : Space d => ‖y - x‖ ^ ((d : ℝ) + 2 * s)) := by fun_prop
    exact (((aemeasurable_const.sub hu).pow_const 2).div hDen.aemeasurable).aestronglyMeasurable
  have hF0 (y : Space d) : 0 ≤ F y := div_nonneg (sq_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _)
  have hNearPoint (y : Space d) (hy : y ∈ ball x r) : F y ≤ c ^ 2 * ‖y - x‖ ^ p := by
    by_cases hyx : y = x
    · subst y
      exact (show F x = 0 by simp [F]).le.trans
        (mul_nonneg (sq_nonneg c) (Real.rpow_nonneg (norm_nonneg _) _))
    · exact fractionalEnergyDensity_le_rpow u x y hyx (hNear y hy)
  have hFarPoint (y : Space d) (hy : y ∈ (ball x r)ᶜ) : F y ≤ b ^ 2 * ‖y - x‖ ^ q := by
    have hyx : y ≠ x := fun h => hy (h ▸ mem_ball_self hr)
    have he : 2 * (s - ε / 2) - ((d : ℝ) + 2 * s) = q := by dsimp [q]; ring
    simpa only [he] using fractionalEnergyDensity_le_rpow (s := s) u x y hyx (hFar y hy)
  obtain ⟨hNearInt, hNearBound⟩ := hNearRadial x r hr
  obtain ⟨hFarInt, hFarBound⟩ := hFarRadial x r hr
  have hNearMajor := hNearInt.const_mul (c ^ 2)
  have hFarMajor := hFarInt.const_mul (b ^ 2)
  have hFn : IntegrableOn F (ball x r) volume := by
    apply hNearMajor.mono' hFmeas.restrict
    filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
    simpa only [Real.norm_eq_abs, abs_of_nonneg (hF0 y)] using hNearPoint y hy
  have hFf : IntegrableOn F (ball x r)ᶜ volume := by
    apply hFarMajor.mono' hFmeas.restrict
    filter_upwards [ae_restrict_mem measurableSet_ball.compl] with y hy
    simpa only [Real.norm_eq_abs, abs_of_nonneg (hF0 y)] using hFarPoint y hy
  have hNearI := setIntegral_mono_on hFn hNearMajor measurableSet_ball hNearPoint
  have hFarI := setIntegral_mono_on hFf hFarMajor measurableSet_ball.compl hFarPoint
  rw [integral_const_mul] at hNearI hFarI
  have hFnBound := hNearI.trans (mul_le_mul_of_nonneg_left hNearBound (sq_nonneg c))
  have hFfBound := hFarI.trans (mul_le_mul_of_nonneg_left hFarBound (sq_nonneg b))
  have hNearScale : c ^ 2 * (A * r ^ ((d : ℝ) + p)) = A * a ^ 2 := by
    dsimp only [c]
    have hsquare : (r ^ (s - α)) ^ (2 : ℕ) = r ^ ((s - α) * 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hr.le]
      norm_num
    rw [mul_pow, hsquare]
    have he : (s - α) * 2 + ((d : ℝ) + p) = 0 := by dsimp [p]; ring
    calc
      _ = A * a ^ 2 * (r ^ ((s - α) * 2) * r ^ ((d : ℝ) + p)) := by ring
      _ = A * a ^ 2 := by rw [← Real.rpow_add hr, he, Real.rpow_zero, mul_one]
  have hFarScale : (d : ℝ) + q = -ε := by dsimp [q]; ring
  have hF : Integrable F volume := by
    simpa only [IntegrableOn, union_compl_self, Measure.restrict_univ] using hFn.union hFf
  refine ⟨hF, ?_⟩
  rw [← integral_add_compl measurableSet_ball hF]
  rw [hNearScale] at hFnBound
  rw [hFarScale] at hFfBound
  have hFarI' : (∫ y in (ball x r)ᶜ, F y) ≤ B * b ^ 2 * r ^ (-ε) := by
    simpa only [mul_left_comm (b ^ 2) B, mul_assoc] using hFfBound
  exact add_le_add hFnBound hFarI'

/-- The nonlocal interaction energy is bounded by twice the integral of an
upper bound on the pointwise energy density on its active region. -/
theorem fractionalEnergy_le_twice_integral_density {d : ℕ} (s : ℝ)
    (D : Set (Space d)) (hD : MeasurableSet D) (u F : Space d → ℝ)
    (hu : Measurable u) (hF : IntegrableOn F D volume)
    (hF₀ : ∀ x ∈ D, 0 ≤ F x)
    (hDensity : ∀ x ∈ D,
      let p : Space d → ℝ := fun y => (u x - u y) ^ 2 / ‖y - x‖ ^ ((d : ℝ) + 2 * s)
      Integrable p volume ∧ (∫ y, p y) ≤ F x) :
    fractionalEnergy s D univ u ≤ ENNReal.ofReal (2 * ∫ x in D, F x) := by
  let G := fractionalEnergyIntegrand s u
  have hG : Measurable G := measurable_fractionalEnergyIntegrand s hu
  have hSymm (x y : Space d) : G (x, y) = G (y, x) := by
    have hsq : (u x - u y) ^ 2 = (u y - u x) ^ 2 := by ring
    change ENNReal.ofReal ((u x - u y) ^ 2 / ‖x - y‖ ^ ((d : ℝ) + 2 * s)) = _
    rw [hsq, norm_sub_rev x y]
    rfl
  let I : ℝ≥0∞ := ∫⁻ x in D, ∫⁻ y, G (x, y)
  have hLeft : (∫⁻ z in D ×ˢ (univ : Set (Space d)), G z) = I := by
    rw [space_pair_volume_eq_prod, setLIntegral_prod _ hG.aemeasurable, Measure.restrict_univ]
  have hRight : (∫⁻ z in (univ : Set (Space d)) ×ˢ D, G z) = I := by
    rw [space_pair_volume_eq_prod, setLIntegral_prod_symm _ hG.aemeasurable, Measure.restrict_univ]
    apply lintegral_congr
    intro x
    exact lintegral_congr fun y => hSymm y x
  have hI : I ≤ ENNReal.ofReal (∫ x in D, F x) := by
    have hFnonneg : ∀ᵐ x ∂volume.restrict D, 0 ≤ F x :=
      ae_restrict_of_forall_mem hD hF₀
    rw [ofReal_integral_eq_lintegral_ofReal hF hFnonneg]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem hD] with x hx
    obtain ⟨hp, hpBound⟩ := hDensity x hx
    have hp₀ (y : Space d) : 0 ≤ (u x - u y) ^ 2 / ‖y - x‖ ^ ((d : ℝ) + 2 * s) :=
      div_nonneg (sq_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _)
    change (∫⁻ y, G (x, y)) ≤ ENNReal.ofReal (F x)
    calc
      _ = ∫⁻ y, ENNReal.ofReal ((u x - u y) ^ 2 / ‖y - x‖ ^ ((d : ℝ) + 2 * s)) := by
        apply lintegral_congr
        intro y
        simp only [G, fractionalEnergyIntegrand, norm_sub_rev x y]
      _ ≤ _ := by
        rw [← ofReal_integral_eq_lintegral_ofReal hp (Filter.Eventually.of_forall hp₀)]
        exact ENNReal.ofReal_le_ofReal hpBound
  change (∫⁻ z in energyInteraction D univ, G z) ≤ _
  rw [energyInteraction_eq_cross, inter_univ]
  have hFInt₀ : 0 ≤ ∫ x in D, F x := integral_nonneg_of_ae (ae_restrict_of_forall_mem hD hF₀)
  calc
    _ ≤ (∫⁻ z in D ×ˢ (univ : Set (Space d)), G z) +
        ∫⁻ z in (univ : Set (Space d)) ×ˢ D, G z := lintegral_union_le _ _ _
    _ = I + I := by rw [hLeft, hRight]
    _ ≤ ENNReal.ofReal (∫ x in D, F x) + ENNReal.ofReal (∫ x in D, F x) := add_le_add hI hI
    _ = _ := by rw [← ENNReal.ofReal_add hFInt₀ hFInt₀, two_mul]

end MathLeanDirichletHeatKernelBounds.Internal
