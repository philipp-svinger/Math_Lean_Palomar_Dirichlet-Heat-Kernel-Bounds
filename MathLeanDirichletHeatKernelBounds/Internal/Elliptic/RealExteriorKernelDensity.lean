/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.FractionalHardy
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.RadialIntegrals
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.KernelBasics

/-! Exterior-density lower bounds for the real kernel occurring in the pointwise operator. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Metric Set
open scoped ENNReal

/-- The real kernel is integrable on the exterior of a positive ball. -/
theorem real_kernel_integrableOn_compl_ball
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ} (hs : 0 < s)
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (K : Kernel d) (hK : IsEllipticKernel s lower upper K)
    (t : ℝ) (x : Space d) {R : ℝ} (hR : 0 < R) :
    IntegrableOn (fun y => (K t x y).toReal) (ball x R)ᶜ := by
  have hA : -(d : ℝ) - 2 * s < -(d : ℝ) := by linarith only [hs]
  have hInt := (integrableOn_norm_rpow_compl_ball hd hA x hR).const_mul upper
  have hMeas : Measurable (fun y => (K t x y).toReal) :=
    (kernel_toReal_measurable_fixedTime hK t).comp
    (measurable_const.prodMk measurable_id : Measurable fun y : Space d => (x, y))
  apply hInt.mono' hMeas.aestronglyMeasurable.restrict
  filter_upwards [ae_restrict_mem measurableSet_ball.compl] with y hy
  have hxy : x ≠ y := fun h => hy (h ▸ mem_ball_self hR)
  have h := (kernel_toReal_bounds hK hlower hupper t hxy).2
  rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
  rw [norm_sub_rev x y, div_eq_mul_inv] at h
  rw [show -(d : ℝ) - 2 * s = -((d : ℝ) + 2 * s) by ring,
    Real.rpow_neg (norm_nonneg _)]
  exact h

/-- The exterior-density Hardy bound gives the corresponding real integral
of the original elliptic kernel. All real conversions take place on
integrable nonnegative quantities. -/
theorem real_kernel_integral_exterior_lower_exists
    {d : ℕ} (hd : 0 < d) {s lower upper c : ℝ} (hs : 0 < s)
    (hlower : 0 < lower) (hupper : lower ≤ upper) (hc : 0 < c) :
    ∃ A : ℝ, 0 < A ∧ ∀ (Ω : Set (Space d)), IsOpen Ω → Ωᶜ.Nonempty →
      ExteriorMeasureDensityAllScales Ω c →
      ∀ (K : Kernel d), IsEllipticKernel s lower upper K →
      ∀ (t : ℝ) (x : Space d), x ∈ Ω →
        IntegrableOn (fun y => (K t x y).toReal) Ωᶜ ∧
        A * boundaryDistance Ω x ^ (-2 * s) ≤ ∫ y in Ωᶜ, (K t x y).toReal := by
  let B : ℝ := c ^ d * (2 : ℝ) ^ (-(d : ℝ) - 2 * s)
  let V := (volume : Measure (Space d)).real (ball 0 1)
  let A := lower * B * V
  have hB : 0 < B := mul_pos (pow_pos hc _) (Real.rpow_pos_of_pos (by norm_num) _)
  have hV : 0 < V := unit_ball_volume_real_pos hd
  refine ⟨A, mul_pos (mul_pos hlower hB) hV, ?_⟩
  intro Ω hΩ hExterior hDensity K hK t x hx
  let D := boundaryDistance Ω x
  have hD : 0 < D := boundaryDistance_pos hΩ hExterior hx
  have hSub : Ωᶜ ⊆ (ball x D)ᶜ :=
    compl_subset_compl.mpr (ball_boundaryDistance_subset hx hΩ hExterior)
  have hKernel :=
    (real_kernel_integrableOn_compl_ball hd hs hlower hupper K hK t x hD).mono_set hSub
  have hAexp : -(d : ℝ) - 2 * s < -(d : ℝ) := by linarith only [hs]
  let f (y : Space d) := ‖y - x‖ ^ (-(d : ℝ) - 2 * s)
  have hInt : IntegrableOn f Ωᶜ := (integrableOn_norm_rpow_compl_ball hd hAexp x hD).mono_set hSub
  have hNonneg : 0 ≤ᵐ[volume.restrict Ωᶜ] f :=
    Eventually.of_forall fun y => Real.rpow_nonneg (norm_nonneg _) _
  have hLower := exterior_kernel_hardy_weight_lower hd hs hΩ hExterior hDensity hx
  change ENNReal.ofReal (B * D ^ (-2 * s)) * (volume : Measure (Space d)) (ball 0 1) ≤
    ∫⁻ y in Ωᶜ, ENNReal.ofReal (f y) at hLower
  rw [← ofReal_integral_eq_lintegral_ofReal hInt hNonneg] at hLower
  have hLowerR : B * D ^ (-2 * s) * V ≤ ∫ y in Ωᶜ, f y := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hLower
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
      ENNReal.toReal_ofReal (integral_nonneg_of_ae hNonneg)] at h
    exact h
  have hpoint : ∀ᵐ y ∂volume.restrict Ωᶜ, lower * f y ≤ (K t x y).toReal := by
    filter_upwards [ae_restrict_mem hΩ.measurableSet.compl] with y hy
    have hxy : x ≠ y := fun h => hy (h ▸ hx)
    have h := (kernel_toReal_bounds hK hlower hupper t hxy).1
    rw [norm_sub_rev x y, div_eq_mul_inv] at h
    dsimp only [f]
    rw [show -(d : ℝ) - 2 * s = -((d : ℝ) + 2 * s) by ring,
      Real.rpow_neg (norm_nonneg _)]
    exact h
  refine ⟨hKernel, ?_⟩
  calc
    _ = lower * (B * D ^ (-2 * s) * V) := by dsimp only [A]; ring
    _ ≤ lower * (∫ y in Ωᶜ, f y) := mul_le_mul_of_nonneg_left hLowerR hlower.le
    _ = ∫ y in Ωᶜ, lower * f y := (integral_const_mul _ _).symm
    _ ≤ _ := integral_mono_ae (hInt.const_mul lower) hKernel hpoint

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic
