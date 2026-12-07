/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.KernelReferenceDensity
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.RadialKernelReferenceMeasure
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.SmoothSymmetricSecondDifference
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp

/-! Smooth-test quotients against the finite radial reference measure, and the
actual static-kernel pairing with the symmetric operator integrand. -/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ContDiff ENNReal

namespace MathLeanDirichletHeatKernelBounds.Internal

/-- The compact-support second-difference estimate gives a single bound for
the literal truncated quotient, including increments where its denominator
vanishes (real division is zero there). -/
theorem smooth_compact_symmetric_second_difference_quotient_bound
    {d : ℕ} (φ : Space d → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hcompact : HasCompactSupport φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x h,
      |(2 * φ x - φ (x + h) - φ (x - h)) /
        min 1 (‖h‖ ^ 2)| ≤ C := by
  obtain ⟨C, hC0, hC⟩ :=
    smooth_compact_symmetric_second_difference_bound φ hφ hcompact
  refine ⟨C, hC0, ?_⟩
  intro x h
  by_cases hden : min 1 (‖h‖ ^ 2) = 0
  · simpa [hden] using hC0
  · have hden_nonneg : 0 ≤ min 1 (‖h‖ ^ 2) := by positivity
    have hden_pos : 0 < min 1 (‖h‖ ^ 2) :=
      lt_of_le_of_ne hden_nonneg (Ne.symm hden)
    rw [abs_div, abs_of_pos hden_pos]
    exact (div_le_iff₀ hden_pos).2 (hC x h)

/-- For each base point, the literal smooth-test quotient belongs to `L²` for
the finite radial reference measure. The bound is uniform in the base point. -/
theorem smooth_compact_symmetric_second_difference_quotient_memLp
    {d : ℕ} (hd : 0 < d) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (φ : Space d → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hcompact : HasCompactSupport φ) (x : Space d) :
    MemLp
      (fun h : Space d =>
        (2 * φ x - φ (x + h) - φ (x - h)) / min 1 (‖h‖ ^ 2))
      2
      ((volume : Measure (Space d)).withDensity
        (fun h => ENNReal.ofReal
          (cutoffEnergyRadialMajorant (d := d) s 1 h))) := by
  let ν : Measure (Space d) :=
    (volume : Measure (Space d)).withDensity
      (fun h => ENNReal.ofReal
        (cutoffEnergyRadialMajorant (d := d) s 1 h))
  let : IsFiniteMeasure ν := by
    dsimp [ν]
    exact isFiniteMeasure_radialKernelReferenceMeasure hd hs0 hs1
  obtain ⟨C, hC0, hC⟩ :=
    smooth_compact_symmetric_second_difference_quotient_bound φ hφ hcompact
  let q : Space d → ℝ := fun h =>
    (2 * φ x - φ (x + h) - φ (x - h)) / min 1 (‖h‖ ^ 2)
  have hφcontinuous : Continuous φ := hφ.continuous
  have hqmeas : Measurable q := by
    dsimp [q]
    fun_prop
  have hqbound : ∀ᵐ h ∂ν, ‖q h‖ ≤ C := by
    filter_upwards [] with h
    rw [Real.norm_eq_abs]
    exact hC x h
  have hqLp : MemLp q 2 ν :=
    MemLp.of_bound hqmeas.aestronglyMeasurable C hqbound
  simpa only [ν, q] using hqLp

/-- The actual symmetric second-difference integrand of a static elliptic
kernel is absolutely integrable, and its finite integral is the corresponding
quotient pairing against the radial reference measure. The reference-density
identity is used off the origin almost everywhere; no continuity there is assumed. -/
theorem actual_smooth_symmetric_kernel_pairing
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1)
    (K0 : Space d → Space d → ℝ≥0∞)
    (hK : IsEllipticKernel s lower upper (fun _ : ℝ => K0))
    (hlower : 0 < lower) (hlower_upper : lower ≤ upper)
    (φ : Space d → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hcompact : HasCompactSupport φ) (x : Space d) :
    Integrable
      (fun h : Space d =>
        (2 * φ x - φ (x + h) - φ (x - h)) * (K0 0 h).toReal)
      (volume : Measure (Space d)) ∧
    Integrable
      (fun h : Space d =>
        ((2 * φ x - φ (x + h) - φ (x - h)) / min 1 (‖h‖ ^ 2)) *
          ((K0 0 h).toReal * ‖h‖ ^ ((d : ℝ) + 2 * s)))
      ((volume : Measure (Space d)).withDensity
        (fun h => ENNReal.ofReal
          (cutoffEnergyRadialMajorant (d := d) s 1 h))) ∧
    (∫ h : Space d,
      (2 * φ x - φ (x + h) - φ (x - h)) * (K0 0 h).toReal
        ∂(volume : Measure (Space d))) =
      ∫ h : Space d,
        ((2 * φ x - φ (x + h) - φ (x - h)) / min 1 (‖h‖ ^ 2)) *
          ((K0 0 h).toReal * ‖h‖ ^ ((d : ℝ) + 2 * s))
        ∂((volume : Measure (Space d)).withDensity
          (fun h => ENNReal.ofReal
            (cutoffEnergyRadialMajorant (d := d) s 1 h))) := by
  let ν : Measure (Space d) := (volume : Measure (Space d)).withDensity
    (fun h => ENNReal.ofReal (cutoffEnergyRadialMajorant (d := d) s 1 h))
  let w : Space d → ℝ := cutoffEnergyRadialMajorant (d := d) s 1
  let q : Space d → ℝ := fun h =>
    (2 * φ x - φ (x + h) - φ (x - h)) / min 1 (‖h‖ ^ 2)
  let ρ : Space d → ℝ := fun h =>
    (K0 0 h).toReal * ‖h‖ ^ ((d : ℝ) + 2 * s)
  let D : Space d → ℝ := fun h => 2 * φ x - φ (x + h) - φ (x - h)
  let R : Space d → ℝ := fun h => q h * ρ h
  have hq : MemLp q 2 ν :=
    smooth_compact_symmetric_second_difference_quotient_memLp hd hs0 hs1
      φ hφ hcompact x
  have hρ : MemLp ρ 2 ν :=
    normalizedKernelDensity_memLp hd hs0 hs1 K0 hK hlower hlower_upper
  have hRint : Integrable R ν := hq.integrable_mul hρ
  have hweightmeas : Measurable (fun h : Space d => ENNReal.ofReal (w h)) := by
    apply Measurable.ennreal_ofReal
    have hball : MeasurableSet (Metric.ball (0 : Space d) 1) :=
      Metric.isOpen_ball.measurableSet
    have hcompl : MeasurableSet (Metric.ball (0 : Space d) 1)ᶜ := hball.compl
    dsimp [w]
    unfold cutoffEnergyRadialMajorant
    fun_prop
  have hweighttop : ∀ᵐ h ∂(volume : Measure (Space d)),
      ENNReal.ofReal (w h) < ⊤ :=
    Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  let : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  let : Nontrivial (Space d) := inferInstance
  have hpoint : (fun h => (ENNReal.ofReal (w h)).toReal * R h) =ᵐ[volume]
      (fun h => D h * (K0 0 h).toReal) := by
    filter_upwards [Measure.ae_ne (volume : Measure (Space d)) (0 : Space d)] with h hh
    have hnorm : 0 < ‖h‖ := norm_pos_iff.mpr hh
    have hm : 0 < min 1 (‖h‖ ^ 2) :=
      lt_min_iff.mpr ⟨zero_lt_one, pow_pos hnorm 2⟩
    have hpower : 0 < ‖h‖ ^ ((d : ℝ) + 2 * s) :=
      Real.rpow_pos_of_pos hnorm _
    rw [ENNReal.toReal_ofReal (cutoffEnergyRadialMajorant_nonneg s 1 h)]
    rw [cutoffEnergyRadialMajorant_eq_truncated_rpow_density s h hh]
    dsimp only [R, q, ρ, D]
    field_simp [hm.ne', hpower.ne']
  have hweighted : Integrable (fun h => (ENNReal.ofReal (w h)).toReal * R h)
      (volume : Measure (Space d)) := by
    simpa only [smul_eq_mul] using
      (integrable_withDensity_iff_integrable_smul' hweightmeas hweighttop).mp hRint
  have hOpint := hweighted.congr hpoint
  refine ⟨hOpint, hRint, ?_⟩
  calc
    ∫ h, D h * (K0 0 h).toReal ∂(volume : Measure (Space d)) =
        ∫ h, (ENNReal.ofReal (w h)).toReal * R h ∂(volume : Measure (Space d)) :=
      integral_congr_ae hpoint.symm
    _ = ∫ h, R h ∂ν := by
      symm
      simpa only [ν, smul_eq_mul] using
        integral_withDensity_eq_integral_toReal_smul hweightmeas hweighttop R

end MathLeanDirichletHeatKernelBounds.Internal
