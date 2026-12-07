/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.EnergyCutoff
public import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Facts about the finite reference measure whose density is the existing
near/far cutoff-energy radial majorant at unit radius. -/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace MathLeanDirichletHeatKernelBounds.Internal

variable {d : ℕ}

/-- Away from the diagonal, the unit cutoff-energy majorant has the exact
truncated second-moment normalization used by comparable kernels. -/
theorem cutoffEnergyRadialMajorant_eq_truncated_rpow_density
    (s : ℝ) (h : Space d) (hh : h ≠ 0) :
    cutoffEnergyRadialMajorant (d := d) s 1 h =
      min (1 : ℝ) (‖h‖ ^ 2) / ‖h‖ ^ ((d : ℝ) + 2 * s) := by
  have hr : 0 < ‖h‖ := norm_pos_iff.mpr hh
  by_cases hlt : ‖h‖ < 1
  · have hinside : h ∈ Metric.ball (0 : Space d) 1 := by
      simpa [Metric.mem_ball] using hlt
    have hmin : ‖h‖ ^ 2 ≤ 1 := by
      have hleft : 0 ≤ 1 - ‖h‖ := by linarith
      have hright : 0 ≤ 1 + ‖h‖ := by positivity
      nlinarith [mul_nonneg hleft hright]
    calc
      cutoffEnergyRadialMajorant (d := d) s 1 h =
          Real.rpow ‖h‖ (2 - ((d : ℝ) + 2 * s)) := by
        simp [cutoffEnergyRadialMajorant, hinside]
        congr 1
        ring
      _ = ‖h‖ ^ 2 / ‖h‖ ^ ((d : ℝ) + 2 * s) := by
        rw [Real.rpow_eq_pow, Real.rpow_sub hr]
        norm_num
      _ = min (1 : ℝ) (‖h‖ ^ 2) / ‖h‖ ^ ((d : ℝ) + 2 * s) := by
        rw [min_eq_right hmin]
  · have hge : 1 ≤ ‖h‖ := le_of_not_gt hlt
    have houtside : h ∉ Metric.ball (0 : Space d) 1 := by
      simpa [Metric.mem_ball] using hlt
    have hmin : 1 ≤ ‖h‖ ^ 2 := by
      have hleft : 0 ≤ ‖h‖ - 1 := by linarith
      have hright : 0 ≤ ‖h‖ + 1 := by positivity
      nlinarith [mul_nonneg hleft hright]
    calc
      cutoffEnergyRadialMajorant (d := d) s 1 h =
          Real.rpow ‖h‖ (-((d : ℝ) + 2 * s)) := by
        simp [cutoffEnergyRadialMajorant, houtside]
        congr 1
        ring
      _ = 1 / ‖h‖ ^ ((d : ℝ) + 2 * s) := by
        rw [Real.rpow_eq_pow, Real.rpow_neg hr.le]
        simp only [one_div]
      _ = min (1 : ℝ) (‖h‖ ^ 2) / ‖h‖ ^ ((d : ℝ) + 2 * s) := by
        rw [min_eq_left hmin]

/-- The radius-one radial reference density is strictly positive off the
origin. No value at the origin is asserted. -/
theorem cutoffEnergyRadialMajorant_pos_of_ne_zero
    (s : ℝ) (h : Space d) (hh : h ≠ 0) :
    0 < cutoffEnergyRadialMajorant (d := d) s 1 h := by
  rw [cutoffEnergyRadialMajorant_eq_truncated_rpow_density s h hh]
  have hr : 0 < ‖h‖ := norm_pos_iff.mpr hh
  exact div_pos (lt_min_iff.mpr ⟨zero_lt_one, pow_pos hr 2⟩)
    (Real.rpow_pos_of_pos hr _)

/-- The with-density measure of the unit radial majorant is finite for every
positive dimension and fractional order. -/
theorem isFiniteMeasure_radialKernelReferenceMeasure
    (hd : 0 < d) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    IsFiniteMeasure
      ((volume : Measure (Space d)).withDensity
        (fun h => ENNReal.ofReal (cutoffEnergyRadialMajorant (d := d) s 1 h))) := by
  have hI := integrable_cutoffEnergyRadialMajorant (d := d) hd hs0 hs1
    (R := 1) zero_lt_one
  have hnonneg : 0 ≤ᵐ[(volume : Measure (Space d))]
      (cutoffEnergyRadialMajorant (d := d) s 1) :=
    Filter.Eventually.of_forall fun h => cutoffEnergyRadialMajorant_nonneg s 1 h
  have hfinite :
      (∫⁻ h, ENNReal.ofReal (cutoffEnergyRadialMajorant (d := d) s 1 h)
        ∂(volume : Measure (Space d))) ≠ ∞ := by
    rw [← ofReal_integral_eq_lintegral_ofReal hI hnonneg]
    exact ENNReal.ofReal_ne_top
  exact isFiniteMeasure_withDensity hfinite

/-- The weighted measure and volume have the same null sets. This uses the
strictly positive density away from the volume-null singleton `{0}`. -/
theorem radialKernelReferenceMeasure_mutuallyAbsolutelyContinuous
    (hd : 0 < d) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    ((volume : Measure (Space d)).withDensity
        (fun h => ENNReal.ofReal (cutoffEnergyRadialMajorant (d := d) s 1 h)) ≪
          (volume : Measure (Space d))) ∧
      ((volume : Measure (Space d)) ≪
        (volume : Measure (Space d)).withDensity
          (fun h => ENNReal.ofReal (cutoffEnergyRadialMajorant (d := d) s 1 h))) := by
  let : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  let : Nontrivial (Space d) := inferInstance
  have hI := integrable_cutoffEnergyRadialMajorant (d := d) hd hs0 hs1
    (R := 1) zero_lt_one
  have hf : AEMeasurable
      (fun h : Space d => ENNReal.ofReal (cutoffEnergyRadialMajorant (d := d) s 1 h))
      (volume : Measure (Space d)) := hI.aemeasurable.ennreal_ofReal
  have hpos : ∀ᵐ h ∂(volume : Measure (Space d)),
      ENNReal.ofReal (cutoffEnergyRadialMajorant (d := d) s 1 h) ≠ 0 := by
    filter_upwards [Measure.ae_ne (volume : Measure (Space d)) (0 : Space d)]
      with h hh
    exact ne_of_gt (ENNReal.ofReal_pos.mpr
      (cutoffEnergyRadialMajorant_pos_of_ne_zero (d := d) s h hh))
  exact ⟨withDensity_absolutelyContinuous _ _,
    withDensity_absolutelyContinuous' hf hpos⟩

/-- AE properties can be transferred in either direction between volume and
the unit radial reference measure. -/
theorem radialKernelReferenceMeasure_ae_iff
    (hd : 0 < d) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {p : Space d → Prop} :
    (∀ᵐ h ∂((volume : Measure (Space d)).withDensity
      (fun h => ENNReal.ofReal (cutoffEnergyRadialMajorant (d := d) s 1 h))), p h) ↔
      ∀ᵐ h ∂(volume : Measure (Space d)), p h := by
  let : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  let : Nontrivial (Space d) := inferInstance
  have hf : AEMeasurable
      (fun h : Space d => ENNReal.ofReal (cutoffEnergyRadialMajorant (d := d) s 1 h))
      (volume : Measure (Space d)) :=
    (integrable_cutoffEnergyRadialMajorant (d := d) hd hs0 hs1
      (R := 1) zero_lt_one).aemeasurable.ennreal_ofReal
  have hpos : ∀ᵐ h ∂(volume : Measure (Space d)),
      ENNReal.ofReal (cutoffEnergyRadialMajorant (d := d) s 1 h) ≠ 0 := by
    filter_upwards [Measure.ae_ne (volume : Measure (Space d)) (0 : Space d)]
      with h hh
    exact ne_of_gt (ENNReal.ofReal_pos.mpr
      (cutoffEnergyRadialMajorant_pos_of_ne_zero (d := d) s h hh))
  rw [ae_withDensity_iff' hf]
  constructor
  · intro hp
    filter_upwards [hpos, hp] with h hden hp
    exact hp hden
  · intro hp
    exact hp.mono fun h hh _ => hh

/-- Negation preserves the unit radial reference measure. The proof transports
the set integral through negation of Lebesgue measure and uses evenness of the
existing cutoff-energy majorant. -/
theorem radialKernelReferenceMeasure_neg_measurePreserving
    (s : ℝ) :
    MeasurePreserving Neg.neg
      ((volume : Measure (Space d)).withDensity
        (fun h => ENNReal.ofReal (cutoffEnergyRadialMajorant (d := d) s 1 h)))
      ((volume : Measure (Space d)).withDensity
        (fun h => ENNReal.ofReal (cutoffEnergyRadialMajorant (d := d) s 1 h))) := by
  let f : Space d → ℝ≥0∞ :=
    fun h => ENNReal.ofReal (cutoffEnergyRadialMajorant (d := d) s 1 h)
  have hf : Measurable f := by
    apply Measurable.ennreal_ofReal
    have hball : MeasurableSet (Metric.ball (0 : Space d) 1) :=
      Metric.isOpen_ball.measurableSet
    have hcompl : MeasurableSet (Metric.ball (0 : Space d) 1)ᶜ := hball.compl
    unfold cutoffEnergyRadialMajorant
    fun_prop
  have hfeven : ∀ h, f (-h) = f h := by
    intro h
    exact congrArg ENNReal.ofReal (cutoffEnergyRadialMajorant_neg s 1 h)
  have hvol : MeasurePreserving Neg.neg
      (volume : Measure (Space d)) (volume : Measure (Space d)) :=
    Measure.measurePreserving_neg (volume : Measure (Space d))
  refine ⟨measurable_neg, ?_⟩
  apply Measure.ext
  intro A hA
  change ((volume : Measure (Space d)).withDensity f).map Neg.neg A =
    (volume : Measure (Space d)).withDensity f A
  rw [Measure.map_apply measurable_neg hA,
    withDensity_apply f (hA.preimage measurable_neg), withDensity_apply f hA]
  calc
    (∫⁻ h in Neg.neg ⁻¹' A, f h ∂(volume : Measure (Space d))) =
        ∫⁻ h in Neg.neg ⁻¹' A, f (Neg.neg h) ∂(volume : Measure (Space d)) := by
      apply setLIntegral_congr_fun (hA.preimage measurable_neg)
      intro h hh
      exact (hfeven h).symm
    _ = ∫⁻ h in A, f h ∂(volume : Measure (Space d)) :=
      hvol.setLIntegral_comp_preimage hA hf

end MathLeanDirichletHeatKernelBounds.Internal
