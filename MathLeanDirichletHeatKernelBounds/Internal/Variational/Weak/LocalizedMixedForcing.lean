/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.MixedNorms
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.EnergyCutoff

/-! Spatial localization preserves the full mixed forcing range. -/

@[expose] public section
noncomputable section
namespace MathLeanDirichletHeatKernelBounds.Internal.Variational
open MeasureTheory Set
open scoped ENNReal

/-- A bounded spatial multiplier and domain restriction decrease the actual
mixed norm, including both infinite exponents. Only AE measurability of the
original source is required. -/
theorem mixedLpNorm_spatial_mul_restrict_le {d : ℕ}
    (q r : ℝ≥0∞) (I : Set ℝ) {D E : Set (Space d)}
    (hD : MeasurableSet D) (hDE : D ⊆ E)
    (η : Space d → ℝ) (hη : Measurable η) (hηbound : ∀ x ∈ D, ‖η x‖ ≤ 1)
    (f : SpaceTime d → ℝ)
    (hf : AEStronglyMeasurable f (volume.restrict (I ×ˢ E))) :
    AEStronglyMeasurable (fun z => η z.2 * f z) (volume.restrict (I ×ˢ D)) ∧
    mixedLpNorm q r I D (fun z => η z.2 * f z) ≤ mixedLpNorm q r I E f := by
  have hmeasure : (volume : Measure (SpaceTime d)).restrict (I ×ˢ D) ≤
      volume.restrict (I ×ˢ E) :=
    Measure.restrict_mono (prod_mono (Subset.refl I) hDE) le_rfl
  have hcutMeas := (hη.comp measurable_snd).aestronglyMeasurable.mul
    (hf.mono_measure hmeasure)
  refine ⟨hcutMeas, ?_⟩
  let F : SpaceTime d → ℝ := hf.mk f
  have hF : Measurable F := hf.measurable_mk
  have heq : f =ᵐ[volume.restrict (I ×ˢ E)] F := hf.ae_eq_mk
  have hcutEq : (fun z : SpaceTime d => η z.2 * f z) =ᵐ[
      volume.restrict (I ×ˢ D)] (fun z => η z.2 * F z) := by
    filter_upwards [heq.filter_mono (ae_mono hmeasure)] with z hz
    exact congrArg (fun a : ℝ => η z.2 * a) hz
  have hcutF : Measurable (fun z : SpaceTime d => η z.2 * F z) :=
    (hη.comp measurable_snd).mul hF
  have hnorm : mixedLpNorm q r I D (fun z => η z.2 * F z) ≤
      mixedLpNorm q r I E F := by
    apply eLpNorm_mono_eNorm
      (measurable_spatial_eLpNorm r D _ hcutF).aestronglyMeasurable
    intro t
    simp only [eNorm_eq_self]
    calc
      eLpNorm (fun x => η x * F (t, x)) r (volume.restrict D) ≤
          eLpNorm (fun x => F (t, x)) r (volume.restrict D) := by
        apply eLpNorm_mono_ae
          ((hcutF.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
        filter_upwards [ae_restrict_mem hD] with x hx
        change ‖η x * F (t, x)‖ ≤ ‖F (t, x)‖
        rw [norm_mul]
        exact mul_le_of_le_one_left (norm_nonneg _) (hηbound x hx)
      _ ≤ eLpNorm (fun x => F (t, x)) r (volume.restrict E) :=
        mixedLpNorm_spatial_slice_mono r hDE F t
  exact (mixedLpNorm_congr_ae q r I D hcutEq).le.trans
    (hnorm.trans_eq (mixedLpNorm_congr_ae q r I E heq).symm)

/-- The concrete ball cutoff preserves every strict mixed exponent pair with
constant one. Finiteness follows directly from the original source norm. -/
theorem mixedLpNorm_ballCutoff_restrict_le {d : ℕ}
    (q r : ℝ≥0∞) (I : Set ℝ) {D E : Set (Space d)}
    (hD : MeasurableSet D) (hDE : D ⊆ E)
    (x₀ : Space d) (R : ℝ) (hR : 0 < R) (f : SpaceTime d → ℝ)
    (hf : AEStronglyMeasurable f (volume.restrict (I ×ˢ E))) :
    AEStronglyMeasurable (fun z => ballCutoff x₀ R hR z.2 * f z)
      (volume.restrict (I ×ˢ D)) ∧
    mixedLpNorm q r I D (fun z => ballCutoff x₀ R hR z.2 * f z) ≤
      mixedLpNorm q r I E f := by
  apply mixedLpNorm_spatial_mul_restrict_le q r I hD hDE
    (ballCutoff x₀ R hR) (ballCutoff_contDiff x₀ R hR).continuous.measurable
    (fun x _ => ?_) f hf
  have h := ballCutoff_mem_Icc x₀ R hR x
  simpa only [Real.norm_eq_abs, abs_of_nonneg h.1] using h.2

end MathLeanDirichletHeatKernelBounds.Internal.Variational
