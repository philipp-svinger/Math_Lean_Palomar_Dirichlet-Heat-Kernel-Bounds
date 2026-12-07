/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.MixedNorms
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.NormNum

/-! Actual quadratic spatial mass controls the actual parabolic mixed norms.
These norm identities are analytic auxiliaries; the PDE produces their mass
and slice hypotheses separately. -/

public section

open MeasureTheory
open scoped NNReal ENNReal

namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

/-- The actual finite quadratic norm has the actual square integral. -/
theorem squared_eLpNorm_two_eq_ofReal_integral_sq
    {α : Type*} [MeasurableSpace α] {μ : Measure α} {v : α → ℝ}
    (hv : MemLp v 2 μ) :
    eLpNorm v 2 μ ^ (2 : ℕ) = ENNReal.ofReal (∫ x, v x ^ 2 ∂μ) := by
  have hnorm := eLpNorm_nnreal_pow_eq_lintegral (p := (2 : ℝ≥0))
    (by norm_num) hv.aestronglyMeasurable
  norm_num at hnorm
  have hint := ofReal_integral_eq_lintegral_ofReal hv.integrable_sq
    (Filter.Eventually.of_forall fun x => sq_nonneg (v x))
  have hpoint (x : α) : ‖v x‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (v x ^ 2) := by
    rw [ENNReal.rpow_two, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _) ]
    congr 1
    simp only [Real.norm_eq_abs, sq_abs]
  have hpointNat (x : α) : ‖v x‖ₑ ^ (2 : ℕ) = ENNReal.ofReal (v x ^ 2) := by
    simpa only [ENNReal.rpow_two] using hpoint x
  simp_rw [hpointNat] at hnorm
  exact hnorm.trans hint.symm

/-- An actual uniform spatial square-mass bound gives the actual infinity-in-time
quadratic mixed norm, with no separate mixed-norm finiteness premise. -/
theorem mixedLpNorm_top_two_sq_le_of_ae_slice_mass_le
    {d : ℕ} (I : Set ℝ) (w : SpaceTime d → ℝ) (hw : Measurable w)
    (hslices : ∀ᵐ t ∂volume.restrict I,
      MemLp (fun x => w (t, x)) 2 (volume : Measure (Space d)))
    {S : ℝ} (hS : 0 ≤ S)
    (hmass : ∀ᵐ t ∂volume.restrict I,
      (∫ x : Space d, w (t, x) ^ 2) ≤ S) :
    mixedLpNorm ∞ 2 I Set.univ w < ∞ ∧
      mixedLpNorm ∞ 2 I Set.univ w ^ (2 : ℕ) ≤ ENNReal.ofReal S := by
  let μ : Measure ℝ := volume.restrict I
  let F : ℝ → ℝ≥0∞ := fun t => eLpNorm (fun x => w (t, x)) 2 volume
  have hFm : AEStronglyMeasurable F μ := by
    simpa only [F, μ, Measure.restrict_univ] using
      (measurable_spatial_eLpNorm_two Set.univ w hw).aestronglyMeasurable.mono_measure
        Measure.restrict_le_self
  have hFbound : ∀ᵐ t ∂μ, F t ≤ ENNReal.ofReal (Real.sqrt S) := by
    filter_upwards [hslices, hmass] with t ht hmt
    apply (ENNReal.pow_le_pow_left_iff (by decide : 2 ≠ 0)).1
    calc
      F t ^ (2 : ℕ) = ENNReal.ofReal (∫ x : Space d, w (t, x) ^ 2) :=
        squared_eLpNorm_two_eq_ofReal_integral_sq ht
      _ ≤ ENNReal.ofReal S := ENNReal.ofReal_le_ofReal hmt
      _ = ENNReal.ofReal (Real.sqrt S) ^ (2 : ℕ) := by
        rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg S), Real.sq_sqrt hS]
  have hNbound : mixedLpNorm ∞ 2 I Set.univ w ≤ ENNReal.ofReal (Real.sqrt S) := by
    change eLpNorm (fun t => eLpNorm (fun x => w (t, x)) 2 (volume.restrict Set.univ)) ∞ μ ≤ _
    simp only [Measure.restrict_univ]
    rw [eLpNorm_exponent_top hFm]
    exact eLpNormEssSup_le_of_ae_eNorm_bound
      (by simpa only [eNorm_eq_self] using hFbound)
  refine ⟨lt_of_le_of_lt hNbound ENNReal.ofReal_lt_top, ?_⟩
  calc
    mixedLpNorm ∞ 2 I Set.univ w ^ (2 : ℕ) ≤
        ENNReal.ofReal (Real.sqrt S) ^ (2 : ℕ) := ENNReal.pow_le_pow_left hNbound
    _ = ENNReal.ofReal S := by
      rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg S), Real.sq_sqrt hS]

/-- Integrating the actual spatial square mass gives the actual quadratic mixed
norm. Finiteness follows from the mass integral, rather than being assumed. -/
theorem mixedLpNorm_two_two_sq_eq_of_integrable_slice_mass
    {d : ℕ} (I : Set ℝ) (w : SpaceTime d → ℝ) (hw : Measurable w)
    (hslices : ∀ᵐ t ∂volume.restrict I,
      MemLp (fun x => w (t, x)) 2 (volume : Measure (Space d)))
    (hmass : Integrable (fun t => ∫ x : Space d, w (t, x) ^ 2)
      (volume.restrict I)) :
    mixedLpNorm 2 2 I Set.univ w < ∞ ∧
      mixedLpNorm 2 2 I Set.univ w ^ (2 : ℕ) =
        ENNReal.ofReal (∫ t in I, ∫ x : Space d, w (t, x) ^ 2) := by
  let μ : Measure ℝ := volume.restrict I
  let F : ℝ → ℝ≥0∞ := fun t => eLpNorm (fun x => w (t, x)) 2 volume
  have hFm : AEStronglyMeasurable F μ := by
    simpa only [F, μ, Measure.restrict_univ] using
      (measurable_spatial_eLpNorm_two Set.univ w hw).aestronglyMeasurable.mono_measure
        Measure.restrict_le_self
  have houter := eLpNorm_nnreal_pow_eq_lintegral (p := (2 : ℝ≥0))
    (by norm_num) hFm
  norm_num at houter
  have heq : mixedLpNorm 2 2 I Set.univ w ^ (2 : ℕ) =
      ENNReal.ofReal (∫ t in I, ∫ x : Space d, w (t, x) ^ 2) := by
    calc
      mixedLpNorm 2 2 I Set.univ w ^ (2 : ℕ) = ∫⁻ t, F t ^ (2 : ℕ) ∂μ := by
        simpa only [mixedLpNorm, Measure.restrict_univ, ENNReal.rpow_two,
          eNorm_eq_self, F, μ] using houter
      _ = ∫⁻ t, ENNReal.ofReal (∫ x : Space d, w (t, x) ^ 2) ∂μ := by
        apply lintegral_congr_ae
        filter_upwards [hslices] with t ht
        exact squared_eLpNorm_two_eq_ofReal_integral_sq ht
      _ = ENNReal.ofReal (∫ t in I, ∫ x : Space d, w (t, x) ^ 2) :=
        (ofReal_integral_eq_lintegral_ofReal hmass
          (Filter.Eventually.of_forall fun t => integral_nonneg fun x => sq_nonneg (w (t, x)))).symm
  refine ⟨?_, heq⟩
  have hpow : mixedLpNorm 2 2 I Set.univ w ^ (2 : ℕ) < ∞ := by
    rw [heq]
    exact ENNReal.ofReal_lt_top
  exact (ENNReal.pow_lt_top_iff.mp hpow).resolve_right (by decide : ¬ 2 = 0)

end MathLeanDirichletHeatKernelBounds.Internal.Interior
