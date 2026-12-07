/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.PublicOrder
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.MeasureBasics

/-! Dropping a nonnegative source from the actual all-admissible-test
supersolution predicate preserves its buffered energy and integrability data. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set Filter
open MathLeanDirichletHeatKernelBounds.Internal

/-- A weak supersolution with an AE nonnegative source is a zero-source
supersolution, with no additional assumptions on its kernel, dimension or
public admissible tests. -/
theorem IsWeakSupersolution.zero_source_of_nonneg
    {d : ℕ} {s : ℝ} {K : Kernel d} {I : Set ℝ} {D : Set (Space d)}
    {u f : SpaceTime d → ℝ}
    (h : IsWeakSupersolution s K I D u f)
    (hf : (0 : SpaceTime d → ℝ) ≤ᵐ[volume.restrict (I ×ˢ D)] f) :
    IsWeakSupersolution s K I D u 0 := by
  rcases h with ⟨hI, hD, hDbounded, huMeas, _hfMeas, huInf, huL2, hlocal, htail, htests⟩
  refine ⟨hI, hD, hDbounded, huMeas, aestronglyMeasurable_const,
    huInf, huL2, hlocal, htail, ?_⟩
  intro φ φt hφ hφnonneg
  obtain ⟨hTime, _hSource, hPair, hWeak⟩ := htests φ φt hφ hφnonneg
  refine ⟨hTime, ?_, hPair, ?_⟩
  · simp only [Pi.zero_apply, zero_mul]
    constructor
    · exact aestronglyMeasurable_const
    · simp [hasFiniteIntegral_iff_eNorm]
  · have hφD : (0 : SpaceTime d → ℝ) ≤ᵐ[volume.restrict (I ×ˢ D)] φ :=
      ae_restrict_of_ae_restrict_of_subset
        (Set.prod_mono (Subset.rfl) (Set.subset_univ D)) hφnonneg
    have hproduct : ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict (I ×ˢ D),
        0 ≤ f z * φ z := by
      filter_upwards [hf, hφD] with z hfz hφz
      exact mul_nonneg hfz hφz
    have hslices : ∀ᵐ t ∂(volume : Measure ℝ).restrict I,
        ∀ᵐ x ∂(volume : Measure (Space d)).restrict D, 0 ≤ f (t, x) * φ (t, x) :=
      ae_slices_of_ae_spacetime_restrict hproduct
    have hsourceNonneg : 0 ≤ ∫ t in I, ∫ x in D, f (t, x) * φ (t, x) :=
      integral_nonneg_of_ae (hslices.mono fun _ ht => integral_nonneg_of_ae ht)
    simpa only [Pi.zero_apply, zero_mul, integral_zero] using hsourceNonneg.trans hWeak

end MathLeanDirichletHeatKernelBounds.Internal.Variational
