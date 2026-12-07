/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.MixedNorms

/-! Restriction of mixed norms for a.e. strongly measurable spacetime functions. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open MeasureTheory Set Filter
open scoped ENNReal

/-- Restricted mixed source norms decrease on both factors. The source
itself only needs a.e. strong measurability on the larger cylinder. -/
theorem mixedLpNorm_mono_of_aestronglyMeasurable
    {d : ℕ} (q r : ℝ≥0∞) {I J : Set ℝ} {D E : Set (Space d)}
    (hIJ : I ⊆ J) (hDE : D ⊆ E) {f : SpaceTime d → ℝ}
    (hf : AEStronglyMeasurable f (volume.restrict (J ×ˢ E))) :
    mixedLpNorm q r I D f ≤ mixedLpNorm q r J E f := by
  let g := hf.mk f
  have hg : Measurable g := hf.measurable_mk
  have hEq : f =ᵐ[volume.restrict (J ×ˢ E)] g := hf.ae_eq_mk
  have hEq' := ae_restrict_of_ae_restrict_of_subset (prod_mono hIJ hDE) hEq
  rw [mixedLpNorm_congr_ae q r I D hEq', mixedLpNorm_congr_ae q r J E hEq]
  exact (mixedLpNorm_mono_time q r hIJ D g).trans
    (mixedLpNorm_mono_space q r J hDE g hg)

end MathLeanDirichletHeatKernelBounds.Internal

end
