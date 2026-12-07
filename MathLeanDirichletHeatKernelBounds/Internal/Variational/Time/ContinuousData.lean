/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.MeasureBasics
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.VectorProductRule
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod
import Mathlib.MeasureTheory.Integral.IntegrableOn

/-! Finite-interval continuous data and their physical spatial products. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set Filter
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ENNReal

/-- Closed-interval continuity gives every finite-interval Lᵖ bound, including L∞. -/
theorem continuousOn_Icc_memLp_Ioo {E : Type*} [NormedAddCommGroup E]
    {a b : ℝ} {h : ℝ → E} (hh : ContinuousOn h (Icc a b)) (p : ℝ≥0∞) :
    MemLp h p (volume.restrict (Ioo a b)) := by
  have hm : AEStronglyMeasurable h (volume.restrict (Ioo a b)) :=
    hh.aestronglyMeasurable_of_subset_isCompact isCompact_Icc
      measurableSet_Ioo Ioo_subset_Icc_self
  obtain ⟨C, hC⟩ := (isCompact_Icc.image_of_continuousOn hh).isBounded.exists_norm_le
  apply MemLp.of_bound hm C
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  exact hC _ (mem_image_of_mem h (Ioo_subset_Icc_self ht))

/-- A continuous time coefficient times actual L² spatial data is L² in spacetime. -/
theorem continuousOn_time_mul_memLp_two {d : ℕ} {a b : ℝ} {D : Set (Space d)}
    (hbD : Bornology.IsBounded D) {c : ℝ → ℝ} (hc : ContinuousOn c (Icc a b))
    {f : Space d → ℝ} (hf : MemLp f 2 (volume.restrict D)) :
    MemLp (fun z : SpaceTime d => c z.1 * f z.2) 2
      (volume.restrict (Ioo a b ×ˢ D)) := by
  let : IsFiniteMeasure ((volume : Measure (Space d)).restrict D) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using (hbD.measure_lt_top : volume D < ∞)⟩
  rw [spacetime_restrict_eq_prod]
  exact ((continuousOn_Icc_memLp_Ioo hc ∞).comp_fst (volume.restrict D)).mul
    (hf.comp_snd (volume.restrict (Ioo a b)))

/-- The affine derivative path is continuous without requiring second derivatives. -/
theorem finite_interval_affine_derivative_continuousOn
    {a b : ℝ} {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (χ β : FiniteIntervalC1ScalarPath a b) (ψ g : H) :
    ContinuousOn (finiteIntervalAffineDerivativePath χ β ψ g) (Icc a b) :=
  (χ.derivative_continuousOn.smul continuousOn_const).add
    (β.derivative_continuousOn.smul continuousOn_const)

/-- Every term of the physical affine residual is square-integrable when its
two spatial actions have actual L² representatives. -/
theorem finite_interval_affine_source_memLp_two {d : ℕ} {a b : ℝ}
    {D : Set (Space d)} (hbD : Bornology.IsBounded D)
    (χ β : FiniteIntervalC1ScalarPath a b) (ψ g fψ fg : Space d → ℝ)
    (hψ : MemLp ψ 2 (volume.restrict D)) (hg : MemLp g 2 (volume.restrict D))
    (hfψ : MemLp fψ 2 (volume.restrict D)) (hfg : MemLp fg 2 (volume.restrict D)) :
    MemLp (fun z : SpaceTime d => χ.derivative z.1 * ψ z.2 +
      β.derivative z.1 * g z.2 + χ.value z.1 * fψ z.2 + β.value z.1 * fg z.2)
      2 (volume.restrict (Ioo a b ×ˢ D)) := by
  have hχ : ContinuousOn χ.value (Icc a b) := fun t ht =>
    (χ.derivative_hasDerivAt t ht).continuousAt.continuousWithinAt
  have hβ : ContinuousOn β.value (Icc a b) := fun t ht =>
    (β.derivative_hasDerivAt t ht).continuousAt.continuousWithinAt
  exact (((continuousOn_time_mul_memLp_two hbD χ.derivative_continuousOn hψ).add
    (continuousOn_time_mul_memLp_two hbD β.derivative_continuousOn hg)).add
    (continuousOn_time_mul_memLp_two hbD hχ hfψ)).add
    (continuousOn_time_mul_memLp_two hbD hβ hfg)

end MathLeanDirichletHeatKernelBounds.Internal.Variational
