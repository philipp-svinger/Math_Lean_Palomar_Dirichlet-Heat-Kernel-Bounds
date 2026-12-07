/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.PublicBridge
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.MixedNorms

/-! Quantitative L² time sections and their Hilbert-pivot forcing. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ENNReal InnerProductSpace

/-- A product-L² source has domain-L² time sections with exactly the same
temporal norm. The source representative is retained on almost every spatial
section. -/
theorem spacetimeL2_domainSections_norm {d : ℕ} {I : Set ℝ} {D : Set (Space d)}
    (hD : MeasurableSet D) {f : SpaceTime d → ℝ}
    (hf : MemLp f 2 ((volume : Measure (SpaceTime d)).restrict (I ×ˢ D))) :
    ∃ k : Lp (Lp ℝ 2 (volume.restrict D)) 2 (volume.restrict I),
      (∀ᵐ t ∂(volume : Measure ℝ).restrict I,
        (k t : Space d → ℝ) =ᵐ[volume.restrict D] (fun x => f (t, x))) ∧
      ‖k‖ = (eLpNorm f 2
        ((volume : Measure (SpaceTime d)).restrict (I ×ˢ D))).toReal := by
  obtain ⟨k, hk⟩ := spacetimeL2_domainSections hD hf
  refine ⟨k, hk, ?_⟩
  let fm := hf.aestronglyMeasurable.mk f
  have hfm : Measurable fm := hf.aestronglyMeasurable.measurable_mk
  have hrep : f =ᵐ[(volume : Measure (SpaceTime d)).restrict (I ×ˢ D)] fm :=
    hf.aestronglyMeasurable.ae_eq_mk
  have hsectionNorm : ∀ᵐ t ∂(volume : Measure ℝ).restrict I,
      ‖k t‖ₑ = eLpNorm (fun x => f (t, x)) 2 (volume.restrict D) := by
    filter_upwards [hk] with t ht
    rw [Lp.eNorm_def, eLpNorm_congr_ae ht]
  have htimeNorm : eLpNorm k 2 (volume.restrict I) = mixedLpNorm 2 2 I D f := by
    rw [← eLpNorm_eNorm k (Lp.aestronglyMeasurable k)]
    unfold mixedLpNorm
    exact eLpNorm_congr_ae hsectionNorm
  have hproductNorm : mixedLpNorm 2 2 I D f =
      eLpNorm f 2 ((volume : Measure (SpaceTime d)).restrict (I ×ˢ D)) := by
    calc
      mixedLpNorm 2 2 I D f = mixedLpNorm 2 2 I D fm :=
        mixedLpNorm_congr_ae 2 2 I D hrep
      _ = eLpNorm fm 2 ((volume : Measure (SpaceTime d)).restrict (I ×ˢ D)) :=
        mixedLpNorm_two_two_eq_prod I D fm hfm
      _ = eLpNorm f 2 ((volume : Measure (SpaceTime d)).restrict (I ×ˢ D)) :=
        eLpNorm_congr_ae hrep.symm
  have hnorm : eLpNorm k 2 (volume.restrict I) =
      eLpNorm f 2 ((volume : Measure (SpaceTime d)).restrict (I ×ˢ D)) :=
    htimeNorm.trans hproductNorm
  rw [Lp.norm_def]
  exact congrArg ENNReal.toReal hnorm

/-- The Hilbert-pivot forcing of a product-L² source has one exceptional time
set valid for every energy vector, with its L² norm bounded by the pivot norm
times the actual product-L² source norm. -/
theorem spacetimeL2_pivotForcing_norm
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {d : ℕ} {I : Set ℝ} {D : Set (Space d)}
    (T : HilbertTriple V (Lp ℝ 2 (volume.restrict D)))
    (hD : MeasurableSet D) {f : SpaceTime d → ℝ}
    (hf : MemLp f 2 ((volume : Measure (SpaceTime d)).restrict (I ×ˢ D))) :
    ∃ F : Lp (V →L[ℝ] ℝ) 2 (volume.restrict I),
      (∀ᵐ t ∂(volume : Measure ℝ).restrict I, ∀ v : V,
        F t v = ∫ x in D, f (t, x) * (T.inclusion v) x) ∧
      ‖F‖ ≤ ‖T.pivotCLM‖ * (eLpNorm f 2
        ((volume : Measure (SpaceTime d)).restrict (I ×ˢ D))).toReal := by
  obtain ⟨k, hk, hknorm⟩ := spacetimeL2_domainSections_norm hD hf
  let F := T.pivotCLM.compLp k
  refine ⟨F, ?_, ?_⟩
  · filter_upwards [T.pivotCLM.coeFn_compLp k, hk] with t ht hk v
    have hp := congrArg (fun L : V →L[ℝ] ℝ => L v) ht
    change F t v = inner ℝ (k t) (T.inclusion v) at hp
    rw [hp, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hk] with x hx
    simp only [RCLike.inner_apply, conj_trivial, hx, mul_comm]
  · calc
      ‖F‖ ≤ ‖T.pivotCLM‖ * ‖k‖ := T.pivotCLM.norm_compLp_le k
      _ = ‖T.pivotCLM‖ * (eLpNorm f 2
          ((volume : Measure (SpaceTime d)).restrict (I ×ˢ D))).toReal := by
        rw [hknorm]

end MathLeanDirichletHeatKernelBounds.Internal.Variational
