/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.Derivative
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.ZeroExteriorSpace

/-! Public compact time tensor tests with arbitrary zero-exterior energy vectors. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ContDiff ENNReal

/-- A pointwise zero-exterior representative of an arbitrary energy vector. -/
def energyTestRep {d : ℕ} {s : ℝ} {D : Set (Space d)} (v : HsZero d s D) :
    Space d → ℝ := D.indicator (Hs.toL2 s (v : Hs d s))

/-- Zero extension preserves the full energy and the represented L² class. -/
theorem energyTestRep_spec {d : ℕ} {s : ℝ} {D : Set (Space d)}
    (hD : MeasurableSet D) (v : HsZero d s D) :
    energyTestRep v =ᵐ[volume] (Hs.toL2 s (v : Hs d s) : Space d → ℝ) ∧
    MemHs s (energyTestRep v) ∧ (∀ x ∉ D, energyTestRep v x = 0) := by
  have hae : energyTestRep v =ᵐ[volume] (Hs.toL2 s (v : Hs d s) : Space d → ℝ) :=
    indicator_ae_eq_of_restrict_compl_ae_eq_zero hD
    (HsZero.exterior_ae_zero s D v)
  have hv := Hs.memHs_rep s (v : Hs d s)
  refine ⟨hae, ⟨hv.1.ae_eq hae.symm, ?_⟩, ?_⟩
  · rw [fractionalEnergy_congr_ae s univ univ hae]
    exact hv.2
  · intro x hx
    exact indicator_of_notMem hx _

private theorem tensor_memLp {d : ℕ} (I : Set ℝ) {η : ℝ → ℝ}
    {w : Space d → ℝ} (hη : MemLp η 2 (volume.restrict I))
    (hw : MemLp w 2 volume) :
    MemLp (fun z : SpaceTime d => η z.1 * w z.2) 2
      (volume.restrict (I ×ˢ univ)) := by
  rw [spacetime_restrict_eq_prod, Measure.restrict_univ]
  apply (memLp_two_iff_integrable_sq
    (hη.aestronglyMeasurable.comp_fst.mul hw.aestronglyMeasurable.comp_snd)).2
  simpa only [Pi.mul_apply, mul_pow] using hη.integrable_sq.mul_prod hw.integrable_sq

/-- Compact smooth time factors times arbitrary energy vectors are public tests.
Boundedness alone gives compact spatial support. -/
theorem energyTensor_isWeakTestFunction {d : ℕ} {s : ℝ} {D : Set (Space d)}
    (hD : MeasurableSet D) (hbD : Bornology.IsBounded D) (I : Set ℝ)
    (v : HsZero d s D) (η : ℝ → ℝ) (hη : ContDiff ℝ ∞ η)
    (hc : HasCompactSupport η) (hI : tsupport η ⊆ I) :
    IsWeakTestFunction s I D (fun z => η z.1 * energyTestRep v z.2)
      (fun z => deriv η z.1 * energyTestRep v z.2) := by
  have hv := energyTestRep_spec hD v
  have hη' : ContDiff ℝ ∞ (deriv η) := (contDiff_infty_iff_deriv.mp hη).2
  have hηLp : MemLp η 2 (volume.restrict I) :=
    (hη.continuous.memLp_of_hasCompactSupport hc).mono_measure Measure.restrict_le_self
  have hη'Lp : MemLp (deriv η) 2 (volume.restrict I) :=
    (hη'.continuous.memLp_of_hasCompactSupport hc.deriv).mono_measure
      Measure.restrict_le_self
  have hsupp : tsupport (fun z : SpaceTime d => η z.1 * energyTestRep v z.2) ⊆
      tsupport η ×ˢ closure D := by
    apply closure_minimal _ ((isClosed_tsupport η).prod isClosed_closure)
    intro z hz
    have hn := mul_ne_zero_iff.mp hz
    refine ⟨subset_tsupport η hn.1, subset_closure ?_⟩
    by_contra hx
    exact hn.2 (hv.2.2 z.2 hx)
  refine ⟨⟨tensor_memLp I hηLp hv.2.1.1, tensor_memLp I hη'Lp hv.2.1.1, ?_⟩,
    ?_, ?_, ?_, ?_⟩
  · intro ρ hρ hρc hρI
    apply Filter.Eventually.of_forall
    intro x
    have hi₁ : (∫ t in I, η t * deriv ρ t) = ∫ t, η t * deriv ρ t := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro t ht
      rw [image_eq_zero_of_notMem_tsupport (fun hn => ht (hI hn)), zero_mul]
    have hi₂ : (∫ t in I, deriv η t * ρ t) = ∫ t, deriv η t * ρ t := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro t ht
      rw [image_eq_zero_of_notMem_tsupport (fun hn => ht (hρI hn)), mul_zero]
    simp_rw [mul_right_comm (η _) (energyTestRep v x),
      mul_right_comm (deriv η _) (energyTestRep v x)]
    rw [integral_mul_const, integral_mul_const, hi₁, hi₂,
      smoothTime_integral_mul_deriv η ρ hη hρ hc hρc]
    ring
  · apply ae_restrict_of_ae_restrict_of_subset (prod_mono (subset_univ I) Subset.rfl)
    apply ae_restrict_of_forall_mem (MeasurableSet.univ.prod hD.compl)
    intro z hz
    simp [hv.2.2 z.2 hz.2]
  · exact (hc.isCompact.prod hbD.isCompact_closure).of_isClosed_subset
      (isClosed_tsupport _) hsupp
  · exact hsupp.trans (prod_mono hI (subset_univ _))
  · simp_rw [fractionalEnergy_smul]
    rw [lintegral_mul_const' _ _ hv.2.1.2.ne]
    apply ENNReal.mul_lt_top _ hv.2.1.2
    exact lt_top_iff_ne_top.mpr ((lintegral_ofReal_ne_top_iff_integrable
      (hηLp.integrable_sq.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun t => sq_nonneg (η t))).2 hηLp.integrable_sq)

/-- Inserting the tensor test into the public equation yields the scalar
distributional variational identity. -/
theorem publicWeak_tensor_identity {d : ℕ} {s : ℝ} {D : Set (Space d)}
    {I : Set ℝ} {K : Kernel d} {u f : SpaceTime d → ℝ}
    (hu : IsWeakSolution s K I D u f) (v : HsZero d s D)
    (η : ℝ → ℝ) (hη : ContDiff ℝ ∞ η) (hc : HasCompactSupport η)
    (hI : tsupport η ⊆ I) :
    -(∫ t in I, deriv η t * ∫ x in D, u (t, x) * energyTestRep v x) +
      (∫ t in I, η t * energyForm K t (fun x => u (t, x)) (energyTestRep v)) =
      ∫ t in I, η t * ∫ x in D, f (t, x) * energyTestRep v x := by
  have ht := energyTensor_isWeakTestFunction hu.2.1.measurableSet hu.2.2.1 I v η hη hc hI
  have he := (hu.2.2.2.2.2.2.2.2.2 _ _ ht).2.2.2
  convert he using 1
  · congr 1
    · congr 1
      apply setIntegral_congr_fun hu.1.measurableSet
      intro t _
      dsimp only
      rw [← integral_const_mul]
      congr 1
      ext x
      ring
    · apply setIntegral_congr_fun hu.1.measurableSet
      intro t _
      unfold energyForm
      simp_rw [← mul_sub, ← mul_assoc, mul_comm (u (t, _) - u (t, _)) (η t),
        mul_assoc, integral_const_mul]
      ring
  · apply setIntegral_congr_fun hu.1.measurableSet
    intro t _
    dsimp only
    rw [← integral_const_mul]
    congr 1
    ext x
    ring

end MathLeanDirichletHeatKernelBounds.Internal.Variational
