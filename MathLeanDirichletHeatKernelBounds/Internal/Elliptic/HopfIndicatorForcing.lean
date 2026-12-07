/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.ExteriorIndicatorSource
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.Cylinders
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.ExteriorTimeLift
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.PivotPublicSolutions
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.PublicSourceSubtraction

/-! The signed source left by removing the separated exterior datum. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Set Variational
open scoped ENNReal

/-- The stationary indicator is a weak solution with its actual negative kernel
mass, even when the kernel varies in time. Separation permits the public
interaction-energy class at every fractional order. -/
theorem exterior_indicator_isWeakSolution_with_signed_mass
    {d : ℕ} (hd : 0 < d) {s lower upper a b : ℝ}
    (hs : 0 < s) (hs₁ : s < 1)
    (D B : Set (Space d)) (hD : IsOpen D) (hB : MeasurableSet B)
    (hDb : Bornology.IsBounded D) (hBb : Bornology.IsBounded B)
    {δ : ℝ} (hδ : 0 < δ) (hsep : ∀ x ∈ D, ∀ y ∈ B, δ ≤ ‖x - y‖)
    (K : Kernel d) (hK : IsEllipticKernel s lower upper K)
    (hlower : 0 < lower) (hupper : lower ≤ upper) :
    let g : SpaceTime d → ℝ := fun z => B.indicator (fun _ => (1 : ℝ)) z.2
    let f : SpaceTime d → ℝ := fun z => -(∫ y in B, (K z.1 z.2 y).toReal)
    IsWeakSolution s K (Ioo a b) D g f ∧
      MemLp f 2 (volume.restrict (Ioo a b ×ˢ D)) := by
  intro g f
  let I := Ioo a b
  have hDmeas : MeasurableSet D := hD.measurableSet
  let : IsFiniteMeasure ((volume : Measure ℝ).restrict I) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure ((volume : Measure (SpaceTime d)).restrict (I ×ˢ D)) := by
    refine isFiniteMeasure_restrict.mpr ?_
    rw [show (volume : Measure (SpaceTime d)) (I ×ˢ D) = volume I * volume D from
      Measure.prod_prod I D]
    exact ENNReal.mul_ne_top measure_Ioo_lt_top.ne hDb.measure_lt_top.ne
  have hOne : MemLp (fun _ : ℝ => (1 : ℝ)) 2 (volume.restrict I) := memLp_const 1
  have hgData := exteriorBall_timeLift hd ⟨hs, hs₁⟩ D B hDmeas hB hDb hBb δ hδ hsep
    (fun _ => 1) hOne
  have hg : AEStronglyMeasurable g (volume.restrict (I ×ˢ univ)) ∧
      MemLp g 2 (volume.restrict (I ×ˢ D)) ∧
      (∫⁻ t in I, fractionalEnergy s D univ (fun x => g (t, x))) < ∞ ∧
      (∫⁻ t in I, weightedTailNorm s (fun x => g (t, x))) < ∞ ∧
      ∀ t x, x ∈ D → g (t, x) = 0 := by
    simpa only [g, one_mul] using
      (show _ ∧ _ ∧ _ ∧ _ ∧ _ from
        ⟨hgData.1, hgData.2.1, hgData.2.2.1, hgData.2.2.2.1, hgData.2.2.2.2.1⟩)
  have hKernelMeas : Measurable (fun z : SpaceTime d × Space d =>
      (K z.1.1 z.1.2 z.2).toReal) :=
    ENNReal.measurable_toReal.comp (hK.1.comp
      (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd)))
  have hfMeas : Measurable f :=
    (hKernelMeas.stronglyMeasurable.integral_prod_right'
      (ν := volume.restrict B)).measurable.neg
  have hf : MemLp f 2 (volume.restrict (I ×ˢ D)) := by
    apply MemLp.of_bound hfMeas.aestronglyMeasurable
      ((upper / δ ^ ((d : ℝ) + 2 * s)) * (volume B).toReal)
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod hDmeas)] with z hz
    rw [Real.norm_eq_abs]
    exact exteriorIndicator_signedKernelSource_abs_bound hd hs hB hBb δ hδ hsep
      hK hlower hupper z.1 z.2 hz.2
  have hInner (t : ℝ) : eLpNorm (fun x => g (t, x)) 2 (volume.restrict D) = 0 := by
    trans eLpNorm (0 : Space d → ℝ) 2 (volume.restrict D)
    · apply eLpNorm_congr_ae
      filter_upwards [ae_restrict_mem hDmeas] with x hx
      exact hg.2.2.2.2 t x hx
    · exact eLpNorm_zero
  have hMixed (p : ℝ≥0∞) : mixedLpNorm p 2 I D g = 0 := by
    unfold mixedLpNorm
    simp_rw [hInner]
    exact eLpNorm_zero
  refine ⟨⟨isOpen_Ioo, hD, hDb, hg.1, hf.aestronglyMeasurable,
     (hMixed ∞).trans_lt (by simp : (0 : ℝ≥0∞) < ∞), (hMixed 2).trans_lt (by simp : (0 : ℝ≥0∞) < ∞),
     ⟨univ, isOpen_univ, subset_univ _, hg.2.2.1⟩, hg.2.2.2.1, ?_⟩, hf⟩
  intro φ φt hφ
  have hφD : MemLp φ 2 (volume.restrict (I ×ˢ D)) :=
    hφ.1.1.mono_measure (Measure.restrict_mono (prod_mono_right (subset_univ _)) le_rfl)
  have hForcing : Integrable (fun z => f z * φ z) (volume.restrict (I ×ˢ D)) :=
    memLp_one_iff_integrable.mp (hf.smul hφD)
  have hTime : (∫ t in I, ∫ x in D, g (t, x) * φt (t, x)) = 0 := by
    have he (t : ℝ) : (∫ x in D, g (t, x) * φt (t, x)) = ∫ _x in D, (0 : ℝ) := by
      apply setIntegral_congr_fun hDmeas
      intro x hx
      change g (t, x) * φt (t, x) = 0
      rw [hg.2.2.2.2 t x hx, zero_mul]
    simp_rw [he, integral_zero]
  refine ⟨(publicTest_l2Pair_integrable hg.2.1 hg.2.1 hφ).1, hForcing,
    publicTest_interactionFullPair_integrable hDmeas (hlower.le.trans hupper)
      hK.1 (fun t x y hxy => (hK.2.2 t x y hxy).2) hg.1 hg.2.2.1 hφ, ?_⟩
  rw [hTime, neg_zero, zero_add]
  obtain ⟨V, hV⟩ := publicTest_energyPath hφ
  apply integral_congr_ae
  filter_upwards [hV] with t ht
  have hEq := exteriorIndicator_signedKernelSource_energyForm_identity hd ⟨hs, hs₁⟩
    D B hDmeas hB hDb hBb δ hδ hsep hK hlower hupper t (V t)
  rw [← energyForm_congr_ae K t EventuallyEq.rfl ht]
  refine hEq.trans (integral_congr_ae ?_)
  filter_upwards [ae_restrict_of_ae ht] with x hx
  exact congrArg (fun v : ℝ => f (t, x) * v) hx

/-- Removing the prescribed indicator from a homogeneous solution gives the
actual zero-exterior equation with positive donor kernel mass. -/
theorem exterior_indicator_subtraction_isWeakSolution
    {d : ℕ} (hd : 0 < d) {s lower upper a b : ℝ}
    (hs : 0 < s) (hs₁ : s < 1)
    (D B : Set (Space d)) (hD : IsOpen D) (hB : MeasurableSet B)
    (hDb : Bornology.IsBounded D) (hBb : Bornology.IsBounded B)
    {δ : ℝ} (hδ : 0 < δ) (hsep : ∀ x ∈ D, ∀ y ∈ B, δ ≤ ‖x - y‖)
    (K : Kernel d) (hK : IsEllipticKernel s lower upper K)
    (hlower : 0 < lower) (hupper : lower ≤ upper) (u : SpaceTime d → ℝ)
    (hu : IsWeakSolution s K (Ioo a b) D u 0)
    (huExt : ∀ t x, x ∉ D → u (t, x) = B.indicator (fun _ => (1 : ℝ)) x) :
    let w : SpaceTime d → ℝ := fun z => u z - B.indicator (fun _ => (1 : ℝ)) z.2
    let F : SpaceTime d → ℝ := fun z => ∫ y in B, (K z.1 z.2 y).toReal
    IsWeakSolution s K (Ioo a b) D w F ∧
      (∀ t x, x ∉ D → w (t, x) = 0) ∧
      MemLp F 2 (volume.restrict (Ioo a b ×ˢ D)) := by
  intro w F
  obtain ⟨hg, hSource⟩ := exterior_indicator_isWeakSolution_with_signed_mass hd hs hs₁
    D B hD hB hDb hBb hδ hsep K hK hlower hupper (a := a) (b := b)
  refine ⟨?_, ?_, ?_⟩
  · simpa only [w, F, Pi.zero_apply, zero_sub, neg_neg] using publicWeakSolution_sub_sources hu hg
  · intro t x hx
    exact sub_eq_zero.mpr (huExt t x hx)
  · refine hSource.neg.ae_eq (Eventually.of_forall fun z => ?_)
    change -(-(∫ y in B, (K z.1 z.2 y).toReal)) = _
    exact neg_neg _

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic

end
