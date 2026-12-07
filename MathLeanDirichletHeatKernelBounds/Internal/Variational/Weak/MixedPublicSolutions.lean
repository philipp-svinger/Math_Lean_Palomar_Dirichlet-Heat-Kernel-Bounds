/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.MixedPublicTestingLimit
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.MixedPublicPairing

/-! Concrete public representatives of tensor solutions with represented total forcing. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set Filter
open MathLeanDirichletHeatKernelBounds.Internal
open scoped Topology ENNReal InnerProductSpace

/-- A tensor solution whose total forcing is represented by an actual function
has a public weak-solution representative. The chosen representative retains
every section of its continuous trace. The source hypothesis characterizes the
total functional on energy tests; it is independent of the solution. -/
theorem mixedTensor_isWeakSolution_of_represented_source
    {d : ℕ} (hd : 0 < d) {s Λ a b : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hab : a < b) (D : Set (Space d)) (hD : IsOpen D) (hbD : Bornology.IsBounded D) :
    letI : NormedAddCommGroup (HsZero d s D) := inferInstance
    letI : InnerProductSpace ℝ (HsZero d s D) := inferInstance
    ∀ (T : HilbertTriple (HsZero d s D) (Lp ℝ 2 (volume.restrict D)))
      (_hT : T.inclusion = HsZero.toL2DomainCLM s D) (A : MeasurableEnergyForm T)
      (K : Kernel d) (_hΛ : 0 ≤ Λ)
      (_hKm : Measurable (fun z : ℝ × Space d × Space d => K z.1 z.2.1 z.2.2))
      (_hK : ∀ t x y, x ≠ y →
        K t x y ≤ ENNReal.ofReal (Λ / ‖x - y‖ ^ ((d : ℝ) + 2 * s)))
      (_hA : ∀ t v w, A.formOperator t v w =
        energyForm K t (Hs.toL2 s (v : Hs d s)) (Hs.toL2 s (w : Hs d s)))
      (w : Lp (HsZero d s D) 2 (volume.restrict (Ioo a b)))
      (h : ℝ → Lp ℝ 2 (volume.restrict D)) (_hh : ContinuousOn h (Icc a b))
      (_hae : h =ᵐ[volume.restrict (Ioo a b)] (fun t => T.inclusion (w t)))
      (F₀ : Lp (HsZero d s D →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b)))
      (k : ℝ → Lp ℝ 2 (volume.restrict D)) (_hk : Integrable k (volume.restrict (Ioo a b)))
      (F : ParabolicEnergy d s D (Ioo a b) →L[ℝ] ℝ)
      (f : SpaceTime d → ℝ) (_hf : AEStronglyMeasurable f (volume.restrict (Ioo a b ×ˢ D)))
      (_hF : ∀ (W : ParabolicEnergy d s D (Ioo a b)) (φ : SpaceTime d → ℝ),
        ParabolicEnergy.Represents W φ →
        Integrable (fun z => f z * φ z) (volume.restrict (Ioo a b ×ˢ D)) ∧
        (∫ t in Ioo a b, F₀ t (W.val.1 t)) +
          (∫ t in Ioo a b, T.pivot (k t) (W.val.1 t)) + F W =
          ∫ z in Ioo a b ×ˢ D, f z * φ z)
      (_heq : ∀ (η : ℝ → ℝ) (hη : ContDiff ℝ (↑(⊤ : ℕ∞)) η)
        (hc : HasCompactSupport η), tsupport η ⊆ Ioo a b → ∀ v : HsZero d s D,
        -(∫ t in Ioo a b, deriv η t * T.pivot (T.inclusion (w t)) v) +
          (∫ t in Ioo a b, η t * A.formOperator t (w t) v) =
          (∫ t in Ioo a b, η t * F₀ t v) +
          (∫ t in Ioo a b, η t * T.pivot (k t) v) +
          F (EnergyIntersection.smoothTensor (V := HsZero d s D)
            (parabolicEnergyInclusion d s D) (Ioo a b) η hη.continuous hc v)),
      ∃ u : SpaceTime d → ℝ, IsWeakSolution s K (Ioo a b) D u f ∧
        (∀ t x, x ∉ D → u (t, x) = 0) ∧
        (∀ t ∈ Icc a b, ∃ hm : MemLp (fun x => u (t, x)) 2 (volume.restrict D),
          hm.toLp (fun x => u (t, x)) = h t) := by
  let : NormedAddCommGroup (HsZero d s D) := inferInstance
  let : InnerProductSpace ℝ (HsZero d s D) := inferInstance
  intro T hT A K hΛ hKm hK hA w h hh hae F₀ k hk F f hf hF heq
  have hs : 0 ≤ (d : ℝ) + 2 * s :=
    add_nonneg (Nat.cast_nonneg d) (mul_nonneg (by norm_num) hs0.le)
  have hae' : h =ᵐ[volume.restrict (Ioo a b)]
      (fun t => HsZero.toL2Domain s D (w t)) := by
    simpa only [hT, HsZero.toL2DomainCLM_apply] using hae
  obtain ⟨u, hum, hu0, hsec, hrep, _, huE, hinf, htwo, _, htail⟩ :=
    energyRepresentative_zeroExterior hs D hD.measurableSet hbD
      (w : ℝ → HsZero d s D) (Lp.memLp w) h hh hae'
  refine ⟨u, ?_, hu0, hsec⟩
  have hwHs : MemLp (fun t => (w t : Hs d s)) 2 (volume.restrict (Ioo a b)) :=
    (Lp.memLp w).of_le
      (continuous_subtypeVal.comp_aestronglyMeasurable (Lp.memLp w).aestronglyMeasurable)
      (Eventually.of_forall fun _ => le_rfl)
  have huL2 : MemLp u 2 (volume.restrict (Ioo a b ×ˢ univ)) :=
    (memLp_iff_eLpNorm_of_ne_zero (p := 2) (by norm_num)).2
      (energyRepresentative_integratedEnergy (fun t => (w t : Hs d s)) hwHs u hum hrep).1
  have huD : MemLp u 2 (volume.restrict (Ioo a b ×ˢ D)) :=
    huL2.mono_measure (Measure.restrict_mono (prod_mono_right (subset_univ D)) le_rfl)
  refine ⟨isOpen_Ioo, hD, hbD, hum, hf, hinf, htwo,
    ⟨univ, isOpen_univ, subset_univ _, ?_⟩, htail, ?_⟩
  · exact lt_of_le_of_lt (lintegral_mono fun t =>
      fractionalEnergy_mono s (fun x => u (t, x)) (subset_univ D) Subset.rfl) huE
  · intro φ φt hφ
    have htests := mixedTensor_publicTest_variational_identity hd hs0 hs1 hab hD hbD
      T hT A w F₀ k hk F heq φ φt hφ
    let v : Lp (HsZero d s D) 2 (volume.restrict (Ioo a b)) := Classical.choose htests
    have htestsV := Classical.choose_spec htests
    let z : Lp (Lp ℝ 2 (volume.restrict D)) 2 (volume.restrict (Ioo a b)) :=
      Classical.choose htestsV
    have htestsZ := Classical.choose_spec htestsV
    let W : ParabolicEnergy d s D (Ioo a b) := Classical.choose htestsZ
    have hp := Classical.choose_spec htestsZ
    have hWv : W.val.1 = v := hp.1
    have hWrep : ParabolicEnergy.Represents W φ := hp.2.1
    have hz := hp.2.2.1
    have he := hp.2.2.2.2.2.2.2
    let Q := parabolicEnergyInclusion d s D
    have hv : ∀ᵐ t ∂volume.restrict (Ioo a b),
        (Q (v t) : Space d → ℝ) =ᵐ[volume] (fun x => φ (t, x)) := by
      simpa only [hWv] using hWrep.2
    have huQ : ∀ᵐ t ∂volume.restrict (Ioo a b),
        (Q (w t) : Space d → ℝ) =ᵐ[volume] (fun x => u (t, x)) := by
      filter_upwards [hrep] with t ht
      exact ht.symm
    have hTQ : T.inclusion =
        (LpToLpRestrictCLM (Space d) ℝ ℝ volume 2 D).comp Q := hT
    have htime := representedTest_timePair_eq T Q hTQ w z u φt huQ hz
    have hform := representedTest_formPair_eq T A Q K hA w v u φ huQ hv
    have hsource := hF W φ hWrep
    have hsourceEq : (∫ t in Ioo a b, F₀ t (v t)) +
        (∫ t in Ioo a b, ⟪k t, T.inclusion (v t)⟫_ℝ) + F W =
        ∫ z in Ioo a b ×ˢ D, f z * φ z := by
      simpa only [hWv, HilbertTriple.pivot_apply] using hsource.2
    have hprod : Integrable (fun z => f z * φ z)
        ((volume.restrict (Ioo a b)).prod (volume.restrict D)) := by
      rw [← spacetime_restrict_eq_prod]
      exact hsource.1
    have hsourceIterated : (∫ z in Ioo a b ×ˢ D, f z * φ z) =
        ∫ t in Ioo a b, ∫ x in D, f (t, x) * φ (t, x) := by
      rw [spacetime_restrict_eq_prod]
      exact integral_prod _ hprod
    refine ⟨(publicTest_l2Pair_integrable huD huD hφ).1, hsource.1,
      publicTest_fullPair_integrable hΛ hKm hK hum huE hφ, ?_⟩
    have hleft := congrArg₂ (fun x y : ℝ => -x + y) htime hform.2
    exact hleft.symm.trans (he.trans (hsourceEq.trans hsourceIterated))

end MathLeanDirichletHeatKernelBounds.Internal.Variational
