/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.BallCutoffRegionalNearSource
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.BallCutoffRegionalZeroPath
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.BallCutoffRegionalCommutator
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.PublicRegionalData
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.LocalEnergyTailSections
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.PublicCutoffTesting
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Hilbert.KernelForms

/-! The tensor equation for the ball cutoff uses the original weak solution and local
zero-exterior data on the same ball. The cutoff path and both correction sources require no larger
buffer. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ENNReal InnerProductSpace

private theorem localized_tensor_scalar_algebra (p A G k f : ℝ)
    (h : -p + (A - G - k) = f) : -p + A = G + k + f := by
  linarith only [h]

private theorem localized_tensor_commutator_algebra (A a G k : ℝ)
    (h : A - a = G + k) : a = A - G - k := by
  linarith only [h]

private theorem localized_tensor_integral_algebra
    (μ : Measure ℝ) (ζ a A G k : ℝ → ℝ) (p f : ℝ)
    (hA : Integrable (fun t => ζ t * A t) μ)
    (hG : Integrable (fun t => ζ t * G t) μ)
    (hk : Integrable (fun t => ζ t * k t) μ)
    (ha : a =ᵐ[μ] (fun t => A t - G t - k t))
    (heq : -p + (∫ t, ζ t * a t ∂μ) = f) :
    -p + (∫ t, ζ t * A t ∂μ) =
      (∫ t, ζ t * G t ∂μ) + (∫ t, ζ t * k t ∂μ) + f := by
  have hpoint : (fun t => ζ t * a t) =ᵐ[μ]
      (fun t => (ζ t * A t - ζ t * G t) - ζ t * k t) := by
    filter_upwards [ha] with t ht
    rw [ht, mul_sub, mul_sub]
  have hint : (∫ t, ζ t * a t ∂μ) =
      (∫ t, ζ t * A t ∂μ) - (∫ t, ζ t * G t ∂μ) -
        (∫ t, ζ t * k t ∂μ) := by
    have h₁ : (∫ t, ζ t * A t - ζ t * G t - ζ t * k t ∂μ) =
        (∫ t, ζ t * A t - ζ t * G t ∂μ) - ∫ t, ζ t * k t ∂μ := by
      simpa only [Pi.sub_apply] using integral_sub (hA.sub hG) hk
    have h₂ : (∫ t, ζ t * A t - ζ t * G t ∂μ) =
        (∫ t, ζ t * A t ∂μ) - ∫ t, ζ t * G t ∂μ := by
      simpa only [Pi.sub_apply] using integral_sub hA hG
    exact (integral_congr_ae hpoint).trans
      (h₁.trans (congrArg (fun z : ℝ => z - ∫ t, ζ t * k t ∂μ) h₂))
  exact localized_tensor_scalar_algebra _ _ _ _ _ (hint ▸ heq)

private theorem localized_tensor_integrable_terms
    {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : HilbertTriple V H) (A : MeasurableEnergyForm T) (I : Set ℝ)
    (W : Lp V 2 (volume.restrict I))
    (G : Lp (V →L[ℝ] ℝ) 2 (volume.restrict I))
    (k : ℝ → H) (hk : Integrable k (volume.restrict I))
    (ζ : ℝ → ℝ) (hζ : ContDiff ℝ (↑(⊤ : ℕ∞)) ζ)
    (hζc : HasCompactSupport ζ) (v : V) :
    Integrable (fun t => ζ t * A.formOperator t ((W : ℝ → V) t) v)
        (volume.restrict I) ∧
    Integrable (fun t => ζ t * (G : ℝ → V →L[ℝ] ℝ) t v)
        (volume.restrict I) ∧
    Integrable (fun t => ζ t * T.pivot (k t) v) (volume.restrict I) := by
  let μ := volume.restrict I
  let E : (V →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ v
  have hζ₂ : MemLp ζ 2 μ :=
    (hζ.continuous.memLp_of_hasCompactSupport hζc).mono_measure
      Measure.restrict_le_self
  have hζTop : MemLp ζ ⊤ μ :=
    hζ.continuous.memLp_top_of_hasCompactSupport hζc μ
  have hi (P : Lp (V →L[ℝ] ℝ) 2 μ) :
      Integrable (fun t => ζ t * (P : ℝ → V →L[ℝ] ℝ) t v) μ :=
    memLp_one_iff_integrable.mp (hζ₂.mul (E.comp_memLp' (Lp.memLp P)))
  have hform : (fun t => ζ t * (A.timeAction μ W) t v) =ᵐ[μ]
      (fun t => ζ t * A.formOperator t ((W : ℝ → V) t) v) := by
    filter_upwards [A.timeAction_apply_ae W] with t ht
    exact congrArg (fun L : V →L[ℝ] ℝ => ζ t * L v) ht
  have hki : Integrable (fun t => (E.comp T.pivotCLM) (k t)) μ :=
    (E.comp T.pivotCLM).integrable_comp hk
  refine ⟨(hi (A.timeAction μ W)).congr hform, hi G, ?_⟩
  change Integrable (ζ * fun t => (E.comp T.pivotCLM) (k t)) μ
  exact memLp_one_iff_integrable.mp
    (hζTop.mul (memLp_one_iff_integrable.mpr hki))

/-- Construct the zero-exterior cutoff path, its regional near source, its
separated far source, and the resulting tensor equation on
`Ω ∩ B(x₀,7R/8)` from the original public weak solution on `Ω ∩ B(x₀,R)`. -/
theorem publicWeak_ballCutoff_tensor_equation_exactRadius
    {d : ℕ} (hd : 0 < d) {s lambda Lambda : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) {a b : ℝ}
    (Ω : Set (Space d)) (hΩ : IsOpen Ω) (x₀ : Space d)
    {R : ℝ} (hR : 0 < R) {K : Kernel d}
    (hK : IsEllipticKernel s lambda Lambda K)
    (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda)
    {u f : SpaceTime d → ℝ}
    (hu : IsWeakSolution s K (Ioo a b)
      (Ω ∩ Metric.ball x₀ R) u f)
    (hzero : u =ᵐ[volume.restrict
      (Ioo a b ×ˢ (Metric.ball x₀ R \ Ω))] 0) :
    let I : Set ℝ := Ioo a b
    let N : Set (Space d) := Metric.ball x₀ R
    let E : Set (Space d) := Ω ∩ Metric.ball x₀ (7 * R / 8)
    let hE : IsOpen E := hΩ.inter Metric.isOpen_ball
    let hbE : Bornology.IsBounded E := Metric.isBounded_ball.subset inter_subset_right
    letI : NormedAddCommGroup (HsZero d s E) := inferInstance
    letI : InnerProductSpace ℝ (HsZero d s E) := inferInstance
    let T : HilbertTriple (HsZero d s E) (Lp ℝ 2 (volume.restrict E)) :=
      energyTriple hd s hs0 hs1 E hE
    let A : MeasurableEnergyForm T :=
      kernelEnergyForm hd hs0 hs1 E hE hbE hK hlambda hLambda
    ∃ (W : Lp (HsZero d s E) 2 (volume.restrict I))
      (G : Lp (HsZero d s E →L[ℝ] ℝ) 2 (volume.restrict I))
      (k : ℝ → Lp ℝ 2 (volume.restrict E)),
      (∀ᵐ t ∂volume.restrict I,
        (Hs.toL2 s ((W : ℝ → HsZero d s E) t : Hs d s) : Space d → ℝ)
          =ᵐ[volume] (fun x => ballCutoff x₀ R hR x * u (t, x))) ∧
      (∀ᵐ t ∂volume.restrict I, ∀ v : HsZero d s E,
        (G : ℝ → HsZero d s E →L[ℝ] ℝ) t v =
          localInteractionPair K t N N
            (fun x => ballCutoff x₀ R hR x * u (t, x)) (energyTestRep v) -
          localInteractionPair K t N N (fun x => u (t, x))
            (fun x => ballCutoff x₀ R hR x * energyTestRep v x)) ∧
      Integrable k (volume.restrict I) ∧
      (∀ᵐ t ∂volume.restrict I,
        (k t : Space d → ℝ) =ᵐ[volume.restrict E]
          (fun x => separatedTailSource K N (ballCutoff x₀ R hR) u t x)) ∧
      (∀ᵐ t ∂volume.restrict I, ∀ v : HsZero d s E,
        IntegrableOn
            (fun x => separatedTailSource K N (ballCutoff x₀ R hR) u t x *
              energyTestRep v x) E volume ∧
          ⟪k t, HsZero.toL2Domain s E v⟫_ℝ =
            ∫ x in E, separatedTailSource K N (ballCutoff x₀ R hR) u t x *
              energyTestRep v x) ∧
      (∀ᵐ t ∂volume.restrict I, ∀ v : HsZero d s E,
        Integrable
          (energyIntegrand K t
            (fun x => ballCutoff x₀ R hR x * u (t, x)) (energyTestRep v)) volume ∧
        Integrable
          (energyIntegrand K t (fun x => u (t, x))
            (fun x => ballCutoff x₀ R hR x * energyTestRep v x)) volume ∧
        energyForm K t (fun x => ballCutoff x₀ R hR x * u (t, x))
            (energyTestRep v) -
          energyForm K t (fun x => u (t, x))
            (fun x => ballCutoff x₀ R hR x * energyTestRep v x) =
          (G : ℝ → HsZero d s E →L[ℝ] ℝ) t v + T.pivot (k t) v) ∧
      ∀ (ζ : ℝ → ℝ), ContDiff ℝ (↑(⊤ : ℕ∞)) ζ → HasCompactSupport ζ →
        tsupport ζ ⊆ I → ∀ v : HsZero d s E,
        -(∫ t in I, deriv ζ t *
            T.pivot (T.inclusion ((W : ℝ → HsZero d s E) t)) v) +
          (∫ t in I, ζ t *
            A.formOperator t ((W : ℝ → HsZero d s E) t) v) =
          (∫ t in I, ζ t *
            (G : ℝ → HsZero d s E →L[ℝ] ℝ) t v) +
            (∫ t in I, ζ t * T.pivot (k t) v) +
            (∫ t in I, ζ t * ∫ x in E,
              (ballCutoff x₀ R hR x * f (t, x)) * energyTestRep v x) := by
  let I : Set ℝ := Ioo a b
  let N : Set (Space d) := Metric.ball x₀ R
  let E : Set (Space d) := Ω ∩ Metric.ball x₀ (7 * R / 8)
  have hN : MeasurableSet N := Metric.isOpen_ball.measurableSet
  have hE : IsOpen E := hΩ.inter Metric.isOpen_ball
  have hEset : MeasurableSet E := hE.measurableSet
  have hbE : Bornology.IsBounded E := Metric.isBounded_ball.subset inter_subset_right
  have hED : E ⊆ Ω ∩ N := by
    intro x hx
    refine ⟨hx.1, ?_⟩
    change dist x x₀ < R
    have hx' : dist x x₀ < 7 * R / 8 := hx.2
    nlinarith [hR]
  let exactNormedAddCommGroup : NormedAddCommGroup (HsZero d s E) := inferInstance
  let exactInnerProductSpaceHsZero : InnerProductSpace ℝ (HsZero d s E) := inferInstance
  let T : HilbertTriple (HsZero d s E) (Lp ℝ 2 (volume.restrict E)) :=
    energyTriple hd s hs0 hs1 E hE
  let A : MeasurableEnergyForm T :=
    kernelEnergyForm hd hs0 hs1 E hE hbE hK hlambda hLambda
  have hzeroRegional : u =ᵐ[volume.restrict (I ×ˢ (N \ (Ω ∩ N)))] 0 := by
    have hsets : N \ (Ω ∩ N) = N \ Ω := by
      ext x
      simp only [Set.mem_sdiff, Set.mem_inter_iff]
      tauto
    rw [hsets]
    exact hzero
  have hregional := publicWeak_localZero_regionalData hd hs0 a b K
    (Ω ∩ N) N u f hu hN hzeroRegional
  have hum : AEStronglyMeasurable u (volume.restrict (I ×ˢ univ)) :=
    hu.2.2.2.1
  have htail : (∫⁻ t in I, weightedTailNorm s (fun x => u (t, x))) < ∞ :=
    hu.2.2.2.2.2.2.2.2.1
  obtain ⟨W, hW⟩ := publicWeak_ballCutoff_zeroEnergyPath_exactRadius
    hd hs0 hs1 a b K Ω x₀ R hR hΩ.measurableSet u f hu hzero
  obtain ⟨_, _, G, hG⟩ := ballCutoff_nearSource_of_exactRegional hd hs0 hs1 (a := a) (b := b)
    x₀ hR E hEset u hum hregional.1 hregional.2.1 K hK hlambda hLambda
  obtain ⟨_, _, hfar⟩ := ballCutoff_farSource_exactRadius hd s hs0 E hEset x₀ R hR
    inter_subset_right
  obtain ⟨k, hk, hkrep, hkpair, _⟩ := hfar I u K Lambda hK.1
    (hlambda.le.trans hLambda)
    (fun t x y hxy => (hK.2.2 t x y hxy).2) hum htail
  have hsections := localZero_regionalEnergy_tail_ae s I N N N Ω
    hN hN (Subset.rfl : N ⊆ N) inter_subset_right u hum
    hregional.1 hregional.2.1 htail hzero
  have hformComm :
      ∀ᵐ t ∂volume.restrict I, ∀ v : HsZero d s E,
        Integrable
          (energyIntegrand K t
            (fun x => ballCutoff x₀ R hR x * u (t, x)) (energyTestRep v)) volume ∧
        Integrable
          (energyIntegrand K t (fun x => u (t, x))
            (fun x => ballCutoff x₀ R hR x * energyTestRep v x)) volume ∧
        energyForm K t (fun x => ballCutoff x₀ R hR x * u (t, x))
            (energyTestRep v) -
          energyForm K t (fun x => u (t, x))
            (fun x => ballCutoff x₀ R hR x * energyTestRep v x) =
          (G : ℝ → HsZero d s E →L[ℝ] ℝ) t v + T.pivot (k t) v := by
    filter_upwards [hW, hG, hkpair, hsections] with t hWt hGt hkt hst
    intro v
    have hcomm := ballCutoff_energy_commutator_exactRadius hd hs0 hs1 hK
      hlambda hLambda t x₀ R hR E hEset inter_subset_right
      (fun x => u (t, x)) hst.1 hst.2.1 hst.2.2 v
    have hnearAt := hGt.1 v
    have hfarPair : T.pivot (k t) v =
        ∫ x in E, ballCutoff x₀ R hR x *
          (∫ y in Nᶜ, u (t, y) * (K t x y).toReal) * energyTestRep v x :=
      (hkt v).2
    have hsources := congrArg₂ (fun x y : ℝ => x + y)
      hnearAt.symm hfarPair.symm
    exact ⟨hcomm.1, hcomm.2.1, hcomm.2.2.2.trans hsources⟩
  refine ⟨W, G, k, hW, ?_, hk, hkrep, hkpair, hformComm, ?_⟩
  · filter_upwards [hG] with t ht
    exact ht.1
  intro ζ hζ hζc hζI v
  have hpivot :
      (fun t => T.pivot
        (T.inclusion ((W : ℝ → HsZero d s E) t)) v) =ᵐ[volume.restrict I]
        (fun t => ∫ x in E,
          (ballCutoff x₀ R hR x * u (t, x)) * energyTestRep v x) := by
    filter_upwards [hW] with t ht
    have hrep :
        (HsZero.toL2Domain s E ((W : ℝ → HsZero d s E) t) : Space d → ℝ)
          =ᵐ[volume.restrict E]
            (fun x => ballCutoff x₀ R hR x * u (t, x)) :=
      (LpToLpRestrictCLM_coeFn ℝ E
        (Hs.toL2 s ((W : ℝ → HsZero d s E) t : Hs d s))).trans
          (ae_restrict_of_ae ht)
    exact (domainL2_energyTest_pairing hEset
      (HsZero.toL2Domain s E ((W : ℝ → HsZero d s E) t)) _ hrep v).2
  have hphysical :
      (fun t => energyForm K t (fun x => u (t, x))
        (fun x => ballCutoff x₀ R hR x * energyTestRep v x)) =ᵐ[
          volume.restrict I]
        (fun t => A.formOperator t ((W : ℝ → HsZero d s E) t) v -
          (G : ℝ → HsZero d s E →L[ℝ] ℝ) t v - T.pivot (k t) v) := by
    filter_upwards [hformComm, hW] with t ht hWt
    have hcanonical : A.formOperator t
        ((W : ℝ → HsZero d s E) t) v =
        energyForm K t (fun x => ballCutoff x₀ R hR x * u (t, x))
          (energyTestRep v) :=
      (kernelEnergyForm_apply hd hs0 hs1 E hE hbE hK hlambda hLambda
        t ((W : ℝ → HsZero d s E) t) v).trans
        (energyForm_congr_ae K t hWt (energyTestRep_spec hEset v).1.symm)
    have hcomm' := (congrArg (fun z : ℝ => z -
      energyForm K t (fun x => u (t, x))
        (fun x => ballCutoff x₀ R hR x * energyTestRep v x)) hcanonical).trans
          (ht v).2.2
    exact localized_tensor_commutator_algebra _ _ _ _ hcomm' 
  have hraw := publicWeak_ballCutoff_tensor_identity hu hEset hED
    hd hs0 hs1 x₀ hR v ζ hζ hζc hζI
  have hpivotInt :
      (∫ t in I, deriv ζ t *
        T.pivot (T.inclusion ((W : ℝ → HsZero d s E) t)) v) =
      ∫ t in I, deriv ζ t * ∫ x in E,
        (ballCutoff x₀ R hR x * u (t, x)) * energyTestRep v x := by
    apply integral_congr_ae
    filter_upwards [hpivot] with t ht
    exact congrArg (fun r : ℝ => deriv ζ t * r) ht
  have hi := localized_tensor_integrable_terms T A I W G k hk ζ hζ hζc v
  apply localized_tensor_integral_algebra (volume.restrict I) ζ
    (fun t => energyForm K t (fun x => u (t, x))
      (fun x => ballCutoff x₀ R hR x * energyTestRep v x))
    (fun t => A.formOperator t ((W : ℝ → HsZero d s E) t) v)
    (fun t => (G : ℝ → HsZero d s E →L[ℝ] ℝ) t v)
    (fun t => T.pivot (k t) v) _ _ hi.1 hi.2.1 hi.2.2 hphysical
  rw [hpivotInt]
  exact hraw

end MathLeanDirichletHeatKernelBounds.Internal.Variational

end
