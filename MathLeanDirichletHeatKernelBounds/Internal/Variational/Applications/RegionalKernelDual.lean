/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.BallCutoffRegionalNearSource
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.EnergyForm
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications.RegionalTailSourceL2
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.PublicRegionalData
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Hilbert.Triple

import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.RegionalEnergyTimeFunctional
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.Representatives
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.BallCutoffRegionalCommutator

/-! Actual localized kernel duals from original regional data. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set
open MathLeanDirichletHeatKernelBounds.Internal

open scoped ENNReal InnerProductSpace

/-- The cutoff product `ξu` gives an energy-dual representative in `L²_t(V*)` on any measurable
inner domain. -/
theorem ballCutoff_cutEnergy_dual_of_exactRegional
    {d : ℕ} (hd : 0 < d) {s lambda Lambda : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1)
    {a b : ℝ} (x₀ : Space d) {R : ℝ} (hR : 0 < R)
    (E : Set (Space d)) (hE : MeasurableSet E)
    (u : SpaceTime d → ℝ)
    (hu : AEStronglyMeasurable u (volume.restrict (Ioo a b ×ˢ univ)))
    (hL2 : MemLp u 2
      (volume.restrict (Ioo a b ×ˢ Metric.ball x₀ R)))
    (hEreg : (∫⁻ t in Ioo a b,
      fractionalEnergy s (Metric.ball x₀ R) (Metric.ball x₀ R)
        (fun x => u (t, x))) < ∞)
    (K : Kernel d) (hK : IsEllipticKernel s lambda Lambda K)
    (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda) :
    ∃ F : Lp (HsZero d s E →L[ℝ] ℝ) 2
        (volume.restrict (Ioo a b)),
      ∀ᵐ t ∂(volume.restrict (Ioo a b)),
        ∀ v : HsZero d s E,
          Integrable (energyIntegrand K t
            (fun x => ballCutoff x₀ R hR x * u (t, x))
            (energyTestRep v)) volume ∧
          F t v = energyForm K t
            (fun x => ballCutoff x₀ R hR x * u (t, x))
            (energyTestRep v) := by
  let I : Set ℝ := Ioo a b
  let V := HsZero d s E
  let η : Space d → ℝ := ballCutoff x₀ R hR
  let : NormedAddCommGroup V := inferInstance
  let : InnerProductSpace ℝ V := inferInstance
  have hnear := ballCutoff_nearSource_of_exactRegional hd hs0 hs1
    (a := a) (b := b) x₀ hR E hE u hu hL2 hEreg K hK hlambda hLambda
  let W : Lp (Hs d s) 2 (volume.restrict I) := Classical.choose hnear
  have hnearSpec := Classical.choose_spec hnear
  have hW : ∀ᵐ t ∂(volume.restrict I),
      (Hs.toL2 s (W t) : Space d → ℝ) =ᵐ[volume]
        (fun x => η x * u (t, x)) := by
    filter_upwards [hnearSpec.1] with t ht
    simpa only [η] using ht
  let q : SpaceTime d → ℝ := fun z => η z.2 * u z
  have hηm : Measurable (fun z : SpaceTime d => η z.2) :=
    (ballCutoff_contDiff x₀ R hR).continuous.measurable.comp measurable_snd
  have hqm : AEStronglyMeasurable q (volume.restrict (I ×ˢ univ)) :=
    hηm.aestronglyMeasurable.mul hu
  let w : ℝ → Hs d s := fun t => (W t : Hs d s)
  have hw : MemLp w 2 (volume.restrict I) := Lp.memLp W
  have hqrep : ∀ᵐ t ∂(volume.restrict I),
      (fun x => q (t, x)) =ᵐ[volume]
        (Hs.toL2 s (w t) : Space d → ℝ) := by
    filter_upwards [hW] with t ht
    simpa only [q, η, w] using ht.symm
  have hqGlobal := energyRepresentative_integratedEnergy w hw q hqm hqrep
  have hqL2 : MemLp q 2 (volume.restrict (I ×ˢ univ)) :=
    (memLp_iff_eLpNorm_of_ne_zero (p := 2) (by norm_num)).2 hqGlobal.1
  have hfullData := localInteractionTimeFunctional
    hd hK hlambda hLambda I univ univ q hqm hqL2 hqGlobal.2
  let Ffull : Lp (Hs d s →L[ℝ] ℝ) 2 (volume.restrict I) :=
    Classical.choose hfullData
  have hfullSpec := Classical.choose_spec hfullData
  have hFfull := (Classical.choose_spec hfullSpec).2.2
  let j : V →L[ℝ] Hs d s := (HsZero d s E).subtypeL
  let P : (Hs d s →L[ℝ] ℝ) →L[ℝ] (V →L[ℝ] ℝ) :=
    (ContinuousLinearMap.compL ℝ V (Hs d s) ℝ).flip j
  let F : Lp (V →L[ℝ] ℝ) 2 (volume.restrict I) := P.compLp Ffull
  have hFpoint : ∀ᵐ t ∂(volume.restrict I),
      F t = P (Ffull t) := by
    filter_upwards [P.coeFn_compLp Ffull] with t ht
    simpa only [F] using ht
  refine ⟨F, ?_⟩
  filter_upwards [hW, hFfull, hFpoint] with t htW htF htFp
  intro v
  let jv : Hs d s := j v
  have hqsec : (fun x => q (t, x)) =ᵐ[volume]
      (Hs.toL2 s (w t) : Space d → ℝ) := by
    simpa only [q, η, w] using htW.symm
  have hvRep : (Hs.toL2 s jv : Space d → ℝ) =ᵐ[volume]
      energyTestRep v := by
    change (Hs.toL2 s (j v) : Space d → ℝ) =ᵐ[volume]
      energyTestRep v
    exact (energyTestRep_spec hE v).1.symm
  have hpairRep : energyIntegrand K t
      (fun x => q (t, x)) (energyTestRep v) =ᵐ[volume]
      energyIntegrand K t (Hs.toL2 s (w t)) (Hs.toL2 s jv) := by
    filter_upwards [ae_pair_difference_product hqsec hvRep.symm] with z hz
    exact congrArg (fun r : ℝ => r * (K t z.1 z.2).toReal) hz
  have hrepIntegrable := energyIntegrand_integrable hd hK hlambda hLambda t
    (Hs.toL2 s (w t)) (Hs.toL2 s jv)
    (Hs.memHs_rep s (w t)) (Hs.memHs_rep s jv)
  have hactualIntegrable : Integrable
      (energyIntegrand K t (fun x => ballCutoff x₀ R hR x * u (t, x))
        (energyTestRep v)) volume := by
    simpa only [q, η] using hrepIntegrable.congr hpairRep.symm
  have hlocalRep : localInteractionPair K t univ univ
      (fun x => q (t, x)) (Hs.toL2 s jv) =
        localInteractionPair K t univ univ
          (Hs.toL2 s (w t)) (Hs.toL2 s jv) :=
    localInteractionPair_congr_left_ae K t univ univ hqsec
  have htestRep : localInteractionPair K t univ univ
      (Hs.toL2 s (w t)) (Hs.toL2 s jv) =
        localInteractionPair K t univ univ
          (Hs.toL2 s (w t)) (energyTestRep v) :=
    localInteractionPair_congr_right_ae K t univ univ hvRep
  have hpairForm : localInteractionPair K t univ univ
      (Hs.toL2 s (w t)) (energyTestRep v) =
        energyForm K t (Hs.toL2 s (w t)) (Hs.toL2 s jv) := by
    calc
      _ = (1 / 2 : ℝ) * ∫ z in (univ : Set (Space d)) ×ˢ univ,
          energyIntegrand K t (Hs.toL2 s (w t)) (energyTestRep v) z :=
        localInteractionPair_regional K t univ _ _
      _ = (1 / 2 : ℝ) * ∫ z,
          energyIntegrand K t (Hs.toL2 s (w t)) (Hs.toL2 s jv) z := by
        simp only [Set.univ_prod_univ, Measure.restrict_univ]
        congr 1
        apply integral_congr_ae
        filter_upwards [ae_pair_difference_product
          (Filter.EventuallyEq.rfl :
            (Hs.toL2 s (w t) : Space d → ℝ) =ᵐ[volume] Hs.toL2 s (w t))
          hvRep.symm] with z hz
        exact congrArg (fun r : ℝ => r * (K t z.1 z.2).toReal) hz
      _ = energyForm K t (Hs.toL2 s (w t)) (Hs.toL2 s jv) :=
        (energyForm_eq_productIntegral hd hK hlambda hLambda t
          (Hs.toL2 s (w t)) (Hs.toL2 s jv)
          (Hs.memHs_rep s (w t)) (Hs.memHs_rep s jv)).symm
  have hform : energyForm K t (fun x => q (t, x)) (energyTestRep v) =
      energyForm K t (Hs.toL2 s (w t)) (Hs.toL2 s jv) :=
    energyForm_congr_ae K t hqsec hvRep.symm
  have hrepresentation : F t v =
      energyForm K t (fun x => q (t, x)) (energyTestRep v) := by
    calc
      F t v = P (Ffull t) v := congrArg (fun L : V →L[ℝ] ℝ => L v) htFp
      _ = Ffull t (j v) := rfl
      _ = localInteractionPair K t univ univ
          (fun x => q (t, x)) (Hs.toL2 s jv) := htF.1 (j v)
      _ = localInteractionPair K t univ univ
          (Hs.toL2 s (w t)) (energyTestRep v) := hlocalRep.trans htestRep
      _ = energyForm K t (fun x => q (t, x)) (energyTestRep v) :=
        hpairForm.trans hform.symm
  exact ⟨hactualIntegrable, by simpa only [q, η] using hrepresentation⟩

namespace Applications

private theorem rawDual_scalar {p n k c r : ℝ}
    (hp : p = c) (hcomm : c - r = n + k) :
    p - n - k = r := by
  rw [hp]
  linarith only [hcomm]

/-- The raw form on an inner domain has a genuine square-integrable dual
representative. Only regional mass/energy and the original ordinary half-radius
tail are needed; the kernel need not be the kernel of any equation for `u`. -/
theorem ballCutoff_rawEnergy_dual_of_exactRegional
    {d : ℕ} (hd : 0 < d) {s lambda Lambda : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1)
    {a b : ℝ} (x₀ : Space d) {R : ℝ} (hR : 0 < R)
    (E : Set (Space d)) (hE : IsOpen E)
    (hER : E ⊆ Metric.ball x₀ (R / 4))
    (u : SpaceTime d → ℝ)
    (hum : AEStronglyMeasurable u (volume.restrict (Ioo a b ×ˢ univ)))
    (hL2 : MemLp u 2
      (volume.restrict (Ioo a b ×ˢ Metric.ball x₀ R)))
    (hEreg : (∫⁻ t in Ioo a b,
      fractionalEnergy s (Metric.ball x₀ R) (Metric.ball x₀ R)
        (fun x => u (t, x))) < ∞)
    (hTail : (∫⁻ t in Ioo a b,
      weightedTailNorm s (fun x => u (t, x))) < ∞)
    (hTail2 : MemLp (fun t => (tail s (R / 2) x₀ u t).toReal) 2
      (volume.restrict (Ioo a b)))
    (K : Kernel d) (hK : IsEllipticKernel s lambda Lambda K)
    (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda) :
    ∃ G : Lp (HsZero d s E →L[ℝ] ℝ) 2
        (volume.restrict (Ioo a b)),
      ∀ᵐ t ∂volume.restrict (Ioo a b), ∀ v : HsZero d s E,
        Integrable (energyIntegrand K t (fun x => u (t, x))
          (energyTestRep v)) volume ∧
        G t v = energyForm K t (fun x => u (t, x)) (energyTestRep v) := by
  let I : Set ℝ := Ioo a b
  let N : Set (Space d) := Metric.ball x₀ R
  let V := HsZero d s E
  let η : Space d → ℝ := ballCutoff x₀ R hR
  let T : HilbertTriple V (Lp ℝ 2 (volume.restrict E)) :=
    energyTriple hd s hs0 hs1 E hE
  have hEmeas : MeasurableSet E := hE.measurableSet
  have hER' : E ⊆ Metric.ball x₀ (7 * R / 8) := by
    intro x hx
    have hx' : dist x x₀ < R / 4 := hER hx
    change dist x x₀ < 7 * R / 8
    linarith only [hx', hR]
  have hcut := ballCutoff_cutEnergy_dual_of_exactRegional hd hs0 hs1
    (a := a) (b := b) x₀ hR E hEmeas u hum hL2 hEreg K hK hlambda hLambda
  let P : Lp (V →L[ℝ] ℝ) 2 (volume.restrict I) := Classical.choose hcut
  have hP := Classical.choose_spec hcut
  have hnear := ballCutoff_nearSource_of_exactRegional hd hs0 hs1
    (a := a) (b := b) x₀ hR E hEmeas u hum hL2 hEreg K hK hlambda hLambda
  have hnearSpec := Classical.choose_spec hnear
  let Gn : Lp (V →L[ℝ] ℝ) 2 (volume.restrict I) :=
    Classical.choose hnearSpec.2
  have hGn := Classical.choose_spec hnearSpec.2
  -- This producer uses the original R/2 tail, without a PDE for K.
  have hfar : ∃ k : Lp (Lp ℝ 2 (volume.restrict E)) 2 (volume.restrict I),
      (∀ᵐ t ∂volume.restrict I,
        (k t : Space d → ℝ) =ᵐ[volume.restrict E]
          (fun x => separatedTailSource K N η u t x)) ∧
      (∀ᵐ t ∂volume.restrict I, ∀ v : V,
        IntegrableOn
          (fun x => separatedTailSource K N η u t x * energyTestRep v x)
          E volume ∧
        ⟪k t, HsZero.toL2Domain s E v⟫_ℝ =
          ∫ x in E, separatedTailSource K N η u t x * energyTestRep v x) :=
    ballCutoff_farSource_L2_exactRadius hd s hs0 x₀ R hR E hEmeas hER
      I u hum K hK hlambda hLambda hTail hTail2
  let k : Lp (Lp ℝ 2 (volume.restrict E)) 2 (volume.restrict I) :=
    Classical.choose hfar
  have hk := Classical.choose_spec hfar
  let Pf : Lp (V →L[ℝ] ℝ) 2 (volume.restrict I) := T.pivotCLM.compLp k
  let G : Lp (V →L[ℝ] ℝ) 2 (volume.restrict I) := P - Gn - Pf
  have hGpoint : ∀ᵐ t ∂volume.restrict I,
      G t = P t - Gn t - T.pivot (k t) := by
    filter_upwards [Lp.coeFn_sub (P - Gn) Pf, Lp.coeFn_sub P Gn,
      T.pivotCLM.coeFn_compLp k] with t ht ht' ht''
    exact ht.trans (congrArg₂ (fun f g => f - g) ht' ht'')
  have hsections := localEnergy_tail_ae s I N N u hum hL2 hEreg hTail
  refine ⟨G, ?_⟩
  -- Intersect time events before introducing an arbitrary energy test.
  filter_upwards [hP, hGn, hk.2, hGpoint, hsections]
    with t hPt hGnt hkt hGt hst
  intro v
  have hvzero := (energyTestRep_spec hEmeas v).2.2
  have htest : (fun x => η x * energyTestRep v x) = energyTestRep v := by
    funext x
    by_cases hx : x ∈ E
    · have hx' : dist x x₀ < R / 4 := hER hx
      have hhalf : x ∈ Metric.closedBall x₀ (R / 2) := by
        change dist x x₀ ≤ R / 2
        linarith only [hx', hR]
      rw [show η x = 1 from ballCutoff_one x₀ R hR hhalf, one_mul]
    · rw [hvzero x hx, mul_zero]
  have hlocal : MemLocalEnergy s N N (fun x => u (t, x)) :=
    ⟨hst.1.aemeasurable.restrict, hst.2.1, hst.2.2.1⟩
  have hcomm := ballCutoff_energy_commutator_exactRadius hd hs0 hs1 hK
    hlambda hLambda t x₀ R hR E hEmeas hER'
    (fun x => u (t, x)) hlocal hst.1.aemeasurable.restrict hst.2.2.2 v
  have hfarPair : T.pivot (k t) v =
      ∫ x in E, η x * (∫ y in Nᶜ, u (t, y) * (K t x y).toReal) *
        energyTestRep v x := by
    exact (pivot_apply hd s hs0 hs1 E hE (k t) v).trans (hkt v).2
  have hcomm' :
      energyForm K t (fun x => η x * u (t, x)) (energyTestRep v) -
        energyForm K t (fun x => u (t, x)) (fun x => η x * energyTestRep v x) =
      Gn t v + T.pivot (k t) v :=
    hcomm.2.2.2.trans
      (congrArg₂ (fun r q : ℝ => r + q) (hGnt.1 v).symm hfarPair.symm)
  have hrawInt : Integrable
      (energyIntegrand K t (fun x => u (t, x)) (energyTestRep v)) volume := by
    have hi := hcomm.2.1
    change Integrable
      (energyIntegrand K t (fun x => u (t, x))
        (fun x => η x * energyTestRep v x)) volume at hi
    rw [htest] at hi
    exact hi
  refine ⟨hrawInt, ?_⟩
  have hGv : G t v = P t v - Gn t v - T.pivot (k t) v :=
    congrArg (fun L : V →L[ℝ] ℝ => L v) hGt
  have hscalar := rawDual_scalar (hPt v).2 hcomm'
  have htestForm := congrArg
    (fun φ : Space d → ℝ => energyForm K t (fun x => u (t, x)) φ) htest
  exact hGv.trans (hscalar.trans htestForm)

/-- Original public weak/local-zero data produces a dual for *any* elliptic
kernel on the quarter-radius comparison domain. The equation is assumed only
for the original `K`, and there is no dimension/Sobolev gap restriction. -/
theorem publicWeak_ballCutoff_rawEnergy_dual
    {d : ℕ} (hd : 0 < d) {s lambda Lambda lambda' Lambda' : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1)
    (a b : ℝ) (_hab : a < b) (Ω : Set (Space d)) (hΩ : IsOpen Ω)
    (x₀ : Space d) (R : ℝ) (hR : 0 < R)
    (K : Kernel d) (_hK : IsEllipticKernel s lambda Lambda K)
    (_hlambda : 0 < lambda) (_hLambda : lambda ≤ Lambda)
    (u f : SpaceTime d → ℝ)
    (hu : IsWeakSolution s K (Ioo a b) (Ω ∩ Metric.ball x₀ R) u f)
    (hzero : u =ᵐ[volume.restrict
      (Ioo a b ×ˢ (Metric.ball x₀ R \ Ω))] 0)
    (hTail2 : MemLp (fun t => (tail s (R / 2) x₀ u t).toReal) 2
      (volume.restrict (Ioo a b)))
    (K' : Kernel d) (hK' : IsEllipticKernel s lambda' Lambda' K')
    (hlambda' : 0 < lambda') (hLambda' : lambda' ≤ Lambda') :
    ∃ G : Lp (HsZero d s (Ω ∩ Metric.ball x₀ (R / 4)) →L[ℝ] ℝ) 2
        (volume.restrict (Ioo a b)),
      ∀ᵐ t ∂volume.restrict (Ioo a b),
        ∀ v : HsZero d s (Ω ∩ Metric.ball x₀ (R / 4)),
          Integrable (energyIntegrand K' t (fun x => u (t, x))
            (energyTestRep v)) volume ∧
          G t v = energyForm K' t (fun x => u (t, x)) (energyTestRep v) := by
  let N : Set (Space d) := Metric.ball x₀ R
  have hsets : N \ (Ω ∩ N) = N \ Ω := by
    ext x
    simp only [Set.mem_sdiff, Set.mem_inter_iff]
    tauto
  have hzeroD : u =ᵐ[volume.restrict (Ioo a b ×ˢ (N \ (Ω ∩ N)))] 0 := by
    rw [hsets]
    exact hzero
  have hregional := publicWeak_localZero_regionalData hd hs0 a b K
    (Ω ∩ N) N u f hu Metric.isOpen_ball.measurableSet hzeroD
  have hum : AEStronglyMeasurable u
      (volume.restrict (Ioo a b ×ˢ univ)) := hu.2.2.2.1
  have hTail : (∫⁻ t in Ioo a b,
      weightedTailNorm s (fun x => u (t, x))) < ∞ :=
    hu.2.2.2.2.2.2.2.2.1
  exact ballCutoff_rawEnergy_dual_of_exactRegional hd hs0 hs1 x₀ hR
    (Ω ∩ Metric.ball x₀ (R / 4)) (hΩ.inter Metric.isOpen_ball)
    inter_subset_right u hum hregional.1 hregional.2.1 hTail hTail2
    K' hK' hlambda' hLambda'

/-- Both raw kernels and their actual difference are represented by L²-time
energy duals. Witnesses are chosen inside this existence proof; no source-facing
choice definition, supplied dual, or form-integrability premise is used. -/
theorem publicWeak_ballCutoff_rawEnergy_difference_dual
    {d : ℕ} (hd : 0 < d) {s lambda Lambda lambda₀ Lambda₀ : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1)
    (a b : ℝ) (hab : a < b) (Ω : Set (Space d)) (hΩ : IsOpen Ω)
    (x₀ : Space d) (R : ℝ) (hR : 0 < R)
    (K : Kernel d) (hK : IsEllipticKernel s lambda Lambda K)
    (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda)
    (u f : SpaceTime d → ℝ)
    (hu : IsWeakSolution s K (Ioo a b) (Ω ∩ Metric.ball x₀ R) u f)
    (hzero : u =ᵐ[volume.restrict
      (Ioo a b ×ˢ (Metric.ball x₀ R \ Ω))] 0)
    (hTail2 : MemLp (fun t => (tail s (R / 2) x₀ u t).toReal) 2
      (volume.restrict (Ioo a b)))
    (K₀ : Kernel d) (hK₀ : IsEllipticKernel s lambda₀ Lambda₀ K₀)
    (hlambda₀ : 0 < lambda₀) (hLambda₀ : lambda₀ ≤ Lambda₀) :
    ∃ GK G₀ Gdiff :
        Lp (HsZero d s (Ω ∩ Metric.ball x₀ (R / 4)) →L[ℝ] ℝ) 2
          (volume.restrict (Ioo a b)),
      Gdiff = G₀ - GK ∧
      ∀ᵐ t ∂volume.restrict (Ioo a b),
        ∀ v : HsZero d s (Ω ∩ Metric.ball x₀ (R / 4)),
          Integrable (energyIntegrand K t (fun x => u (t, x))
            (energyTestRep v)) volume ∧
          Integrable (energyIntegrand K₀ t (fun x => u (t, x))
            (energyTestRep v)) volume ∧
          GK t v = energyForm K t (fun x => u (t, x)) (energyTestRep v) ∧
          G₀ t v = energyForm K₀ t (fun x => u (t, x)) (energyTestRep v) ∧
          Gdiff t v =
            energyForm K₀ t (fun x => u (t, x)) (energyTestRep v) -
              energyForm K t (fun x => u (t, x)) (energyTestRep v) := by
  let E := Ω ∩ Metric.ball x₀ (R / 4)
  let V := HsZero d s E
  let μ := volume.restrict (Ioo a b)
  have hdataK := publicWeak_ballCutoff_rawEnergy_dual hd hs0 hs1
    a b hab Ω hΩ x₀ R hR K hK hlambda hLambda u f hu hzero hTail2
    K hK hlambda hLambda
  let GK : Lp (V →L[ℝ] ℝ) 2 μ := Classical.choose hdataK
  have hGK := Classical.choose_spec hdataK
  have hdata₀ := publicWeak_ballCutoff_rawEnergy_dual hd hs0 hs1
    a b hab Ω hΩ x₀ R hR K hK hlambda hLambda u f hu hzero hTail2
    K₀ hK₀ hlambda₀ hLambda₀
  let G₀ : Lp (V →L[ℝ] ℝ) 2 μ := Classical.choose hdata₀
  have hG₀ := Classical.choose_spec hdata₀
  refine ⟨GK, G₀, G₀ - GK, rfl, ?_⟩
  filter_upwards [hGK, hG₀, Lp.coeFn_sub G₀ GK] with t htK ht₀ htDiff
  intro v
  have hDiff : (G₀ - GK) t v = G₀ t v - GK t v :=
    congrArg (fun L : V →L[ℝ] ℝ => L v) htDiff
  exact ⟨(htK v).1, (ht₀ v).1, (htK v).2, (ht₀ v).2,
    hDiff.trans (congrArg₂ (fun r q : ℝ => r - q) (ht₀ v).2 (htK v).2)⟩

end Applications

end MathLeanDirichletHeatKernelBounds.Internal.Variational
