/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.NestedBallCutoffTestingPath
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.NestedBallCutoffFarSource
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Hilbert.Triple

import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.RegionalCutoffCommutator
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.RegionalEnergyTimeFunctional
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.LocalEnergyTailSections

/-! Actual raw kernel duals on arbitrary separated inner domains. The equation
is used only for the original kernel. Regional data, the cutoff energy path,
and the far source are all constructed from the original public solution. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications

open MeasureTheory Set
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ENNReal InnerProductSpace

private instance nestedDual_normedHs (d : ℕ) (s : ℝ) :
    NormedAddCommGroup (Hs d s) := inferInstance

private instance nestedDual_innerHs (d : ℕ) (s : ℝ) :
    InnerProductSpace ℝ (Hs d s) := inferInstance

private instance nestedDual_normedHsZero (d : ℕ) (s : ℝ) (E : Set (Space d)) :
    NormedAddCommGroup (HsZero d s E) := inferInstance

private instance nestedDual_innerHsZero (d : ℕ) (s : ℝ) (E : Set (Space d)) :
    InnerProductSpace ℝ (HsZero d s E) := inferInstance

private theorem nestedDual_memHs_of_ae {d : ℕ} {s : ℝ}
    {g h : Space d → ℝ} (hg : MemHs s g) (heq : g =ᵐ[volume] h) :
    MemHs s h := by
  refine ⟨hg.1.ae_eq heq, ?_⟩
  rw [← fractionalEnergy_congr_ae s univ univ heq]
  exact hg.2

/-- Restrict an actual regional time functional to zero-exterior tests, with
one common time event for every test and its literal representative. -/
private theorem nestedDual_regionalPath
    {d : ℕ} (hd : 0 < d) {s lambda Lambda : ℝ} {K : Kernel d}
    (hK : IsEllipticKernel s lambda Lambda K)
    (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda)
    (I : Set ℝ) (D U E : Set (Space d)) (hE : MeasurableSet E)
    (q : SpaceTime d → ℝ)
    (hqm : AEStronglyMeasurable q (volume.restrict (I ×ˢ univ)))
    (hqL2 : MemLp q 2 (volume.restrict (I ×ˢ D)))
    (hqEnergy : (∫⁻ t in I,
      fractionalEnergy s D U (fun x => q (t, x))) < ∞) :
    ∃ F : Lp (HsZero d s E →L[ℝ] ℝ) 2 (volume.restrict I),
      ∀ᵐ t ∂volume.restrict I, ∀ v : HsZero d s E,
        F t v = localInteractionPair K t D U
          (fun x => q (t, x)) (energyTestRep v) := by
  let V : Type := HsZero d s E
  let j : V →L[ℝ] Hs d s := (HsZero d s E).subtypeL
  let P : (Hs d s →L[ℝ] ℝ) →L[ℝ] (V →L[ℝ] ℝ) :=
    ContinuousLinearMap.precomp ℝ j
  have hex := localInteractionTimeFunctional hd hK hlambda hLambda
    I D U q hqm hqL2 hqEnergy
  let F₀ : Lp (Hs d s →L[ℝ] ℝ) 2 (volume.restrict I) :=
    Classical.choose hex
  have hspec := Classical.choose_spec hex
  have hF₀ := (Classical.choose_spec hspec).2.2
  let F : Lp (V →L[ℝ] ℝ) 2 (volume.restrict I) :=
    ContinuousLinearMap.compLp (𝕜 := ℝ) (𝕜' := ℝ)
      (E := Hs d s →L[ℝ] ℝ) (F := V →L[ℝ] ℝ) P F₀
  refine ⟨F, ?_⟩
  filter_upwards [ContinuousLinearMap.coeFn_compLp (𝕜 := ℝ) (𝕜' := ℝ)
    (E := Hs d s →L[ℝ] ℝ) (F := V →L[ℝ] ℝ) P F₀, hF₀] with t ht ht₀
  intro v
  have hv : (Hs.toL2 s (j v) : Space d → ℝ) =ᵐ[volume]
      energyTestRep v := (energyTestRep_spec hE v).1.symm
  calc
    F t v = P (F₀ t) v := congrArg (fun L : V →L[ℝ] ℝ => L v) ht
    _ = F₀ t (j v) := rfl
    _ = localInteractionPair K t D U
        (fun x => q (t, x)) (Hs.toL2 s (j v)) := ht₀.1 (j v)
    _ = localInteractionPair K t D U
        (fun x => q (t, x)) (energyTestRep v) :=
      localInteractionPair_congr_right_ae K t D U hv

private theorem nestedDual_scalar {p c n m k r : ℝ}
    (hp : p = c) (hc : c - r = n - m + k) :
    p - n + m - k = r := by
  rw [hp]
  linarith only [hc]

/-- On every open domain separated inside the original cylinder, the raw
energy of the original public solution has an actual square-integrable dual
for any elliptic comparison kernel. Full pair integrability and representation
hold on one common a.e. time event for all energy tests. The only time tail
assumption is the original ordinary `R/2` tail in `L²`. -/
theorem publicWeak_nestedBall_rawEnergy_dual
    {d : ℕ} (hd : 0 < d) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (a b : ℝ) (hab : a < b) (Ω : Set (Space d)) (hΩ : IsOpen Ω)
    (x₀ : Space d) (R sigma theta : ℝ) (hR : 0 < R)
    (hhalf : R / 2 ≤ sigma) (htheta : 0 ≤ theta)
    (hts : theta < sigma) (hsigmaR : sigma ≤ R)
    (E : Set (Space d)) (hE : IsOpen E)
    (hEinner : E ⊆ Ω ∩ Metric.ball x₀ theta)
    (K : Kernel d) (u f : SpaceTime d → ℝ)
    (hu : IsWeakSolution s K (Ioo a b) (Ω ∩ Metric.ball x₀ R) u f)
    (hzero : u =ᵐ[volume.restrict
      (Ioo a b ×ˢ (Metric.ball x₀ R \ Ω))] 0)
    (hTail2 : MemLp (fun t => (tail s (R / 2) x₀ u t).toReal) 2
      (volume.restrict (Ioo a b)))
    {lambdaPrime LambdaPrime : ℝ}
    (Kprime : Kernel d)
    (hKprime : IsEllipticKernel s lambdaPrime LambdaPrime Kprime)
    (hlambdaPrime : 0 < lambdaPrime) (hLambdaPrime : lambdaPrime ≤ LambdaPrime) :
    ∃ G : Lp (HsZero d s E →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b)),
      ∀ᵐ t ∂volume.restrict (Ioo a b), ∀ v : HsZero d s E,
        Integrable (energyIntegrand Kprime t (fun x => u (t, x))
          (energyTestRep v)) volume ∧
        G t v = energyForm Kprime t (fun x => u (t, x)) (energyTestRep v) := by
  let I : Set ℝ := Ioo a b
  let N : Set (Space d) := Metric.ball x₀ sigma
  let D : Set (Space d) := Ω ∩ Metric.ball x₀ R
  let V : Type := HsZero d s E
  let T : HilbertTriple V (Lp ℝ 2 (volume.restrict E)) :=
    energyTriple hd s hs0 hs1 E hE
  have hN : MeasurableSet N := Metric.isOpen_ball.measurableSet
  have hEmeas : MeasurableSet E := hE.measurableSet
  have hEtheta : E ⊆ Metric.ball x₀ theta :=
    hEinner.trans inter_subset_right
  have hEN : E ⊆ N := by
    intro x hx
    exact lt_trans (hEtheta hx) hts
  have hNsubR : N ⊆ Metric.ball x₀ R := by
    intro x hx
    exact lt_of_lt_of_le hx hsigmaR
  have hzeroN : u =ᵐ[volume.restrict (I ×ˢ (N \ D))] 0 := by
    apply ae_restrict_of_ae_restrict_of_subset (prod_mono_right ?_) hzero
    intro x hx
    refine ⟨hNsubR hx.1, ?_⟩
    intro hxΩ
    exact hx.2 ⟨hxΩ, hNsubR hx.1⟩
  have hdata := publicWeak_localZero_regionalData
    hd hs0 a b K D N u f hu hN hzeroN
  have hum : AEStronglyMeasurable u (volume.restrict (I ×ˢ univ)) :=
    hu.2.2.2.1
  have hTail : (∫⁻ t in I, weightedTailNorm s (fun x => u (t, x))) < ∞ :=
    hu.2.2.2.2.2.2.2.2.1
  -- Choose one cutoff and retain its actual produced energy path.
  obtain ⟨_, _, _, _, hgeometry⟩ := publicWeak_nestedBallCutoff_testingPath_exists hd hs0 hs1
  obtain ⟨eta, heta⟩ := hgeometry x₀ theta sigma R htheta hts hsigmaR hR
  have hetaSmooth : ContDiff ℝ (↑(⊤ : ℕ∞)) eta := heta.1
  have hetaRange : ∀ x, eta x ∈ Icc (0 : ℝ) 1 := heta.2.1
  have hetaOne : ∀ x ∈ Metric.closedBall x₀ theta, eta x = 1 := heta.2.2.1
  have hetaSupport : tsupport eta ⊆ Metric.ball x₀ ((theta + sigma) / 2) :=
    heta.2.2.2.2.1
  have hMExists := heta.2.2.2.2.2.2
  let M : Hs d s →L[ℝ] Hs d s := Classical.choose hMExists
  have hM := Classical.choose_spec hMExists
  have hMEExists := hM.2.2 a b hab Ω hΩ K u f hu hzero
  let M_E : HsZero d s (Ω ∩ N) →L[ℝ] HsZero d s (Ω ∩ N) :=
    Classical.choose hMEExists
  have hME := Classical.choose_spec hMEExists
  have hWExists := hME.2.2.2.2
  let W : Lp (HsZero d s (Ω ∩ N)) 2 (volume.restrict I) :=
    Classical.choose hWExists
  have hW := Classical.choose_spec hWExists
  let q : SpaceTime d → ℝ := fun z => eta z.2 * u z
  have hqm : AEStronglyMeasurable q (volume.restrict (I ×ˢ univ)) := hW.2.1
  have hqL2 : MemLp q 2 (volume.restrict (I ×ˢ univ)) := hW.2.2.1
  have hqEnergy : (∫⁻ t in I,
      fractionalEnergy s univ univ (fun x => q (t, x))) < ∞ := hW.2.2.2.1
  have hqHs : ∀ᵐ t ∂volume.restrict I, MemHs s (fun x => q (t, x)) := by
    filter_upwards [hW.1] with t ht
    exact nestedDual_memHs_of_ae
      (Hs.memHs_rep s ((W : ℝ → HsZero d s (Ω ∩ N)) t : Hs d s)) ht
  have hetaZero : ∀ x ∉ N, eta x = 0 := by
    intro x hx
    by_contra hη
    have hxmid := hetaSupport (subset_tsupport eta (Function.mem_support.mpr hη))
    apply hx
    change dist x x₀ < sigma
    have hxmid' : dist x x₀ < (theta + sigma) / 2 := hxmid
    linarith only [hxmid', hts]
  have htest (v : V) : (fun x => eta x * energyTestRep v x) = energyTestRep v := by
    funext x
    by_cases hx : x ∈ E
    · rw [hetaOne x (Metric.ball_subset_closedBall (hEtheta hx)), one_mul]
    · rw [(energyTestRep_spec hEmeas v).2.2 x hx, mul_zero]
  have hmul (v : V) : MemHs s (fun x => eta x * energyTestRep v x) := by
    rw [htest v]
    exact (energyTestRep_spec hEmeas v).2.1
  have hqNearL2 : MemLp q 2 (volume.restrict (I ×ˢ N)) :=
    hqL2.mono_measure (Measure.restrict_mono
      (prod_mono_right (subset_univ N)) le_rfl)
  have hqNearEnergy : (∫⁻ t in I,
      fractionalEnergy s N N (fun x => q (t, x))) < ∞ :=
    (lintegral_mono fun t => fractionalEnergy_mono s (fun x => q (t, x))
      (subset_univ N) (subset_univ N)).trans_lt hqEnergy
  obtain ⟨P, hP⟩ := nestedDual_regionalPath hd hKprime hlambdaPrime hLambdaPrime
    I univ univ E hEmeas q hqm hqL2 hqEnergy
  obtain ⟨Fc, hFc⟩ := nestedDual_regionalPath hd hKprime hlambdaPrime hLambdaPrime
    I N N E hEmeas q hqm hqNearL2 hqNearEnergy
  obtain ⟨Fu, hFu⟩ := nestedDual_regionalPath hd hKprime hlambdaPrime hLambdaPrime
    I N N E hEmeas u hum hdata.1 hdata.2.1
  have hetaBound : ∀ x ∈ E, ‖eta x‖ ≤ 1 := fun x _ => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hetaRange x).1]
    exact (hetaRange x).2
  obtain ⟨k, hk⟩ := nestedBallCutoff_farSource_L2 hd s hs0 x₀ hR hhalf htheta hts
    E hEmeas hEtheta eta hetaSmooth.continuous.measurable hetaBound I u hum
    lambdaPrime LambdaPrime Kprime hKprime hlambdaPrime hLambdaPrime hTail hTail2
  let Pf : Lp (V →L[ℝ] ℝ) 2 (volume.restrict I) :=
    ContinuousLinearMap.compLp (𝕜 := ℝ) (𝕜' := ℝ)
      (E := Lp ℝ 2 (volume.restrict E)) (F := V →L[ℝ] ℝ) T.pivotCLM k
  let G : Lp (V →L[ℝ] ℝ) 2 (volume.restrict I) := P - Fc + Fu - Pf
  have hGpoint : ∀ᵐ t ∂volume.restrict I,
      G t = P t - Fc t + Fu t - T.pivot (k t) := by
    filter_upwards [Lp.coeFn_sub (P - Fc + Fu) Pf,
      Lp.coeFn_add (P - Fc) Fu, Lp.coeFn_sub P Fc,
      ContinuousLinearMap.coeFn_compLp (𝕜 := ℝ) (𝕜' := ℝ)
        (E := Lp ℝ 2 (volume.restrict E)) (F := V →L[ℝ] ℝ) T.pivotCLM k] with t ht htadd htsub
          htpivot
    change G t = (P - Fc + Fu) t - Pf t at ht
    change (P - Fc + Fu) t = (P - Fc) t + Fu t at htadd
    change (P - Fc) t = P t - Fc t at htsub
    have htpivot' : Pf t = T.pivot (k t) :=
      htpivot.trans (T.pivotCLM_apply (k t))
    exact ht.trans (congrArg₂ (fun f g => f - g)
      (htadd.trans (congrArg (fun f => f + Fu t) htsub)) htpivot')
  have hsections := localEnergy_tail_ae s I N N u hum hdata.1 hdata.2.1 hTail
  have hclosure : closure E ⊆ N :=
    ((closure_mono hEtheta).trans Metric.closure_ball_subset_closedBall).trans
      (Metric.closedBall_subset_ball hts)
  have hsep : ∀ x ∈ E, ∀ y ∈ Nᶜ, sigma - theta ≤ ‖x - y‖ := by
    intro x hx y hy
    have hx' : dist x x₀ < theta := hEtheta hx
    have hy' : sigma ≤ dist y x₀ := le_of_not_gt hy
    have htri := dist_triangle y x x₀
    rw [dist_comm y x, dist_eq_norm x y] at htri
    linarith only [hx', hy', htri]
  refine ⟨G, ?_⟩
  -- All time events are intersected before an arbitrary test is introduced.
  filter_upwards [hP, hFc, hFu, hk, hGpoint, hsections, hqHs]
    with t hPt hFct hFut hkt hGt hst hqt
  intro v
  have hlocal : MemLocalEnergy s E N (fun x => u (t, x)) := by
    refine ⟨hst.1.aemeasurable.restrict,
      hst.2.1.mono_measure (Measure.restrict_mono hEN le_rfl), ?_⟩
    exact (fractionalEnergy_mono s (fun x => u (t, x)) hEN (Subset.refl N)).trans_lt
      hst.2.2.1
  have hcomm := regional_cutoff_energy_commutator_of_memHs hd hs0 hKprime
    hlambdaPrime hLambdaPrime t E N (Metric.isBounded_ball.subset hEtheta)
    hEmeas hN hclosure (sigma - theta) (sub_pos.mpr hts) hsep eta
    (fun x => u (t, x)) hlocal hst.1.aemeasurable.restrict hst.2.2.2
    hetaZero hqt hmul v
  have hPform : P t v = energyForm Kprime t (fun x => q (t, x))
      (energyTestRep v) := by
    calc
      P t v = localInteractionPair Kprime t univ univ
          (fun x => q (t, x)) (energyTestRep v) := hPt v
      _ = (1 / 2 : ℝ) * ∫ z,
          energyIntegrand Kprime t (fun x => q (t, x)) (energyTestRep v) z := by
        rw [localInteractionPair_regional]
        simp only [Set.univ_prod_univ, Measure.restrict_univ]
      _ = energyForm Kprime t (fun x => q (t, x)) (energyTestRep v) :=
        (energyForm_eq_productIntegral hd hKprime hlambdaPrime hLambdaPrime t
          (fun x => q (t, x)) (energyTestRep v) hqt
          (energyTestRep_spec hEmeas v).2.1).symm
  have hfarPair : T.pivot (k t) v =
      ∫ x in E, eta x * (∫ y in Nᶜ, u (t, y) * (Kprime t x y).toReal) *
        energyTestRep v x :=
    (pivot_apply hd s hs0 hs1 E hE (k t) v).trans (hkt.2.2 v).2
  have huNearPair : Fu t v = localInteractionPair Kprime t N N
      (fun x => u (t, x)) (fun x => eta x * energyTestRep v x) := by
    exact (hFut v).trans (congrArg
      (fun phi : Space d → ℝ =>
        localInteractionPair Kprime t N N (fun x => u (t, x)) phi)
      (htest v).symm)
  have hcomm' :
      energyForm Kprime t (fun x => q (t, x)) (energyTestRep v) -
        energyForm Kprime t (fun x => u (t, x))
          (fun x => eta x * energyTestRep v x) =
      Fc t v - Fu t v + T.pivot (k t) v :=
    hcomm.2.2.2.trans
      (congrArg₂ (fun r k : ℝ => r + k)
        (congrArg₂ (fun n m : ℝ => n - m) (hFct v).symm huNearPair.symm)
        hfarPair.symm)
  have hrawInt : Integrable (energyIntegrand Kprime t
      (fun x => u (t, x)) (energyTestRep v)) volume :=
    by simpa only [htest v] using hcomm.2.1
  refine ⟨hrawInt, ?_⟩
  have hGv : G t v = P t v - Fc t v + Fu t v - T.pivot (k t) v :=
    congrArg (fun L : V →L[ℝ] ℝ => L v) hGt
  have hscalar := nestedDual_scalar hPform hcomm'
  have htestForm := congrArg
    (fun φ : Space d → ℝ => energyForm Kprime t (fun x => u (t, x)) φ) (htest v)
  exact hGv.trans (hscalar.trans htestForm)

end MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications
