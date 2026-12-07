/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.BallCutoffRegionalTensorEquation
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.MixedWeightedTesting
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.EnergyTraceRepresentative
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.LocalizedMixedForcing
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Signed C¹-weighted energy identity for the exact-radius ball cutoff, obtained from the
regional tensor equation. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ENNReal InnerProductSpace Interval

private theorem regional_integrable_extend_zero
    {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {S D : Set α} (hS : MeasurableSet S) (hD : MeasurableSet D)
    (hSD : S ⊆ D) (g : α → ℝ)
    (hzero : ∀ z, z ∈ D \ S → g z = 0)
    (hg : IntegrableOn g S μ) :
    IntegrableOn g D μ ∧ (∫ z in D, g z ∂μ) = ∫ z in S, g z ∂μ := by
  have hDS : MeasurableSet (D \ S) := hD.diff hS
  have hzeroAE : g =ᵐ[μ.restrict (D \ S)] 0 := by
    apply ae_restrict_of_forall_mem hDS
    intro z hz
    exact hzero z hz
  have hgzero : IntegrableOn g (D \ S) μ :=
    (integrable_zero _ _ _).congr hzeroAE.symm
  have hunion : S ∪ (D \ S) = D := by
    ext z
    constructor
    · rintro (hz | hz)
      · exact hSD hz
      · exact hz.1
    · intro hz
      by_cases hzs : z ∈ S
      · exact Or.inl hzs
      · exact Or.inr ⟨hz, hzs⟩
  have htotal : IntegrableOn g D μ := by
    rw [← hunion]
    exact hg.union hgzero
  have hsplit := setIntegral_union disjoint_sdiff_right hDS hg hgzero
  rw [hunion] at hsplit
  have hzeroIntegral : (∫ z in D \ S, g z ∂μ) = 0 := by
    calc
      _ = ∫ z in D \ S, (0 : ℝ) ∂μ := integral_congr_ae hzeroAE
      _ = 0 := by simp
  refine ⟨htotal, ?_⟩
  calc
    (∫ z in D, g z ∂μ) =
        (∫ z in S, g z ∂μ) + ∫ z in D \ S, g z ∂μ := hsplit
    _ = ∫ z in S, g z ∂μ := by rw [hzeroIntegral, add_zero]

private theorem regional_cutoff_zero_outside_innerBall {d : ℕ}
    (x₀ : Space d) {R : ℝ} (hR : 0 < R)
    {x : Space d} (hx : x ∉ Metric.ball x₀ (7 * R / 8)) :
    ballCutoff x₀ R hR x = 0 := by
  by_contra hcut
  have hsupport : x ∈ Function.support (ballCutoff x₀ R hR) :=
    Function.mem_support.mpr hcut
  rw [ballCutoff_support] at hsupport
  have hxsmall : dist x x₀ < 3 * R / 4 := hsupport
  have hxinner : dist x x₀ < 7 * R / 8 := by nlinarith [hxsmall, hR]
  exact hx hxinner

theorem regional_ballCutoff_source_transport
    {d : ℕ} {x₀ : Space d} {R : ℝ} (hR : 0 < R)
    {Ω : Set (Space d)} (hΩ : MeasurableSet Ω) {J : Set ℝ} (hJ : MeasurableSet J)
    (f v φ : SpaceTime d → ℝ) (η : ℝ → ℝ) :
    let ξ := ballCutoff x₀ R hR
    let E := Ω ∩ Metric.ball x₀ (7 * R / 8)
    let D := Ω ∩ Metric.ball x₀ R
    let physical : SpaceTime d → ℝ := fun z => η z.1 * (f z * (ξ z.2 ^ 2 * v z))
    let localized : SpaceTime d → ℝ := fun z => η z.1 * ((ξ z.2 * f z) * φ z)
    (φ =ᵐ[volume.restrict (J ×ˢ E)] fun z => ξ z.2 * v z) →
    Integrable localized (volume.restrict (J ×ˢ E)) →
    Integrable physical (volume.restrict (J ×ˢ D)) ∧
      (∫ z in J ×ˢ D, physical z) = ∫ z in J ×ˢ E, localized z := by
  intro ξ E D physical localized hφ hf
  have hED : E ⊆ D := inter_subset_inter_right _ (Metric.ball_subset_ball (by linarith only [hR]))
  have hEq : physical =ᵐ[volume.restrict (J ×ˢ E)] localized := by
    filter_upwards [hφ] with z hφz
    dsimp [physical, localized]
    rw [hφz]
    ring
  have hZero : ∀ z ∈ (J ×ˢ D) \ (J ×ˢ E), physical z = 0 := by
    intro z hz
    have hx : z.2 ∉ Metric.ball x₀ (7 * R / 8) :=
      fun h => hz.2 ⟨hz.1.1, hz.1.2.1, h⟩
    simp [physical, ξ, regional_cutoff_zero_outside_innerBall x₀ hR hx]
  have hTransport := regional_integrable_extend_zero volume
    (hJ.prod (hΩ.inter Metric.isOpen_ball.measurableSet))
    (hJ.prod (hΩ.inter Metric.isOpen_ball.measurableSet)) (prod_mono Subset.rfl hED)
    physical hZero (hf.congr hEq.symm)
  exact ⟨hTransport.1, hTransport.2.trans (integral_congr_ae hEq)⟩

private theorem regional_raw_pairing {d : ℕ} (hd : 0 < d) {s lambda Lambda : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) {K : Kernel d} (hK : IsEllipticKernel s lambda Lambda K)
    (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda)
    {E : Set (Space d)} (hE : IsOpen E) (hbE : Bornology.IsBounded E)
    (t : ℝ) (u ξ : Space d → ℝ) (v : HsZero d s E)
    (hv : (Hs.toL2 s (v : Hs d s) : Space d → ℝ) =ᵐ[volume] fun x => ξ x * u x)
    {near far : ℝ}
    (hCommute : energyForm K t (fun x => ξ x * u x) (energyTestRep v) -
      energyForm K t u (fun x => ξ x * energyTestRep v x) = near + far) :
    energyForm K t u (fun x => ξ x ^ 2 * u x) =
      (kernelEnergyForm hd hs0 hs1 E hE hbE hK hlambda hLambda).formOperator t v v -
        near - far := by
  have hRep := (energyTestRep_spec hE.measurableSet v).1
  have ht : (fun x => ξ x * energyTestRep v x) =ᵐ[volume] (fun x => ξ x ^ 2 * u x) := by
    filter_upwards [hRep.trans hv] with x hx
    rw [hx]
    ring
  have ha := kernelEnergyForm_apply hd hs0 hs1 E hE hbE hK hlambda hLambda t v v
  rw [ha, energyForm_congr_ae K t hv hRep.symm]
  have hRaw : energyForm K t u (fun x => ξ x * energyTestRep v x) =
      energyForm K t u (fun x => ξ x ^ 2 * u x) :=
    energyForm_congr_ae K t Filter.EventuallyEq.rfl ht
  linarith only [hCommute, hRaw]

private theorem regional_weighted_cancel
    (boundary weightedForm derivative near far source raw : ℝ)
    (hbalance : boundary + weightedForm = derivative + near + far + source)
    (hform : weightedForm = raw + near + far) :
    boundary + raw = derivative + source := by
  linarith only [hbalance, hform]

private theorem regional_weighted_form_transfer
    {c e : ℝ} (hce : c ≤ e) (η : ℝ → ℝ)
    (A raw near far : ℝ → ℝ)
    (hA : IntervalIntegrable (fun t => η t * A t) volume c e)
    (hnear : IntervalIntegrable (fun t => η t * near t) volume c e)
    (hfar : IntervalIntegrable (fun t => η t * far t) volume c e)
    (hform : (fun t => η t * A t) =ᵐ[volume.restrict (Ioo c e)]
      (fun t => (η t * raw t + η t * near t) + η t * far t)) :
    IntervalIntegrable (fun t => η t * raw t) volume c e ∧
      (∫ t in c..e, η t * A t) =
        (∫ t in c..e, η t * raw t) +
          (∫ t in c..e, η t * near t) + ∫ t in c..e, η t * far t := by
  have hAOn : IntegrableOn (fun t => η t * A t) (Ioo c e) volume :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hce).1 hA
  have hnearOn : IntegrableOn (fun t => η t * near t) (Ioo c e) volume :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hce).1 hnear
  have hfarOn : IntegrableOn (fun t => η t * far t) (Ioo c e) volume :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hce).1 hfar
  have hrawAE : (fun t => η t * raw t) =ᵐ[volume.restrict (Ioo c e)]
      (fun t => (η t * A t - η t * near t) - η t * far t) := by
    filter_upwards [hform] with t ht
    have hscalar : η t * raw t = (η t * A t - η t * near t) - η t * far t := by
      linarith only [ht]
    exact hscalar
  have hrawOn : IntegrableOn (fun t => η t * raw t) (Ioo c e) volume := by
    have hsub : IntegrableOn
        (fun t => (η t * A t - η t * near t) - η t * far t)
        (Ioo c e) volume := (hAOn.sub hnearOn).sub hfarOn
    exact hsub.congr hrawAE.symm
  have hsum :
      (∫ t in Ioo c e, η t * A t) =
        (∫ t in Ioo c e, η t * raw t) +
          (∫ t in Ioo c e, η t * near t) + ∫ t in Ioo c e, η t * far t := by
    calc
      _ = ∫ t in Ioo c e, (η t * raw t + η t * near t) + η t * far t :=
        integral_congr_ae hform
      _ = (∫ t in Ioo c e, η t * raw t + η t * near t) +
          ∫ t in Ioo c e, η t * far t :=
        integral_add (hrawOn.add hnearOn) hfarOn
      _ = (∫ t in Ioo c e, η t * raw t) +
          (∫ t in Ioo c e, η t * near t) + ∫ t in Ioo c e, η t * far t := by
        rw [integral_add hrawOn hnearOn]
  have hAInt : (∫ t in c..e, η t * A t) = ∫ t in Ioo c e, η t * A t := by
    rw [intervalIntegral.integral_of_le hce, integral_Ioc_eq_integral_Ioo]
  have hrawInt : (∫ t in c..e, η t * raw t) = ∫ t in Ioo c e, η t * raw t := by
    rw [intervalIntegral.integral_of_le hce, integral_Ioc_eq_integral_Ioo]
  have hnearInt : (∫ t in c..e, η t * near t) = ∫ t in Ioo c e, η t * near t := by
    rw [intervalIntegral.integral_of_le hce, integral_Ioc_eq_integral_Ioo]
  have hfarInt : (∫ t in c..e, η t * far t) = ∫ t in Ioo c e, η t * far t := by
    rw [intervalIntegral.integral_of_le hce, integral_Ioc_eq_integral_Ioo]
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioo_of_le hce).2 hrawOn, ?_⟩
  rw [hAInt, hrawInt, hnearInt, hfarInt]
  exact hsum

/-- The original public solution has an actual continuous cutoff trace and an
actual parabolic-energy representative on `Ω ∩ B(x₀,7R/8)`. Its signed
C¹-weighted balance is stated with the original physical form and source.
Only the strict mixed forcing range with `d > 2s` is asserted here. -/
theorem publicWeak_mixed_ballCutoff_weighted_balance_exactRadius
    {d : ℕ} {s lambda Lambda : ℝ}
    (hd : 0 < d) (hs0 : 0 < s) (hs1 : s < 1) (hds : 2 * s < (d : ℝ))
    {q r : ℝ≥0∞} (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hgap : 2 * s * invExponent q + (d : ℝ) * invExponent r < 2 * s)
    {a b : ℝ} (hab : a < b)
    (Ω : Set (Space d)) (hΩ : IsOpen Ω) (x₀ : Space d)
    {R : ℝ} (hR : 0 < R) {K : Kernel d}
    (hK : IsEllipticKernel s lambda Lambda K)
    (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda)
    {u f : SpaceTime d → ℝ}
    (hu : IsWeakSolution s K (Ioo a b)
      (Ω ∩ Metric.ball x₀ R) u f)
    (hzero : u =ᵐ[volume.restrict
      (Ioo a b ×ˢ (Metric.ball x₀ R \ Ω))] 0)
    (hfnorm : mixedLpNorm q r (Ioo a b)
      (Ω ∩ Metric.ball x₀ R) f < ∞) :
    let I : Set ℝ := Ioo a b
    let D : Set (Space d) := Ω ∩ Metric.ball x₀ R
    let E : Set (Space d) := Ω ∩ Metric.ball x₀ (7 * R / 8)
    let ξ : Space d → ℝ := ballCutoff x₀ R hR
    letI : NormedAddCommGroup (HsZero d s E) := inferInstance
    letI : InnerProductSpace ℝ (HsZero d s E) := inferInstance
    ∃ (h : ℝ → Lp ℝ 2 (volume.restrict E))
      (U : ParabolicEnergy d s E I),
      ParabolicEnergy.Represents U (fun z => ξ z.2 * u z) ∧
      ContinuousOn h (Icc a b) ∧
      (∀ᵐ t ∂volume.restrict I,
        (h t : Space d → ℝ) =ᵐ[volume.restrict E]
          (fun x => ξ x * u (t, x))) ∧
      AbsolutelyContinuousOnInterval
        (fun t => (1 / 2 : ℝ) * ‖h t‖ ^ 2) a b ∧
      IntegrableOn
        (fun t => energyForm K t (fun x => u (t, x))
          (fun x => ξ x ^ 2 * u (t, x))) I volume ∧
      Integrable (fun z => f z * (ξ z.2 ^ 2 * u z))
        (volume.restrict (I ×ˢ D)) ∧
      ∀ c e : ℝ, c ∈ Icc a b → e ∈ Icc a b → c ≤ e →
        ∀ η : ℝ → ℝ, ContDiff ℝ 1 η →
          IntervalIntegrable
            (fun t => η t * energyForm K t (fun x => u (t, x))
              (fun x => ξ x ^ 2 * u (t, x))) volume c e ∧
          IntervalIntegrable
            (fun t => deriv η t * ((1 / 2 : ℝ) * ‖h t‖ ^ 2)) volume c e ∧
          Integrable (fun z : SpaceTime d =>
            η z.1 * (f z * (ξ z.2 ^ 2 * u z)))
              (volume.restrict (Ioo c e ×ˢ D)) ∧
          η e * ((1 / 2 : ℝ) * ‖h e‖ ^ 2) -
              η c * ((1 / 2 : ℝ) * ‖h c‖ ^ 2) +
            (∫ t in c..e, η t * energyForm K t (fun x => u (t, x))
              (fun x => ξ x ^ 2 * u (t, x))) =
          (∫ t in c..e, deriv η t * ((1 / 2 : ℝ) * ‖h t‖ ^ 2)) +
            ∫ z in Ioo c e ×ˢ D, η z.1 * (f z * (ξ z.2 ^ 2 * u z)) := by
  let I : Set ℝ := Ioo a b
  let D : Set (Space d) := Ω ∩ Metric.ball x₀ R
  let E : Set (Space d) := Ω ∩ Metric.ball x₀ (7 * R / 8)
  let ξ : Space d → ℝ := ballCutoff x₀ R hR
  let exactNormedAddGroup : NormedAddCommGroup (HsZero d s E) := inferInstance
  let exactInnerProductSpace : InnerProductSpace ℝ (HsZero d s E) := inferInstance
  have hE : IsOpen E := hΩ.inter Metric.isOpen_ball
  have hEset : MeasurableSet E := hE.measurableSet
  have hbE : Bornology.IsBounded E := Metric.isBounded_ball.subset inter_subset_right
  have hED : E ⊆ D := inter_subset_inter_right _ (Metric.ball_subset_ball (by linarith only [hR]))
  let fcut : SpaceTime d → ℝ := fun z => ξ z.2 * f z
  obtain ⟨hfcut, hcutLe⟩ :=
    mixedLpNorm_ballCutoff_restrict_le q r I hEset hED x₀ R hR f hu.2.2.2.2.1
  have hcutNorm := hcutLe.trans_lt hfnorm
  let T : HilbertTriple (HsZero d s E) (Lp ℝ 2 (volume.restrict E)) :=
    energyTriple hd s hs0 hs1 E hE
  let A : MeasurableEnergyForm T :=
    kernelEnergyForm hd hs0 hs1 E hE hbE hK hlambda hLambda
  have hT : T.inclusion = HsZero.toL2DomainCLM s E := rfl
  obtain ⟨W, G, k, hW, _, hk, _, _, hformComm, hraw⟩ :=
    publicWeak_ballCutoff_tensor_equation_exactRadius hd hs0 hs1 Ω hΩ x₀ hR
      hK hlambda hLambda hu hzero
  obtain ⟨h, U, φ, hUfst, hrepφ, hhcont, htrace, hglobalφ, hAC, hEndpoints⟩ :=
    mixed_energy_weighted_test_on_subinterval
      ⟨hs0, hs1⟩ hds q r hq hr hgap a b hab E hEset hbE T A hT
      fcut hfcut hcutNorm G k hk W hraw
  have hcutMeas : AEStronglyMeasurable (fun z => ξ z.2 * u z)
      (volume.restrict (I ×ˢ univ)) := by
    have hξm : Measurable (fun z : SpaceTime d => ξ z.2) :=
      (ballCutoff_contDiff x₀ R hR).continuous.measurable.comp measurable_snd
    exact hξm.aestronglyMeasurable.mul hu.2.2.2.1
  have hrepCut : ParabolicEnergy.Represents U (fun z => ξ z.2 * u z) :=
    ParabolicEnergy.represents_of_fst_eq U W hUfst
      (fun z => ξ z.2 * u z) hcutMeas hW
  have hφCut : φ =ᵐ[volume.restrict (I ×ˢ univ)]
      (fun z => ξ z.2 * u z) :=
    EnergyIntersection.representatives_ae_eq
      (Q := parabolicEnergyInclusion d s E) hrepφ hrepCut
  have htraceSections : ∀ᵐ t ∂volume.restrict I,
      (h t : Space d → ℝ) =ᵐ[volume.restrict E]
        (fun x => ξ x * u (t, x)) := by
    filter_upwards [htrace, hW] with t ht hWt
    change h t = HsZero.toL2Domain s E ((W : ℝ → HsZero d s E) t) at ht
    rw [ht]
    exact (LpToLpRestrictCLM_coeFn ℝ E
      (Hs.toL2 s ((W : ℝ → HsZero d s E) t : Hs d s))).trans (ae_restrict_of_ae hWt)
  have hφE := hφCut.filter_mono (ae_mono (Measure.restrict_mono
    (prod_mono_right (subset_univ E)) le_rfl))
  have hsourceGlobal := (regional_ballCutoff_source_transport hR hΩ.measurableSet
    measurableSet_Ioo f u φ (fun _ => 1) hφE (by simpa only [one_mul] using hglobalφ)).1
  let operatorForm : ℝ → ℝ := fun t =>
    A.formOperator t ((W : ℝ → HsZero d s E) t)
      ((W : ℝ → HsZero d s E) t)
  let nearForm : ℝ → ℝ := fun t =>
    (G : ℝ → HsZero d s E →L[ℝ] ℝ) t
      ((W : ℝ → HsZero d s E) t)
  let pivotForm : ℝ → ℝ := fun t =>
    T.pivot (k t) ((W : ℝ → HsZero d s E) t)
  let tracePivot : ℝ → ℝ := fun t => ⟪k t, h t⟫_ℝ
  let physicalForm : ℝ → ℝ := fun t =>
    energyForm K t (fun x => u (t, x)) (fun x => ξ x ^ 2 * u (t, x))
  have hpivotTrace : pivotForm =ᵐ[volume.restrict I] tracePivot := by
    filter_upwards [htrace] with t ht
    change T.pivot (k t) ((W : ℝ → HsZero d s E) t) = ⟪k t, h t⟫_ℝ
    rw [HilbertTriple.pivot_apply]
    exact congrArg (fun z : Lp ℝ 2 (volume.restrict E) => ⟪k t, z⟫_ℝ) ht.symm
  have hphysicalScalar : physicalForm =ᵐ[volume.restrict I]
      (fun t => operatorForm t - nearForm t - pivotForm t) := by
    filter_upwards [hformComm, hW] with t hcomm hWt
    exact regional_raw_pairing hd hs0 hs1 hK hlambda hLambda hE hbE t
      (fun x => u (t, x)) ξ ((W : ℝ → HsZero d s E) t) hWt
      (hcomm ((W : ℝ → HsZero d s E) t)).2.2
  have hformSplit (η : ℝ → ℝ) :
      (fun t => η t * operatorForm t) =ᵐ[volume.restrict I]
        (fun t => (η t * physicalForm t + η t * nearForm t) +
          η t * tracePivot t) := by
    filter_upwards [hphysicalScalar, hpivotTrace] with t hraw hpivot
    have hraw' : physicalForm t = operatorForm t - nearForm t - pivotForm t := hraw
    calc
      η t * operatorForm t =
          (η t * physicalForm t + η t * nearForm t) + η t * pivotForm t := by
        rw [hraw']
        ring
      _ = (η t * physicalForm t + η t * nearForm t) + η t * tracePivot t := by
        rw [hpivot]
  let oneWeight : ℝ → ℝ := fun _ => 1
  have honeWeight : ContDiff ℝ 1 oneWeight := by
    simpa only [oneWeight] using
      (contDiff_const : ContDiff ℝ 1 (fun _ : ℝ => (1 : ℝ)))
  have hglobalEndpoints := hEndpoints a b
    ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩ hab.le oneWeight honeWeight
  have hglobalFormTransfer := regional_weighted_form_transfer hab.le oneWeight
    operatorForm physicalForm nearForm tracePivot hglobalEndpoints.2.1
    hglobalEndpoints.2.2.1 hglobalEndpoints.2.2.2.1 (hformSplit oneWeight)
  have hphysicalFormGlobal : IntegrableOn physicalForm I volume := by
    have h := (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).1
      hglobalFormTransfer.1
    simpa only [oneWeight, one_mul] using h
  refine ⟨h, U, hrepCut, hhcont, htraceSections, hAC,
    hphysicalFormGlobal, by simpa only [one_mul] using hsourceGlobal, ?_⟩
  intro c e hc he hce η hη
  have hsub : Ioo c e ⊆ I := by
    intro t ht
    exact ⟨hc.1.trans_lt ht.1, ht.2.trans_le he.2⟩
  have hformSplitCE :
      (fun t => η t * operatorForm t) =ᵐ[volume.restrict (Ioo c e)]
        (fun t => (η t * physicalForm t + η t * nearForm t) +
          η t * tracePivot t) :=
    (hformSplit η).filter_mono
      (ae_mono (Measure.restrict_mono hsub le_rfl))
  have hendpoint := hEndpoints c e hc he hce η hη
  have hformTransfer := regional_weighted_form_transfer hce η
    operatorForm physicalForm nearForm tracePivot hendpoint.2.1
    hendpoint.2.2.1 hendpoint.2.2.2.1 hformSplitCE
  have hφCE := hφE.filter_mono (ae_mono (Measure.restrict_mono (prod_mono_left hsub) le_rfl))
  obtain ⟨hsourceInt, hsourceIntegral⟩ := regional_ballCutoff_source_transport hR hΩ.measurableSet
    measurableSet_Ioo f u φ η hφCE hendpoint.2.2.2.2.1
  have hcancel := regional_weighted_cancel _ _ _ _ _ _ _ hendpoint.2.2.2.2.2
    hformTransfer.2
  refine ⟨hformTransfer.1, hendpoint.1, hsourceInt, ?_⟩
  rw [hsourceIntegral]
  exact hcancel

end MathLeanDirichletHeatKernelBounds.Internal.Variational

end
