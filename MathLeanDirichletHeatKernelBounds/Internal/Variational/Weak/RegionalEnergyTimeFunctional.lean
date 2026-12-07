/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.RegionalEnergyFunctional
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Hilbert.Forms

/-! The actual regional interaction defines an L²-time path in the energy dual.

Only integrated local interaction energy and local L² mass are used. In
particular, the construction does not require global Hˢ sections or tail data.
-/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory MeasureTheory.Measure Set
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ENNReal

variable {d : ℕ}

private theorem time_fractionalEnergy_measurable {s : ℝ} (D U : Set (Space d))
    (V : SpaceTime d → ℝ) (hV : Measurable V) :
    Measurable (fun t : ℝ => fractionalEnergy s D U (fun x => V (t, x))) := by
  unfold fractionalEnergy
  have hm : Measurable (fun z : ℝ × Space d × Space d =>
      ENNReal.ofReal ((V (z.1, z.2.1) - V (z.1, z.2.2)) ^ 2 /
        ‖z.2.1 - z.2.2‖ ^ ((d : ℝ) + 2 * s))) := by
    fun_prop
  exact hm.lintegral_prod_right

private theorem time_localMass_measurable (D : Set (Space d))
    (V : SpaceTime d → ℝ) (hV : Measurable V) :
    Measurable (fun t : ℝ =>
      ∫⁻ x in D, ENNReal.ofReal (V (t, x) ^ 2)) := by
  exact ((hV.pow_const 2).ennreal_ofReal).lintegral_prod_right

private theorem product_localMass_finite (I : Set ℝ) (D : Set (Space d))
    (V : SpaceTime d → ℝ) (hV : Measurable V)
    (hL2 : MemLp V 2 (volume.restrict (I ×ˢ D))) :
    (∫⁻ t in I, ∫⁻ x in D, ENNReal.ofReal (V (t, x) ^ 2)) < ∞ := by
  have hi := hL2.integrable_sq
  have hfin : (∫⁻ z, ‖V z ^ 2‖ₑ ∂volume.restrict (I ×ˢ D)) < ∞ := hi.2
  rw [spacetime_restrict_eq_prod] at hfin
  have hnn : (fun z : SpaceTime d => ‖V z ^ 2‖ₑ) =
      (fun z => ENNReal.ofReal (V z ^ 2)) := by
    funext z
    rw [Real.eNorm_eq_ofReal (sq_nonneg _)]
  rw [hnn,
    lintegral_prod _ ((hV.pow_const 2).ennreal_ofReal.aemeasurable)] at hfin
  exact hfin

/-- Changing the first representative on a spatial null set leaves the actual
regional pairing unchanged. The claim is simultaneous for every right input. -/
theorem localInteractionPair_congr_left_ae (K : Kernel d) (t : ℝ)
    (D U : Set (Space d)) {g g' v : Space d → ℝ}
    (hg : g =ᵐ[volume] g') :
    localInteractionPair K t D U g v = localInteractionPair K t D U g' v := by
  have hpair := ae_pair_of_ae hg hg
  rw [← space_pair_volume_eq_prod] at hpair
  have hpair' : ∀ᵐ z ∂(volume : Measure (Space d × Space d)).restrict
      (energyInteraction D U), g z.1 = g' z.1 ∧ g z.2 = g' z.2 :=
    ae_restrict_of_ae hpair
  have hi : energyIntegrand K t g v =ᵐ[
      (volume : Measure (Space d × Space d)).restrict (energyInteraction D U)]
      energyIntegrand K t g' v := by
    filter_upwards [hpair'] with z hz
    simp only [energyIntegrand, hz.1, hz.2]
  unfold localInteractionPair
  rw [integral_congr_ae hi]

/-- Changing the test representative on a spatial null set leaves the actual
regional pairing unchanged. -/
theorem localInteractionPair_congr_right_ae (K : Kernel d) (t : ℝ)
    (D U : Set (Space d)) {g v v' : Space d → ℝ}
    (hv : v =ᵐ[volume] v') :
    localInteractionPair K t D U g v = localInteractionPair K t D U g v' := by
  have hpair := ae_pair_of_ae hv hv
  rw [← space_pair_volume_eq_prod] at hpair
  have hpair' : ∀ᵐ z ∂(volume : Measure (Space d × Space d)).restrict
      (energyInteraction D U), v z.1 = v' z.1 ∧ v z.2 = v' z.2 :=
    ae_restrict_of_ae hpair
  have hi : energyIntegrand K t g v =ᵐ[
      (volume : Measure (Space d × Space d)).restrict (energyInteraction D U)]
      energyIntegrand K t g v' := by
    filter_upwards [hpair'] with z hz
    simp only [energyIntegrand, hz.1, hz.2]
  unfold localInteractionPair
  rw [integral_congr_ae hi]

private theorem localInteractionPair_time_measurable {s lambda Lambda : ℝ}
    {K : Kernel d} (hK : IsEllipticKernel s lambda Lambda K)
    (D U : Set (Space d)) (V : SpaceTime d → ℝ) (hV : Measurable V)
    (v : Hs d s) :
    Measurable (fun t : ℝ => localInteractionPair K t D U
      (fun x => V (t, x)) (Hs.toL2 s v)) := by
  let w : Space d → ℝ :=
    (Lp.aestronglyMeasurable (Hs.toL2 s v)).mk (Hs.toL2 s v)
  have hwm : Measurable w :=
    (Lp.aestronglyMeasurable (Hs.toL2 s v)).measurable_mk
  have hw : w =ᵐ[volume] Hs.toL2 s v :=
    (Lp.aestronglyMeasurable (Hs.toL2 s v)).ae_eq_mk.symm
  have hjoint : Measurable (fun z : ℝ × (Space d × Space d) =>
      energyIntegrand K z.1 (fun x => V (z.1, x)) w z.2) := by
    have hKm : Measurable (fun z : ℝ × Space d × Space d =>
      K z.1 z.2.1 z.2.2) := hK.1
    unfold energyIntegrand
    fun_prop
  have hInt : Measurable (fun t : ℝ =>
      ∫ z : Space d × Space d,
        energyIntegrand K t (fun x => V (t, x)) w z
          ∂(volume.restrict (energyInteraction D U))) := by
    exact hjoint.stronglyMeasurable.integral_prod_right'.measurable
  have hbase : Measurable (fun t : ℝ => localInteractionPair K t D U
      (fun x => V (t, x)) w) := by
    change Measurable (fun t : ℝ => (1 / 2 : ℝ) *
      ∫ z : Space d × Space d,
        energyIntegrand K t (fun x => V (t, x)) w z
          ∂(volume.restrict (energyInteraction D U)))
    exact measurable_const.mul hInt
  have heq : (fun t : ℝ => localInteractionPair K t D U
      (fun x => V (t, x)) (Hs.toL2 s v)) =
      (fun t => localInteractionPair K t D U (fun x => V (t, x)) w) := by
    funext t
    symm
    exact localInteractionPair_congr_right_ae K t D U
      (g := fun x => V (t, x)) hw
  rw [heq]
  exact hbase

/-- The actual local interaction pairing is represented by a strongly
measurable, square-integrable dual-valued path. On one common a.e. time set it
acts on every global energy test by the literal regional pairing, and its
operator norm is bounded by the square root of the actual integrated-energy
density. -/
theorem localInteractionTimeFunctional {s lambda Lambda : ℝ} {K : Kernel d}
    (hd : 0 < d) (hK : IsEllipticKernel s lambda Lambda K)
    (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda)
    (I : Set ℝ) (D U : Set (Space d))
    (u : SpaceTime d → ℝ)
    (hu : AEStronglyMeasurable u (volume.restrict (I ×ˢ univ)))
    (hL2 : MemLp u 2 (volume.restrict (I ×ˢ D)))
    (hE : (∫⁻ t in I, fractionalEnergy s D U
      (fun x => u (t, x))) < ∞) :
    ∃ F : Lp (Hs d s →L[ℝ] ℝ) 2 (volume.restrict I),
      ∃ F₀ : ℝ → (Hs d s →L[ℝ] ℝ),
        StronglyMeasurable F₀ ∧
        (F : ℝ → (Hs d s →L[ℝ] ℝ)) =ᵐ[volume.restrict I] F₀ ∧
      ∀ᵐ t ∂(volume.restrict I),
        (∀ v : Hs d s,
          F t v = localInteractionPair K t D U
            (fun x => u (t, x)) (Hs.toL2 s v)) ∧
        ‖F t‖ ≤ (Lambda / 2) *
          (fractionalEnergy s D U (fun x => u (t, x))).toReal ^
            (1 / 2 : ℝ) := by
  let μ : Measure ℝ := volume.restrict I
  let V : SpaceTime d → ℝ := hu.mk u
  have hV : Measurable V := hu.measurable_mk
  have heq : u =ᵐ[volume.restrict (I ×ˢ univ)] V := hu.ae_eq_mk
  have hle (E : Set (Space d)) : volume.restrict (I ×ˢ E) ≤
      volume.restrict (I ×ˢ univ) :=
    Measure.restrict_mono (prod_mono_right (subset_univ E)) le_rfl
  have hVL2 : MemLp V 2 (volume.restrict (I ×ˢ D)) :=
    hL2.ae_eq (heq.filter_mono (ae_mono (hle D)))
  have hslices : ∀ᵐ t ∂μ,
      (fun x => u (t, x)) =ᵐ[volume] (fun x => V (t, x)) := by
    simpa only [Measure.restrict_univ, Filter.EventuallyEq] using
      ae_slices_of_ae_spacetime_restrict heq
  have hVE : (∫⁻ t in I, fractionalEnergy s D U
      (fun x => V (t, x))) < ∞ := by
    have hcongr : (∫⁻ t in I, fractionalEnergy s D U
        (fun x => V (t, x))) =
        ∫⁻ t in I, fractionalEnergy s D U (fun x => u (t, x)) := by
      apply lintegral_congr_ae
      filter_upwards [hslices] with t ht
      exact fractionalEnergy_congr_ae s D U ht.symm
    rw [hcongr]
    exact hE
  have hEm : Measurable (fun t : ℝ =>
      fractionalEnergy s D U (fun x => V (t, x))) :=
    time_fractionalEnergy_measurable D U V hV
  have hMassMeas : Measurable (fun t : ℝ =>
      ∫⁻ x in D, ENNReal.ofReal (V (t, x) ^ 2)) :=
    time_localMass_measurable D V hV
  have hMassFinite : (∫⁻ t in I, ∫⁻ x in D,
      ENNReal.ofReal (V (t, x) ^ 2)) < ∞ :=
    product_localMass_finite I D V hV hVL2
  let good : Set ℝ := {t |
    fractionalEnergy s D U (fun x => V (t, x)) < ∞ ∧
      (∫⁻ x in D, ENNReal.ofReal (V (t, x) ^ 2)) < ∞}
  have hgood : MeasurableSet good := by
    dsimp [good]
    exact (measurableSet_lt hEm measurable_const).inter
      (measurableSet_lt hMassMeas measurable_const)
  have hgood_ae : ∀ᵐ t ∂μ, t ∈ good := by
    have hEae : ∀ᵐ t ∂μ,
        fractionalEnergy s D U (fun x => V (t, x)) < ∞ :=
      ae_lt_top hEm hVE.ne
    have hMae : ∀ᵐ t ∂μ,
        (∫⁻ x in D, ENNReal.ofReal (V (t, x) ^ 2)) < ∞ :=
      ae_lt_top hMassMeas hMassFinite.ne
    filter_upwards [hEae, hMae] with t htE htM
    exact ⟨htE, htM⟩
  have hVsection (t : ℝ) : Measurable (fun x : Space d => V (t, x)) :=
    hV.comp (measurable_const.prodMk measurable_id)
  have hlocal (t : ℝ) (ht : t ∈ good) :
      MemLocalEnergy s D U (fun x => V (t, x)) := by
    have hMass : (∫⁻ x in D,
        ENNReal.ofReal (V (t, x) ^ 2)) < ∞ := ht.2
    have hsq : Integrable (fun x : Space d => V (t, x) ^ 2)
        (volume.restrict D) := by
      apply (lintegral_ofReal_ne_top_iff_integrable
        ((hVsection t).pow_const 2).aestronglyMeasurable
        (Filter.Eventually.of_forall fun x => sq_nonneg _)).mp
      exact hMass.ne
    have hVd : AEStronglyMeasurable (fun x : Space d => V (t, x))
        (volume.restrict D) := (hVsection t).aestronglyMeasurable.restrict
    have hL2t : MemLp (fun x : Space d => V (t, x)) 2
        (volume.restrict D) :=
      (memLp_two_iff_integrable_sq hVd).2 hsq
    exact ⟨(hVsection t).aemeasurable.restrict, hL2t, ht.1⟩
  let Fraw : ℝ → (Hs d s →L[ℝ] ℝ) := fun t =>
    if ht : t ∈ good then
      localInteractionFunctional hd hK hlambda hLambda t D U
        (fun x => V (t, x)) (hlocal t ht)
    else 0
  have hFscalar (v : Hs d s) : Measurable (fun t : ℝ => Fraw t v) := by
    have hp : Measurable (fun t : ℝ => localInteractionPair K t D U
        (fun x => V (t, x)) (Hs.toL2 s v)) :=
      localInteractionPair_time_measurable hK D U V hV v
    have hpw : Measurable (fun t : ℝ =>
        if t ∈ good then localInteractionPair K t D U
          (fun x => V (t, x)) (Hs.toL2 s v) else 0) :=
      Measurable.ite hgood hp measurable_const
    convert hpw using 1
    funext t
    by_cases ht : t ∈ good
    · simp [Fraw, ht, localInteractionFunctional_apply]
    · simp [Fraw, ht]
  let : CompleteSpace (Hs d s) := inferInstance
  let : SecondCountableTopology (Hs d s) := inferInstance
  have hFstrong : StronglyMeasurable Fraw :=
    dual_stronglyMeasurable_of_eval Fraw hFscalar
  let energySqrt : ℝ → ℝ := fun t =>
    (fractionalEnergy s D U (fun x => V (t, x))).toReal ^ (1 / 2 : ℝ)
  have hEnergySqrtMeas : Measurable energySqrt := by
    dsimp [energySqrt]
    fun_prop
  have hEnergyReal : Integrable (fun t : ℝ =>
      (fractionalEnergy s D U (fun x => V (t, x))).toReal) μ :=
    integrable_toReal_of_lintegral_ne_top hEm.aemeasurable hVE.ne
  have hEnergySqrt : MemLp energySqrt 2 μ := by
    apply (memLp_two_iff_integrable_sq hEnergySqrtMeas.aestronglyMeasurable).2
    have hsquare : (fun t : ℝ => energySqrt t ^ 2) =
        fun t => (fractionalEnergy s D U (fun x => V (t, x))).toReal := by
      funext t
      dsimp [energySqrt]
      rw [← Real.sqrt_eq_rpow, Real.sq_sqrt ENNReal.toReal_nonneg]
    rw [hsquare]
    exact hEnergyReal
  have hC : 0 ≤ Lambda / 2 :=
    div_nonneg (le_trans hlambda.le hLambda) (by norm_num)
  have hFnorm : ∀ t : ℝ, ‖Fraw t‖ ≤ Lambda / 2 * energySqrt t := by
    intro t
    by_cases ht : t ∈ good
    · have hbound := localInteractionFunctional_norm_le hd hK hlambda hLambda
        t D U (fun x => V (t, x)) (hlocal t ht)
      simpa [Fraw, ht, energySqrt, mul_comm] using hbound
    · simp only [Fraw, dite_eq_right ht, norm_zero]
      apply mul_nonneg hC
      dsimp [energySqrt]
      exact Real.rpow_nonneg ENNReal.toReal_nonneg _
  have hFmem : MemLp Fraw 2 μ := by
    apply MeasureTheory.MemLp.of_le_mul (c := Lambda / 2)
      hEnergySqrt hFstrong.aestronglyMeasurable
    filter_upwards [] with t
    change ‖Fraw t‖ ≤ (Lambda / 2) * ‖energySqrt t‖
    have hsqrt : 0 ≤ energySqrt t := by
      dsimp [energySqrt]
      exact Real.rpow_nonneg ENNReal.toReal_nonneg _
    simpa only [Real.norm_eq_abs, abs_of_nonneg hsqrt] using hFnorm t
  let F : Lp (Hs d s →L[ℝ] ℝ) 2 μ := hFmem.toLp Fraw
  have hcoeff : ∀ᵐ t ∂μ, F t = Fraw t := hFmem.coeFn_toLp
  refine ⟨F, Fraw, hFstrong, hcoeff, ?_⟩
  filter_upwards [hcoeff, hslices, hgood_ae] with t htF htSlice htGood
  constructor
  · intro v
    rw [htF]
    have hraw : Fraw t v = localInteractionPair K t D U
        (fun x => V (t, x)) (Hs.toL2 s v) := by
      simp only [Fraw, dite_eq_left htGood, localInteractionFunctional_apply]
    rw [hraw]
    exact (localInteractionPair_congr_left_ae K t D U htSlice).symm
  · rw [htF]
    have hbound := hFnorm t
    have hEcongr : fractionalEnergy s D U (fun x => V (t, x)) =
        fractionalEnergy s D U (fun x => u (t, x)) :=
      fractionalEnergy_congr_ae s D U htSlice.symm
    simpa [energySqrt, hEcongr, mul_comm] using hbound

end MathLeanDirichletHeatKernelBounds.Internal.Variational
