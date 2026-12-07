/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.OrderedRegularizedBalance
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.SourceEndpointBalance
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.EnergySourceFunctionals

import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.MollificationInterior
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.EnergySourceConvergence

/-! The physical ordered positive-part balance for an actual L²-dual source
and an integrable interior L² source, without mixed-source assumptions. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set Filter
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ContDiff ENNReal Interval RealInnerProductSpace InnerProductSpace Topology

private theorem orderedDualL1_intervalIntegral_congr
    {r t : ℝ} (hrt : r ≤ t) {f g : ℝ → ℝ}
    (hfg : f =ᵐ[volume.restrict (Ioo r t)] g) :
    (∫ τ in r..t, f τ) = ∫ τ in r..t, g τ := by
  simp only [intervalIntegral.integral_of_le hrt, integral_Ioc_eq_integral_Ioo]
  exact integral_congr_ae hfg

/-- The physical ordered positive-part balance for an actual L²-dual source
and an integrable interior L² source, on every closed subinterval. -/
theorem orderedTimeMollify_positivePart_dualL1_balance_all_endpoints
    {d : ℕ} (hd : 0 < d) (s a b : ℝ) (hs0 : 0 < s) (hs1 : s < 1)
    (hab : a < b) (D : Set (Space d)) (hD : IsOpen D)
    (u : SpaceTime d → ℝ)
    (hu : AEStronglyMeasurable u
      ((volume : Measure (SpaceTime d)).restrict
        (Ioo a b ×ˢ (Set.univ : Set (Space d)))))
    (hL2 : MemLp u 2 ((volume : Measure (SpaceTime d)).restrict (Ioo a b ×ˢ D)))
    (hEnergy : (∫⁻ τ in Ioo a b,
      fractionalEnergy s D univ (fun x => u (τ, x))) < (∞ : ℝ≥0∞))
    (hTail : (∫⁻ τ in Ioo a b,
      weightedTailNorm s (fun x => u (τ, x))) < (∞ : ℝ≥0∞))
    (hExterior : u ≤ᵐ[(volume : Measure (SpaceTime d)).restrict
      (Ioo a b ×ˢ Dᶜ)] 0)
    (h : ℝ → Lp ℝ 2 (volume.restrict D))
    (hcont : ContinuousOn h (Icc a b))
    (htrace : ∀ᵐ τ ∂(volume.restrict (Ioo a b)),
      (h τ : Space d → ℝ) =ᵐ[volume.restrict D] (fun x => u (τ, x)))
    (G : Lp (HsZero d s D →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b)))
    (k : ℝ → Lp ℝ 2 (volume.restrict D))
    (hk : Integrable k (volume.restrict (Ioo a b)))
    (hweak : ∀ (η : ℝ → ℝ) (_hη : ContDiff ℝ ∞ η)
      (_hc : HasCompactSupport η), tsupport η ⊆ Ioo a b →
      ∀ v : HsZero d s D,
        -(∫ τ in Ioo a b, deriv η τ *
          (energyTriple hd s hs0 hs1 D hD).pivot (h τ) v) =
        (∫ τ in Ioo a b, η τ * G τ v) +
          (∫ τ in Ioo a b, η τ * inner ℝ (k τ)
            (HsZero.toL2Domain s D v))) :
    letI : NormedAddCommGroup (HsZero d s D) := inferInstance
    letI : InnerProductSpace ℝ (HsZero d s D) := inferInstance
    ∃ P : ParabolicEnergy d s D (Ioo a b),
      ParabolicEnergy.Represents P (fun z => positivePart (u z)) ∧
      (∀ᵐ τ ∂volume.restrict (Ioo a b),
        HsZero.toL2Domain s D (P.val.1 τ) = positivePartL2 (h τ)) ∧
      Integrable (fun τ => G τ (P.val.1 τ)) (volume.restrict (Ioo a b)) ∧
      Integrable (fun τ => inner ℝ (k τ) (positivePartL2 (h τ)))
        (volume.restrict (Ioo a b)) ∧
      ∀ r t, a ≤ r → r ≤ t → t ≤ b →
        positivePartPotential (h t) - positivePartPotential (h r) =
          (∫ τ in r..t, G τ (P.val.1 τ)) +
          (∫ τ in r..t, inner ℝ (k τ) (positivePartL2 (h τ))) := by
  let : NormedAddCommGroup (HsZero d s D) := inferInstance
  let : InnerProductSpace ℝ (HsZero d s D) := inferInstance
  let I : Set ℝ := Ioo a b
  let Q : HsZero d s D →L[ℝ] Lp ℝ 2 (volume : Measure (Space d)) :=
    parabolicEnergyInclusion d s D
  let Rdom : Lp ℝ 2 (volume : Measure (Space d)) →L[ℝ]
      Lp ℝ 2 (volume.restrict D) :=
    LpToLpRestrictCLM (Space d) ℝ ℝ (volume : Measure (Space d)) 2 D
  let dualF : ParabolicEnergy d s D I →L[ℝ] ℝ := energyDualFunctional Q I G
  let pivotF : ParabolicEnergy d s D I →L[ℝ] ℝ :=
    energyL1Functional Q I Rdom k hk
  let totalF : ParabolicEnergy d s D I →L[ℝ] ℝ := dualF + pivotF
  have hRdom (v : HsZero d s D) : Rdom (Q v) = HsZero.toL2Domain s D v := by
    have happly := congrArg (fun T : HsZero d s D →L[ℝ]
        Lp ℝ 2 (volume.restrict D) => T v)
      (parabolicEnergy_domainRestrictionCLM_comp d s D)
    simpa only [ContinuousLinearMap.comp_apply, HsZero.toL2DomainCLM_apply] using
      happly
  have hweakTotal : ∀ (η : ℝ → ℝ) (hη : ContDiff ℝ ∞ η)
      (hc : HasCompactSupport η), tsupport η ⊆ I →
      ∀ v : HsZero d s D,
        -(∫ τ in I, deriv η τ *
          (energyTriple hd s hs0 hs1 D hD).pivot (h τ) v) =
          totalF (EnergyIntersection.smoothTensor Q I η hη.continuous hc v) := by
    intro η hη hc hηI v
    have hdual := energyDualFunctional_smoothTensor Q I G η hη.continuous hc v
    have hpivot := energyL1Functional_smoothTensor Q I Rdom k hk
      η hη.continuous hc v
    have hpivotEq :
        (∫ τ in I, η τ * inner ℝ (k τ) (Rdom (Q v))) =
          ∫ τ in I, η τ * inner ℝ (k τ) (HsZero.toL2Domain s D v) := by
      exact integral_congr_ae (Filter.Eventually.of_forall fun τ =>
        congrArg (fun w => η τ * inner ℝ (k τ) w) (hRdom v))
    have htotalEq : totalF (EnergyIntersection.smoothTensor Q I η
        hη.continuous hc v) =
        (∫ τ in I, η τ * G τ v) +
          (∫ τ in I, η τ * inner ℝ (k τ) (HsZero.toL2Domain s D v)) := by
      exact congrArg₂ (fun x y : ℝ => x + y) hdual (hpivot.trans hpivotEq)
    calc
      _ = (∫ τ in I, η τ * G τ v) +
            (∫ τ in I, η τ * inner ℝ (k τ) (HsZero.toL2Domain s D v)) :=
        hweak η hη hc hηI v
      _ = totalF (EnergyIntersection.smoothTensor Q I η hη.continuous hc v) :=
        htotalEq.symm
  obtain ⟨U, P, M, hFacts⟩ := orderedTimeMollify_positivePart_parabolicEnergy_balance
    hd s a b hs0 hs1 hab D hD u hu hL2 hEnergy hTail hExterior h hcont htrace
    totalF hweakTotal
  have hM : 0 ≤ M := hFacts.1
  have hRepP : ParabolicEnergy.Represents P (fun z => positivePart (u z)) :=
    hFacts.2.2.1
  have hPdomain : ∀ᵐ τ ∂volume.restrict I,
      HsZero.toL2Domain s D (P.val.1 τ) = positivePartL2 (h τ) :=
    hFacts.2.2.2.2.2.2.1
  have hUnorm : ∀ n, ‖U n‖ ≤ M := hFacts.2.2.2.1
  have hconv : Tendsto (fun n => (U n).val.1) atTop (𝓝 P.val.1) :=
    hFacts.2.2.2.2.2.2.2.2.2.1
  have hregularized := hFacts.2.2.2.2.2.2.2.2.2.2
  have hstrict (r t : ℝ) (har : a < r) (hrt : r ≤ t) (htb : t < b) :
      positivePartPotential (h t) - positivePartPotential (h r) =
        totalF (EnergyIntersection.timeIndicator P (Ioo r t) measurableSet_Ioo) := by
    let S : Set ℝ := Ioo r t
    let V₀ : ParabolicEnergy d s D I :=
      EnergyIntersection.timeIndicator P S measurableSet_Ioo
    let Vn : ℕ → ParabolicEnergy d s D I := fun n =>
      energyTimeMollifyCLM Q I measurableSet_Ioo (timeMollifyRadius n)
        (timeMollifyRadius_pos n)
        (EnergyIntersection.timeIndicator (U n) S measurableSet_Ioo)
    let avg : ℕ → ℝ → Lp ℝ 2 (volume.restrict D) := fun n τ =>
      timeMollify (timeMollifyRadius n) (timeMollifyRadius_pos n)
        ((Ioo a b).indicator h) τ
    have hregularized' := hregularized r t har hrt htb
    let N : ℕ := Classical.choose hregularized'
    have hN : ∀ n, N ≤ n →
        positivePartPotential (avg n t) - positivePartPotential (avg n r) =
          totalF (Vn n) := by
      intro n hn
      simpa only [Vn, S, avg] using (Classical.choose_spec hregularized' n hn)
    have hdual := energyDualFunctional_timeIndicator_mollify_tendsto
      (Q := Q) measurableSet_Ioo G U P S measurableSet_Ioo hconv
    have hpivot := energyL1Functional_timeIndicator_mollify_tendsto
      (Q := Q) (R := Rdom) k hk U P S measurableSet_Ioo M hM hUnorm hconv
    have htotal : Tendsto (fun n => totalF (Vn n)) atTop (𝓝 (totalF V₀)) := by
      change Tendsto
        (fun n => energyDualFunctional Q I G (Vn n) +
          energyL1Functional Q I Rdom k hk (Vn n)) atTop
        (𝓝 (energyDualFunctional Q I G V₀ +
          energyL1Functional Q I Rdom k hk V₀))
      exact hdual.add hpivot
    have havg := timeMollify_indicator_tendstoUniformlyOn_of_ae_eq
      har htb hcont (Filter.EventuallyEq.rfl :
        h =ᵐ[volume.restrict (Ioo a b)] h)
    have havg_r : Tendsto (fun n => avg n r) atTop (𝓝 (h r)) := by
      simpa only [avg] using havg.tendsto_at ⟨le_rfl, hrt⟩
    have havg_t : Tendsto (fun n => avg n t) atTop (𝓝 (h t)) := by
      simpa only [avg] using havg.tendsto_at ⟨hrt, le_rfl⟩
    have hpotential_r : Tendsto (fun n => positivePartPotential (avg n r))
        atTop (𝓝 (positivePartPotential (h r))) :=
      (contDiff_positivePartPotential.continuous.tendsto (h r)).comp havg_r
    have hpotential_t : Tendsto (fun n => positivePartPotential (avg n t))
        atTop (𝓝 (positivePartPotential (h t))) :=
      (contDiff_positivePartPotential.continuous.tendsto (h t)).comp havg_t
    have hpotentialDifference :
        Tendsto (fun n => positivePartPotential (avg n t) -
          positivePartPotential (avg n r)) atTop
          (𝓝 (positivePartPotential (h t) - positivePartPotential (h r))) :=
      hpotential_t.sub hpotential_r
    have heventual : (fun n => totalF (Vn n)) =ᶠ[atTop]
        (fun n => positivePartPotential (avg n t) - positivePartPotential (avg n r)) := by
      filter_upwards [eventually_atTop.2 ⟨N, fun n hn => hn⟩] with n hn
      exact (hN n hn).symm
    have hlimit := tendsto_nhds_unique hpotentialDifference
      (Filter.Tendsto.congr' heventual htotal)
    simpa only [V₀, S] using hlimit
  let E : ℝ → ℝ := fun τ => positivePartPotential (h τ)
  have hE : ContinuousOn E (Icc a b) := by
    dsimp [E]
    exact contDiff_positivePartPotential.continuous.continuousOn.comp hcont
      (fun _ _ => Set.mem_univ _)
  let zeroF : ParabolicEnergy d s D I →L[ℝ] ℝ := 0
  have hzeroF (W : ParabolicEnergy d s D I) (ψ : SpaceTime d → ℝ)
      (_ : ParabolicEnergy.Represents W ψ) :
      Integrable (fun z => (0 : ℝ) * ψ z)
        (volume.restrict (I ×ˢ D)) ∧
      zeroF W = ∫ z in I ×ˢ D, (0 : ℝ) * ψ z := by
    constructor <;> simp [zeroF]
  have hbalance (r t : ℝ) (har : a < r) (hrt : r ≤ t) (htb : t < b) :
      E t - E r = (totalF + zeroF - zeroF)
        (EnergyIntersection.timeIndicator P (Ioo r t) measurableSet_Ioo) := by
    simpa only [E, zeroF, add_zero, sub_zero] using hstrict r t har hrt htb
  obtain ⟨hGint, hPivInt, _, _, hbalanceAll⟩ := parabolicEnergy_sourceEndpointBalance
    (d := d) (s := s) (D := D) a b hab P (fun z => positivePart (u z)) hRepP
    G k hk zeroF zeroF (fun _ => (0 : ℝ)) (fun _ => (0 : ℝ))
    hzeroF hzeroF E hE hbalance
  have hPivAE :
      (fun τ => inner ℝ (k τ) (HsZero.toL2Domain s D (P.val.1 τ))) =ᵐ[
        volume.restrict I]
      (fun τ => inner ℝ (k τ) (positivePartL2 (h τ))) := by
    filter_upwards [hPdomain] with τ hτ
    exact congrArg (inner ℝ (k τ)) hτ
  have hPivInt' : Integrable
      (fun τ => inner ℝ (k τ) (positivePartL2 (h τ))) (volume.restrict I) :=
    hPivInt.congr hPivAE
  refine ⟨P, hRepP, hPdomain, hGint, hPivInt', ?_⟩
  intro r t har hrt htb
  have hresult := hbalanceAll r t har hrt htb
  have hresult' : positivePartPotential (h t) - positivePartPotential (h r) =
      (∫ τ in r..t, G τ (P.val.1 τ)) +
        (∫ τ in r..t, inner ℝ (k τ) (HsZero.toL2Domain s D (P.val.1 τ))) := by
    simpa only [E, zero_mul, integral_zero, add_zero, sub_zero] using hresult
  have hPivEq := orderedDualL1_intervalIntegral_congr hrt
    (hPivAE.filter_mono (ae_mono (Measure.restrict_mono
      (Ioo_subset_Ioo har htb) le_rfl)))
  exact hresult'.trans (congrArg
    (fun x : ℝ => (∫ τ in r..t, G τ (P.val.1 τ)) + x) hPivEq)

end MathLeanDirichletHeatKernelBounds.Internal.Variational

end
