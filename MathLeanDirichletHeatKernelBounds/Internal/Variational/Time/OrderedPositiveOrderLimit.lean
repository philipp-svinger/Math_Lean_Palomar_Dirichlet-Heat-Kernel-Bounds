/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.OrderedRegularizedOrder
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.EnergySourceFunctionals
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.MixedFunctionalConvergence

import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.MollificationInterior
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.EnergySourceConvergence

/-! Strict-interior limits of the physical ordered positive-part inequality
with actual dual, pivot, and independent mixed sources. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set Filter
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ContDiff ENNReal Interval RealInnerProductSpace InnerProductSpace Topology

/-- The actual ordered positive-part inequality has its strict-interior
source bound for two independent strict mixed sources, an L²-dual source, and
an integrable interior-pivot source. Each mixed functional is required to
represent its physical source on every spacetime representative. -/
theorem orderedTimeMollify_positivePart_parabolicEnergy_balance_le_limit_of_sources
    {d : ℕ} (hd : 0 < d) (s a b : ℝ) (hs0 : 0 < s) (hs1 : s < 1)
    (hab : a < b) (D : Set (Space d)) (hD : IsOpen D)
    (u : SpaceTime d → ℝ)
    (hu : AEStronglyMeasurable u
      ((volume : Measure (SpaceTime d)).restrict
        (Ioo a b ×ˢ (Set.univ : Set (Space d)))))
    (hL2 : MemLp u 2
      ((volume : Measure (SpaceTime d)).restrict (Ioo a b ×ˢ D)))
    (hEnergy : (∫⁻ τ in Ioo a b,
      fractionalEnergy s D univ (fun x => u (τ, x))) < (∞ : ℝ≥0∞))
    (hTail : (∫⁻ τ in Ioo a b,
      weightedTailNorm s (fun x => u (τ, x))) < (∞ : ℝ≥0∞))
    (hExterior : u ≤ᵐ[(volume : Measure (SpaceTime d)).restrict
      (Ioo a b ×ˢ Dᶜ)] 0)
    (h : ℝ → Lp ℝ 2 (volume.restrict D))
    (hcont : ContinuousOn h (Icc a b))
    (htrace : ∀ᵐ τ ∂(volume.restrict (Ioo a b)),
      (h τ : Space d → ℝ) =ᵐ[volume.restrict D] (fun x => u (τ, x))) :
    letI : NormedAddCommGroup (HsZero d s D) := inferInstance
    letI : InnerProductSpace ℝ (HsZero d s D) := inferInstance
    ∀ (_hmix : 2 * s < (d : ℝ))
      (q₁ r₁ q₂ r₂ : ℝ≥0∞)
      (_hq₁ : 1 ≤ q₁) (_hr₁ : 1 ≤ r₁)
      (_hq₂ : 1 ≤ q₂) (_hr₂ : 1 ≤ r₂)
      (_hgap₁ : 2 * s * invExponent q₁ + (d : ℝ) * invExponent r₁ < 2 * s)
      (_hgap₂ : 2 * s * invExponent q₂ + (d : ℝ) * invExponent r₂ < 2 * s)
      (R : ℝ) (_hR : 0 < R) (t₀ : ℝ) (x₀ : Space d)
      (_hDB : D ⊆ Metric.ball x₀ R)
      (_hIR : Ioo a b ⊆ Ioo (t₀ - R ^ (2 * s)) t₀)
      (f₁ f₂ : SpaceTime d → ℝ)
      (_hf₁ : AEStronglyMeasurable f₁ (volume.restrict (Ioo a b ×ˢ D)))
      (_hN₁ : mixedLpNorm q₁ r₁ (Ioo a b) D f₁ < (∞ : ℝ≥0∞))
      (_hf₂ : AEStronglyMeasurable f₂ (volume.restrict (Ioo a b ×ˢ D)))
      (_hN₂ : mixedLpNorm q₂ r₂ (Ioo a b) D f₂ < (∞ : ℝ≥0∞))
      (G : Lp (HsZero d s D →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b)))
      (k : ℝ → Lp ℝ 2 (volume.restrict D))
      (hk : Integrable k (volume.restrict (Ioo a b)))
      (F₁ F₂ : ParabolicEnergy d s D (Ioo a b) →L[ℝ] ℝ)
      (_hF₁ : ∀ (U : ParabolicEnergy d s D (Ioo a b))
        (w : SpaceTime d → ℝ), ParabolicEnergy.Represents U w →
          F₁ U = ∫ z in Ioo a b ×ˢ D, f₁ z * w z)
      (_hF₂ : ∀ (U : ParabolicEnergy d s D (Ioo a b))
        (w : SpaceTime d → ℝ), ParabolicEnergy.Represents U w →
          F₂ U = ∫ z in Ioo a b ×ˢ D, f₂ z * w z),
    let I : Set ℝ := Ioo a b
    let Q := parabolicEnergyInclusion d s D
    let Rdom := LpToLpRestrictCLM (Space d) ℝ ℝ
      (volume : Measure (Space d)) 2 D
    let dualF : ParabolicEnergy d s D I →L[ℝ] ℝ := energyDualFunctional Q I G
    let pivotF : ParabolicEnergy d s D I →L[ℝ] ℝ := energyL1Functional Q I Rdom k hk
    let totalF : ParabolicEnergy d s D I →L[ℝ] ℝ := dualF + pivotF + F₁ - F₂
    (∀ (η : ℝ → ℝ) (hη : ContDiff ℝ ∞ η)
      (hc : HasCompactSupport η), tsupport η ⊆ Ioo a b →
      (∀ x : ℝ, 0 ≤ η x) → ∀ v : HsZero d s D,
        (∀ᵐ x ∂(volume.restrict D),
          0 ≤ ((energyTriple hd s hs0 hs1 D hD).inclusion v : Space d → ℝ) x) →
        -(∫ τ in Ioo a b, deriv η τ *
          (energyTriple hd s hs0 hs1 D hD).pivot (h τ) v) ≤
        totalF (EnergyIntersection.smoothTensor Q I η hη.continuous hc v)) →
    ∃ U₀ : ParabolicEnergy d s D (Ioo a b),
      ParabolicEnergy.Represents U₀ (fun z => positivePart (u z)) ∧
      (∀ᵐ τ ∂volume.restrict (Ioo a b),
        HsZero.toL2Domain s D (U₀.val.1 τ) = positivePartL2 (h τ)) ∧
      ∀ r t, a < r → r ≤ t → t < b →
        positivePartPotential (h t) - positivePartPotential (h r) ≤
          totalF (EnergyIntersection.timeIndicator U₀ (Ioo r t) measurableSet_Ioo) := by
  intro hmix q₁ r₁ q₂ r₂ hq₁ hr₁ hq₂ hr₂ hgap₁ hgap₂
    R hR t₀ x₀ hDB hIR f₁ f₂ hf₁ hN₁ hf₂ hN₂ G k hk F₁ F₂ hF₁ hF₂
  dsimp only
  intro hweak
  let : NormedAddCommGroup (HsZero d s D) := inferInstance
  let : InnerProductSpace ℝ (HsZero d s D) := inferInstance
  let I : Set ℝ := Ioo a b
  let Q := parabolicEnergyInclusion d s D
  let Rdom := LpToLpRestrictCLM (Space d) ℝ ℝ
    (volume : Measure (Space d)) 2 D
  let dualF : ParabolicEnergy d s D I →L[ℝ] ℝ := energyDualFunctional Q I G
  let pivotF : ParabolicEnergy d s D I →L[ℝ] ℝ := energyL1Functional Q I Rdom k hk
  let totalF : ParabolicEnergy d s D I →L[ℝ] ℝ := dualF + pivotF + F₁ - F₂
  have hphysical := orderedTimeMollify_positivePart_parabolicEnergy_balance_le
    hd s a b hs0 hs1 hab D hD u hu hL2 hEnergy hTail hExterior h hcont htrace
    totalF hweak
  obtain ⟨U, U₀, M, hM, _, hRepU₀, hUnorm, _, _, hU₀domain,
      _, _, hfirst, hregularized⟩ := hphysical
  refine ⟨U₀, hRepU₀, hU₀domain, ?_⟩
  intro r t har hrt htb
  let S : Set ℝ := Ioo r t
  let V₀ : ParabolicEnergy d s D I :=
    EnergyIntersection.timeIndicator U₀ S measurableSet_Ioo
  let Vn : ℕ → ParabolicEnergy d s D I := fun n =>
    energyTimeMollifyCLM Q I measurableSet_Ioo (timeMollifyRadius n)
      (timeMollifyRadius_pos n)
      (EnergyIntersection.timeIndicator (U n) S measurableSet_Ioo)
  let avg : ℕ → ℝ → Lp ℝ 2 (volume.restrict D) := fun n τ =>
    timeMollify (timeMollifyRadius n) (timeMollifyRadius_pos n)
      ((Ioo a b).indicator h) τ
  have hregularized' := hregularized r t har hrt htb
  obtain ⟨N, hN⟩ := hregularized'
  have hdual := energyDualFunctional_timeIndicator_mollify_tendsto
    (Q := Q) measurableSet_Ioo G U U₀ S measurableSet_Ioo hfirst
  have hL1 := energyL1Functional_timeIndicator_mollify_tendsto
    (Q := Q) (R := Rdom) (a := a) (b := b) k hk U U₀ S measurableSet_Ioo
    M hM hUnorm hfirst
  have hmix₁ := mixedSource_functional_timeIndicator_mollify_tendsto
    ⟨hs0, hs1⟩ hmix q₁ r₁ hq₁ hr₁ hgap₁ R hR t₀ x₀ D hD.measurableSet hDB
    (Ioo a b) measurableSet_Ioo hIR f₁ hf₁ hN₁ F₁ hF₁ U U₀ M hM
    hUnorm hfirst S measurableSet_Ioo
  have hmix₂ := mixedSource_functional_timeIndicator_mollify_tendsto
    ⟨hs0, hs1⟩ hmix q₂ r₂ hq₂ hr₂ hgap₂ R hR t₀ x₀ D hD.measurableSet hDB
    (Ioo a b) measurableSet_Ioo hIR f₂ hf₂ hN₂ F₂ hF₂ U U₀ M hM
    hUnorm hfirst S measurableSet_Ioo
  have htotal : Tendsto (fun n => totalF (Vn n)) atTop (𝓝 (totalF V₀)) := by
    change Tendsto
      (fun n => energyDualFunctional Q I G (Vn n) +
        energyL1Functional Q I Rdom k hk (Vn n) + F₁ (Vn n) - F₂ (Vn n))
      atTop
      (𝓝 (energyDualFunctional Q I G V₀ +
        energyL1Functional Q I Rdom k hk V₀ + F₁ V₀ - F₂ V₀))
    exact ((hdual.add hL1).add hmix₁).sub hmix₂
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
  have heventual : ∀ᶠ n in atTop,
      positivePartPotential (avg n t) - positivePartPotential (avg n r) ≤
        totalF (Vn n) := by
    exact eventually_atTop.2 ⟨N, fun n hn => by
      simpa only [Vn, S, avg] using hN n hn⟩
  have hlimit := le_of_tendsto_of_tendsto hpotentialDifference htotal heventual
  simpa only [V₀, S] using hlimit

end MathLeanDirichletHeatKernelBounds.Internal.Variational

end
