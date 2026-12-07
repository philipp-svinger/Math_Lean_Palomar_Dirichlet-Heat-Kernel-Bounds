/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.OrderedPositiveOrderLimit
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.SourceEndpointOrder

import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.InteriorL1Pairing
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.PositivePartPotential
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.EnergySourceFunctionals
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.MixedSourceIntervalFunctional
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.TensorRepresentatives

/-! The physical ordered positive-part inequality with two actual strict mixed
sources, an L²-dual source, and an L¹ interior pivot source. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ContDiff ENNReal Interval InnerProductSpace

private theorem orderedPositiveOrderTesting_sourceFunctional {d : ℕ} {s : ℝ}
    (hs : 0 < s ∧ s < 1) (hd : 2 * s < (d : ℝ))
    (q r : ℝ≥0∞) (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hgap : 2 * s * invExponent q + (d : ℝ) * invExponent r < 2 * s)
    (R : ℝ) (hR : 0 < R) (t₀ : ℝ) (x₀ : Space d)
    (D : Set (Space d)) (hDB : D ⊆ Metric.ball x₀ R)
    (I : Set ℝ) (hI : MeasurableSet I)
    (hIR : I ⊆ Ioo (t₀ - R ^ (2 * s)) t₀)
    (f : SpaceTime d → ℝ)
    (hf : AEStronglyMeasurable f (volume.restrict (I ×ˢ D)))
    (hN : mixedLpNorm q r I D f < (∞ : ℝ≥0∞)) :
    ∃ F : ParabolicEnergy d s D I →L[ℝ] ℝ,
      ∀ (U : ParabolicEnergy d s D I) (w : SpaceTime d → ℝ),
        ParabolicEnergy.Represents U w →
        Integrable (fun z => f z * w z) (volume.restrict (I ×ˢ D)) ∧
          F U = ∫ z in I ×ˢ D, f z * w z := by
  obtain ⟨_, _, hCylinder⟩ := mixedSource_interval_energyFunctional_approximation
    hs hd q r hq hr hgap
  obtain ⟨F, Fₙ, _, _, hF, _, _⟩ :=
    hCylinder R hR t₀ x₀ D hDB I hI hIR f hf hN
  exact ⟨F, hF⟩

private theorem orderedPositiveOrderTesting_intervalIntegral_congr
    {r t : ℝ} (hrt : r ≤ t) {f g : ℝ → ℝ}
    (hfg : f =ᵐ[volume.restrict (Ioo r t)] g) :
    (∫ τ in r..t, f τ) = ∫ τ in r..t, g τ := by
  simp only [intervalIntegral.integral_of_le hrt, integral_Ioc_eq_integral_Ioo]
  exact integral_congr_ae hfg

/-- The physical ordered positive-part inequality on every closed subinterval.
The two mixed source functionals are constructed independently from their
actual space-time sources before the literal tensor inequality is converted to
the total energy functional. -/
theorem orderedTimeMollify_positivePart_physical_balance_le_all_endpoints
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
    (hmix : 2 * s < (d : ℝ))
    (q₁ r₁ q₂ r₂ : ℝ≥0∞)
    (hq₁ : 1 ≤ q₁) (hr₁ : 1 ≤ r₁)
    (hq₂ : 1 ≤ q₂) (hr₂ : 1 ≤ r₂)
    (hgap₁ : 2 * s * invExponent q₁ + (d : ℝ) * invExponent r₁ < 2 * s)
    (hgap₂ : 2 * s * invExponent q₂ + (d : ℝ) * invExponent r₂ < 2 * s)
    (R : ℝ) (hR : 0 < R) (t₀ : ℝ) (x₀ : Space d)
    (hDB : D ⊆ Metric.ball x₀ R)
    (hIR : Ioo a b ⊆ Ioo (t₀ - R ^ (2 * s)) t₀)
    (f₁ f₂ : SpaceTime d → ℝ)
    (hf₁ : AEStronglyMeasurable f₁ (volume.restrict (Ioo a b ×ˢ D)))
    (hN₁ : mixedLpNorm q₁ r₁ (Ioo a b) D f₁ < (∞ : ℝ≥0∞))
    (hf₂ : AEStronglyMeasurable f₂ (volume.restrict (Ioo a b ×ˢ D)))
    (hN₂ : mixedLpNorm q₂ r₂ (Ioo a b) D f₂ < (∞ : ℝ≥0∞))
    (G : Lp (HsZero d s D →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b)))
    (k : ℝ → Lp ℝ 2 (volume.restrict D))
    (hk : Integrable k (volume.restrict (Ioo a b)))
    (hweak : ∀ (η : ℝ → ℝ) (_hη : ContDiff ℝ ∞ η)
      (_hc : HasCompactSupport η), tsupport η ⊆ Ioo a b →
      (∀ x : ℝ, 0 ≤ η x) → ∀ v : HsZero d s D,
        (∀ᵐ x ∂(volume.restrict D),
          0 ≤ ((energyTriple hd s hs0 hs1 D hD).inclusion v : Space d → ℝ) x) →
        -(∫ τ in Ioo a b, deriv η τ *
          (energyTriple hd s hs0 hs1 D hD).pivot (h τ) v) ≤
        (∫ τ in Ioo a b, η τ * G τ v) +
          (∫ τ in Ioo a b, η τ * inner ℝ (k τ)
            (HsZero.toL2Domain s D v)) +
          (∫ τ in Ioo a b, η τ *
            ∫ x in D, f₁ (τ, x) * energyTestRep v x) -
          (∫ τ in Ioo a b, η τ *
            ∫ x in D, f₂ (τ, x) * energyTestRep v x)) :
    letI : NormedAddCommGroup (HsZero d s D) := inferInstance
    letI : InnerProductSpace ℝ (HsZero d s D) := inferInstance
    ∃ P : ParabolicEnergy d s D (Ioo a b),
      ParabolicEnergy.Represents P (fun z => positivePart (u z)) ∧
      (∀ᵐ τ ∂volume.restrict (Ioo a b),
        HsZero.toL2Domain s D (P.val.1 τ) = positivePartL2 (h τ)) ∧
      Integrable (fun τ => G τ (P.val.1 τ)) (volume.restrict (Ioo a b)) ∧
      Integrable (fun τ => inner ℝ (k τ) (positivePartL2 (h τ)))
        (volume.restrict (Ioo a b)) ∧
      Integrable (fun z => f₁ z * positivePart (u z))
        (volume.restrict (Ioo a b ×ˢ D)) ∧
      Integrable (fun z => f₂ z * positivePart (u z))
        (volume.restrict (Ioo a b ×ˢ D)) ∧
      ∀ r t, a ≤ r → r ≤ t → t ≤ b →
        positivePartPotential (h t) - positivePartPotential (h r) ≤
          (∫ τ in r..t, G τ (P.val.1 τ)) +
          (∫ τ in r..t, inner ℝ (k τ) (positivePartL2 (h τ))) +
          (∫ z in Ioo r t ×ˢ D, f₁ z * positivePart (u z)) -
          (∫ z in Ioo r t ×ˢ D, f₂ z * positivePart (u z)) := by
  let : NormedAddCommGroup (HsZero d s D) := inferInstance
  let : InnerProductSpace ℝ (HsZero d s D) := inferInstance
  let I : Set ℝ := Ioo a b
  let Q := parabolicEnergyInclusion d s D
  let Rdom := LpToLpRestrictCLM (Space d) ℝ ℝ
    (volume : Measure (Space d)) 2 D
  let F₁ : ParabolicEnergy d s D I →L[ℝ] ℝ :=
    Classical.choose (orderedPositiveOrderTesting_sourceFunctional
      ⟨hs0, hs1⟩ hmix q₁ r₁ hq₁ hr₁ hgap₁ R hR t₀ x₀ D hDB I
      measurableSet_Ioo hIR f₁ hf₁ hN₁)
  have hF₁ : ∀ (U : ParabolicEnergy d s D I) (w : SpaceTime d → ℝ),
      ParabolicEnergy.Represents U w →
      Integrable (fun z => f₁ z * w z) (volume.restrict (I ×ˢ D)) ∧
        F₁ U = ∫ z in I ×ˢ D, f₁ z * w z :=
    Classical.choose_spec (orderedPositiveOrderTesting_sourceFunctional
      ⟨hs0, hs1⟩ hmix q₁ r₁ hq₁ hr₁ hgap₁ R hR t₀ x₀ D hDB I
      measurableSet_Ioo hIR f₁ hf₁ hN₁)
  let F₂ : ParabolicEnergy d s D I →L[ℝ] ℝ :=
    Classical.choose (orderedPositiveOrderTesting_sourceFunctional
      ⟨hs0, hs1⟩ hmix q₂ r₂ hq₂ hr₂ hgap₂ R hR t₀ x₀ D hDB I
      measurableSet_Ioo hIR f₂ hf₂ hN₂)
  have hF₂ : ∀ (U : ParabolicEnergy d s D I) (w : SpaceTime d → ℝ),
      ParabolicEnergy.Represents U w →
      Integrable (fun z => f₂ z * w z) (volume.restrict (I ×ˢ D)) ∧
        F₂ U = ∫ z in I ×ˢ D, f₂ z * w z :=
    Classical.choose_spec (orderedPositiveOrderTesting_sourceFunctional
      ⟨hs0, hs1⟩ hmix q₂ r₂ hq₂ hr₂ hgap₂ R hR t₀ x₀ D hDB I
      measurableSet_Ioo hIR f₂ hf₂ hN₂)
  let dualF : ParabolicEnergy d s D I →L[ℝ] ℝ := energyDualFunctional Q I G
  let pivotF : ParabolicEnergy d s D I →L[ℝ] ℝ := energyL1Functional Q I Rdom k hk
  let totalF : ParabolicEnergy d s D I →L[ℝ] ℝ := dualF + pivotF + F₁ - F₂
  have hRdom (v : HsZero d s D) : Rdom (Q v) = HsZero.toL2Domain s D v := by
    have happly := congrArg (fun T : HsZero d s D →L[ℝ]
        Lp ℝ 2 (volume.restrict D) => T v)
      (parabolicEnergy_domainRestrictionCLM_comp d s D)
    simpa only [ContinuousLinearMap.comp_apply, HsZero.toL2DomainCLM_apply] using
      happly
  have hweakTotal : ∀ (η : ℝ → ℝ) (hη : ContDiff ℝ ∞ η)
      (hc : HasCompactSupport η), tsupport η ⊆ I →
      (∀ x : ℝ, 0 ≤ η x) → ∀ v : HsZero d s D,
        (∀ᵐ x ∂(volume.restrict D),
          0 ≤ ((energyTriple hd s hs0 hs1 D hD).inclusion v : Space d → ℝ) x) →
        -(∫ τ in I, deriv η τ *
          (energyTriple hd s hs0 hs1 D hD).pivot (h τ) v) ≤
          totalF (EnergyIntersection.smoothTensor Q I η hη.continuous hc v) := by
    intro η hη hc hηI hηnonneg v hv
    have hdual := energyDualFunctional_smoothTensor Q I G η hη.continuous hc v
    have hpivot := energyL1Functional_smoothTensor Q I Rdom k hk
      η hη.continuous hc v
    have hsource₁ := parabolicEnergy_smoothTensor_source_eq
      hD.measurableSet F₁ f₁ hF₁ v η hη.continuous hc
    have hsource₂ := parabolicEnergy_smoothTensor_source_eq
      hD.measurableSet F₂ f₂ hF₂ v η hη.continuous hc
    have htotalEq : totalF (EnergyIntersection.smoothTensor Q I η
        hη.continuous hc v) =
        (∫ τ in I, η τ * G τ v) +
          (∫ τ in I, η τ * inner ℝ (k τ) (HsZero.toL2Domain s D v)) +
          (∫ τ in I, η τ * ∫ x in D, f₁ (τ, x) * energyTestRep v x) -
          (∫ τ in I, η τ * ∫ x in D, f₂ (τ, x) * energyTestRep v x) := by
      have hpivotEq : (∫ τ in I, η τ * inner ℝ (k τ) (Rdom (Q v))) =
          ∫ τ in I, η τ * inner ℝ (k τ) (HsZero.toL2Domain s D v) :=
        integral_congr_ae (Filter.Eventually.of_forall fun τ =>
          congrArg (fun w => η τ * inner ℝ (k τ) w) (hRdom v))
      exact congrArg₂ (fun x y : ℝ => x - y)
        (congrArg₂ (fun x y : ℝ => x + y)
          (congrArg₂ (fun x y : ℝ => x + y) hdual (hpivot.trans hpivotEq))
          hsource₁) hsource₂
    calc
      _ ≤ (∫ τ in I, η τ * G τ v) +
            (∫ τ in I, η τ * inner ℝ (k τ) (HsZero.toL2Domain s D v)) +
            (∫ τ in I, η τ * ∫ x in D, f₁ (τ, x) * energyTestRep v x) -
            (∫ τ in I, η τ * ∫ x in D, f₂ (τ, x) * energyTestRep v x) :=
        hweak η hη hc hηI hηnonneg v hv
      _ = totalF (EnergyIntersection.smoothTensor Q I η hη.continuous hc v) :=
        htotalEq.symm
  obtain ⟨P, hPRep, hPdomain, hstrict⟩ :=
    orderedTimeMollify_positivePart_parabolicEnergy_balance_le_limit_of_sources
      hd s a b hs0 hs1 hab D hD u hu hL2 hEnergy hTail hExterior h hcont htrace
      hmix q₁ r₁ q₂ r₂ hq₁ hr₁ hq₂ hr₂ hgap₁ hgap₂ R hR t₀ x₀ hDB hIR
      f₁ f₂ hf₁ hN₁ hf₂ hN₂ G k hk F₁ F₂
      (fun U w hw => (hF₁ U w hw).2) (fun U w hw => (hF₂ U w hw).2) hweakTotal
  let E : ℝ → ℝ := fun τ => positivePartPotential (h τ)
  have hE : ContinuousOn E (Icc a b) := by
    dsimp [E]
    exact contDiff_positivePartPotential.continuous.continuousOn.comp hcont
      (fun _ _ => Set.mem_univ _)
  have hendpoint := parabolicEnergy_sourceEndpointOrder a b hab P
    (fun z => positivePart (u z)) hPRep G k hk F₁ F₂ f₁ f₂ hF₁ hF₂ E hE hstrict
  have hGint := hendpoint.1
  have hPivInt := hendpoint.2.1
  have hF₁int := hendpoint.2.2.1
  have hF₂int := hendpoint.2.2.2.1
  have hbalance := hendpoint.2.2.2.2
  have hPivAE :
      (fun τ => inner ℝ (k τ) (HsZero.toL2Domain s D (P.val.1 τ))) =ᵐ[
        volume.restrict I]
      (fun τ => inner ℝ (k τ) (positivePartL2 (h τ))) := by
    filter_upwards [hPdomain] with τ hτ
    exact congrArg (inner ℝ (k τ)) hτ
  have hPivInt' : Integrable
      (fun τ => inner ℝ (k τ) (positivePartL2 (h τ))) (volume.restrict I) :=
    hPivInt.congr hPivAE
  have hPivIntegral (r t : ℝ) (har : a ≤ r) (hrt : r ≤ t) (htb : t ≤ b) :
      (∫ τ in r..t, inner ℝ (k τ) (HsZero.toL2Domain s D (P.val.1 τ))) =
        ∫ τ in r..t, inner ℝ (k τ) (positivePartL2 (h τ)) := by
    have hsub : Ioo r t ⊆ I := by
      intro τ hτ
      exact ⟨lt_of_le_of_lt har hτ.1, lt_of_lt_of_le hτ.2 htb⟩
    exact orderedPositiveOrderTesting_intervalIntegral_congr hrt
      (ae_restrict_of_ae_restrict_of_subset hsub hPivAE)
  refine ⟨P, hPRep, hPdomain, hGint, hPivInt', hF₁int, hF₂int, ?_⟩
  intro r t har hrt htb
  have hinterval := hPivIntegral r t har hrt htb
  calc
    positivePartPotential (h t) - positivePartPotential (h r) = E t - E r := rfl
    _ ≤ (∫ τ in r..t, G τ (P.val.1 τ)) +
          (∫ τ in r..t,
            inner ℝ (k τ) (HsZero.toL2Domain s D (P.val.1 τ))) +
          (∫ z in Ioo r t ×ˢ D, f₁ z * positivePart (u z)) -
          (∫ z in Ioo r t ×ˢ D, f₂ z * positivePart (u z)) :=
      hbalance r t har hrt htb
    _ = (∫ τ in r..t, G τ (P.val.1 τ)) +
          (∫ τ in r..t, inner ℝ (k τ) (positivePartL2 (h τ))) +
          (∫ z in Ioo r t ×ˢ D, f₁ z * positivePart (u z)) -
          (∫ z in Ioo r t ×ˢ D, f₂ z * positivePart (u z)) := by
      exact congrArg (fun x : ℝ => (∫ τ in r..t, G τ (P.val.1 τ)) + x +
        (∫ z in Ioo r t ×ˢ D, f₁ z * positivePart (u z)) -
        (∫ z in Ioo r t ×ˢ D, f₂ z * positivePart (u z))) hinterval

end MathLeanDirichletHeatKernelBounds.Internal.Variational

end
