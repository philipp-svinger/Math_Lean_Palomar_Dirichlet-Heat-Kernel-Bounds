/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.OrderedPositiveTesting
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.OrderedLevelData

/-! The physical ordered level-positive test, obtained from the actual
positive-part source balance after subtracting a nonnegative constant level. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ContDiff ENNReal Interval InnerProductSpace

private theorem orderedLevelTesting_intervalIntegral_congr
    {r t : ℝ} (hrt : r ≤ t) {f g : ℝ → ℝ}
    (hfg : f =ᵐ[volume.restrict (Ioo r t)] g) :
    (∫ τ in r..t, f τ) = ∫ τ in r..t, g τ := by
  simp only [intervalIntegral.integral_of_le hrt, integral_Ioc_eq_integral_Ioo]
  exact integral_congr_ae hfg

/-- The physical ordered level-positive balance on every closed subinterval.
The original tensor weak law is used literally; subtracting the level changes
only the trace paired with the time derivative. -/
theorem orderedTimeMollify_levelPositivePart_physical_balance_all_endpoints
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
    (κ : ℝ) (hκ : 0 ≤ κ)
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
      ∀ v : HsZero d s D,
        -(∫ τ in Ioo a b, deriv η τ *
          (energyTriple hd s hs0 hs1 D hD).pivot (h τ) v) =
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
      ParabolicEnergy.Represents P (fun z => levelPositivePart κ (u z)) ∧
      (∀ᵐ τ ∂volume.restrict (Ioo a b),
        HsZero.toL2Domain s D (P.val.1 τ) = levelPositivePartL2 hκ (h τ)) ∧
      Integrable (fun τ => G τ (P.val.1 τ)) (volume.restrict (Ioo a b)) ∧
      Integrable (fun τ => inner ℝ (k τ) (levelPositivePartL2 hκ (h τ)))
        (volume.restrict (Ioo a b)) ∧
      Integrable (fun z => f₁ z * levelPositivePart κ (u z))
        (volume.restrict (Ioo a b ×ˢ D)) ∧
      Integrable (fun z => f₂ z * levelPositivePart κ (u z))
        (volume.restrict (Ioo a b ×ˢ D)) ∧
      ∀ r t, a ≤ r → r ≤ t → t ≤ b →
        levelPositivePartPotential hκ (h t) - levelPositivePartPotential hκ (h r) =
          (∫ τ in r..t, G τ (P.val.1 τ)) +
          (∫ τ in r..t, inner ℝ (k τ) (levelPositivePartL2 hκ (h τ))) +
          (∫ z in Ioo r t ×ˢ D, f₁ z * levelPositivePart κ (u z)) -
          (∫ z in Ioo r t ×ˢ D, f₂ z * levelPositivePart κ (u z)) := by
  let : NormedAddCommGroup (HsZero d s D) := inferInstance
  let : InnerProductSpace ℝ (HsZero d s D) := inferInstance
  let I : Set ℝ := Ioo a b
  let hDbounded : Bornology.IsBounded D := Metric.isBounded_ball.subset hDB
  have hShiftData := orderedLevelShift_physicalData hd hs0 D hDbounded u hu hL2
    hEnergy hTail hExterior κ hκ
  have hShiftMeas := hShiftData.1
  have hShiftL2 := hShiftData.2.1
  have hShiftEnergy := hShiftData.2.2.1
  have hShiftTail := hShiftData.2.2.2.1
  have hShiftExterior := hShiftData.2.2.2.2
  have hTraceData := orderedLevelShift_trace (u := u) hd hs0 hs1 hab D hD
    hDbounded κ hκ h hcont htrace
  let hShiftTrace := Classical.choose hTraceData
  have hTraceFacts := Classical.choose_spec hTraceData
  have hShiftTraceCont : ContinuousOn hShiftTrace (Icc a b) := hTraceFacts.2.1
  have hShiftTraceAE : ∀ᵐ τ ∂(volume.restrict (Ioo a b)),
      (hShiftTrace τ : Space d → ℝ) =ᵐ[volume.restrict D]
        (fun x => u (τ, x) - κ) := hTraceFacts.2.2.1
  have hTracePositive (τ : ℝ) :
      positivePartL2 (hShiftTrace τ) = levelPositivePartL2 hκ (h τ) :=
    hTraceFacts.2.2.2.1 τ
  have hTracePotential (τ : ℝ) :
      positivePartPotential (hShiftTrace τ) = levelPositivePartPotential hκ (h τ) :=
    hTraceFacts.2.2.2.2.1 τ
  have hTraceDerivative := hTraceFacts.2.2.2.2.2
  have hweakShift : ∀ (η : ℝ → ℝ) (hη : ContDiff ℝ ∞ η)
      (hc : HasCompactSupport η), tsupport η ⊆ I →
      ∀ v : HsZero d s D,
        -(∫ τ in I, deriv η τ *
          (energyTriple hd s hs0 hs1 D hD).pivot (hShiftTrace τ) v) =
        (∫ τ in I, η τ * G τ v) +
          (∫ τ in I, η τ * inner ℝ (k τ) (HsZero.toL2Domain s D v)) +
          (∫ τ in I, η τ *
            ∫ x in D, f₁ (τ, x) * energyTestRep v x) -
          (∫ τ in I, η τ *
            ∫ x in D, f₂ (τ, x) * energyTestRep v x) := by
    intro η hη hc hηI v
    calc
      _ = -(∫ τ in I, deriv η τ *
          (energyTriple hd s hs0 hs1 D hD).pivot (h τ) v) :=
        hTraceDerivative η hη (by simpa only [I] using hηI) v
      _ = (∫ τ in I, η τ * G τ v) +
          (∫ τ in I, η τ * inner ℝ (k τ) (HsZero.toL2Domain s D v)) +
          (∫ τ in I, η τ *
            ∫ x in D, f₁ (τ, x) * energyTestRep v x) -
          (∫ τ in I, η τ *
            ∫ x in D, f₂ (τ, x) * energyTestRep v x) := by
        exact hweak η hη hc (by simpa only [I] using hηI) v
  have hsource := orderedTimeMollify_positivePart_physical_balance_all_endpoints
    hd s a b hs0 hs1 hab D hD (fun z => u z - κ) hShiftMeas hShiftL2
    hShiftEnergy hShiftTail hShiftExterior hShiftTrace hShiftTraceCont hShiftTraceAE
    hmix q₁ r₁ q₂ r₂ hq₁ hr₁ hq₂ hr₂ hgap₁ hgap₂ R hR t₀ x₀ hDB hIR
    f₁ f₂ hf₁ hN₁ hf₂ hN₂ G k hk hweakShift
  let P : ParabolicEnergy d s D I := Classical.choose hsource
  have hsourceFacts := Classical.choose_spec hsource
  have hPRep : ParabolicEnergy.Represents P
      (fun z => levelPositivePart κ (u z)) := by
    change ParabolicEnergy.Represents P (fun z => positivePart (u z - κ))
    exact hsourceFacts.1
  have hPdomain : ∀ᵐ τ ∂(volume.restrict I),
      HsZero.toL2Domain s D (P.val.1 τ) = levelPositivePartL2 hκ (h τ) := by
    filter_upwards [hsourceFacts.2.1] with τ hτ
    exact hτ.trans (hTracePositive τ)
  have hGIntegrable := hsourceFacts.2.2.1
  have hPivotSourceIntegrable := hsourceFacts.2.2.2.1
  have hPivotAE :
      (fun τ => inner ℝ (k τ) (positivePartL2 (hShiftTrace τ))) =ᵐ[
        volume.restrict I]
      (fun τ => inner ℝ (k τ) (levelPositivePartL2 hκ (h τ))) := by
    exact Filter.Eventually.of_forall fun τ =>
      congrArg (fun w => inner ℝ (k τ) w) (hTracePositive τ)
  have hPivotIntegrable :
      Integrable (fun τ => inner ℝ (k τ) (levelPositivePartL2 hκ (h τ)))
        (volume.restrict I) := hPivotSourceIntegrable.congr hPivotAE
  have hF₁Integrable : Integrable
      (fun z => f₁ z * levelPositivePart κ (u z))
      (volume.restrict (I ×ˢ D)) := by
    change Integrable (fun z => f₁ z * positivePart (u z - κ)) _
    exact hsourceFacts.2.2.2.2.1
  have hF₂Integrable : Integrable
      (fun z => f₂ z * levelPositivePart κ (u z))
      (volume.restrict (I ×ˢ D)) := by
    change Integrable (fun z => f₂ z * positivePart (u z - κ)) _
    exact hsourceFacts.2.2.2.2.2.1
  have hsourceBalance := hsourceFacts.2.2.2.2.2.2
  refine ⟨P, hPRep, hPdomain, hGIntegrable, hPivotIntegrable,
    hF₁Integrable, hF₂Integrable, ?_⟩
  intro r t har hrt htb
  have hPivotInterval :
      (∫ τ in r..t, inner ℝ (k τ) (positivePartL2 (hShiftTrace τ))) =
        ∫ τ in r..t, inner ℝ (k τ) (levelPositivePartL2 hκ (h τ)) :=
    orderedLevelTesting_intervalIntegral_congr hrt
      (Filter.Eventually.of_forall fun τ =>
        congrArg (fun w => inner ℝ (k τ) w) (hTracePositive τ))
  have hPotentialDifference :
      levelPositivePartPotential hκ (h t) - levelPositivePartPotential hκ (h r) =
        positivePartPotential (hShiftTrace t) - positivePartPotential (hShiftTrace r) :=
    congrArg₂ (fun x y : ℝ => x - y)
      (hTracePotential t).symm (hTracePotential r).symm
  calc
    _ = positivePartPotential (hShiftTrace t) -
        positivePartPotential (hShiftTrace r) := hPotentialDifference
    _ = (∫ τ in r..t, G τ (P.val.1 τ)) +
          (∫ τ in r..t, inner ℝ (k τ) (positivePartL2 (hShiftTrace τ))) +
          (∫ z in Ioo r t ×ˢ D, f₁ z * positivePart (u z - κ)) -
          (∫ z in Ioo r t ×ˢ D, f₂ z * positivePart (u z - κ)) :=
      hsourceBalance r t har hrt htb
    _ = (∫ τ in r..t, G τ (P.val.1 τ)) +
          (∫ τ in r..t, inner ℝ (k τ) (levelPositivePartL2 hκ (h τ))) +
          (∫ z in Ioo r t ×ˢ D, f₁ z * levelPositivePart κ (u z)) -
          (∫ z in Ioo r t ×ˢ D, f₂ z * levelPositivePart κ (u z)) := by
      exact congrArg (fun x : ℝ => (∫ τ in r..t, G τ (P.val.1 τ)) + x +
        (∫ z in Ioo r t ×ˢ D, f₁ z * positivePart (u z - κ)) -
        (∫ z in Ioo r t ×ˢ D, f₂ z * positivePart (u z - κ))) hPivotInterval

end MathLeanDirichletHeatKernelBounds.Internal.Variational

end
