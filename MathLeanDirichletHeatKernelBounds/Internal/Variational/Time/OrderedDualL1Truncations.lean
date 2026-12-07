/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.OrderedDualL1Testing
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.OrderedLevelData

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! Ordered negative-part and nonnegative-level balances for the physical
L²-dual plus L¹-interior-pivot source class. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ContDiff ENNReal Interval InnerProductSpace

private theorem orderedDualL1Truncations_negated_weak
    {a b c p q r : ℝ} (h : -a = b + c) (hp : p = -b) (hq : q = -c)
    (hr : r = -a) : -r = p + q := by
  rw [hp, hq, hr]
  linarith only [h]

private theorem orderedDualL1Truncations_intervalIntegral_congr
    {r t : ℝ} (hrt : r ≤ t) {f g : ℝ → ℝ}
    (hfg : f =ᵐ[volume.restrict (Ioo r t)] g) :
    (∫ τ in r..t, f τ) = ∫ τ in r..t, g τ := by
  simp only [intervalIntegral.integral_of_le hrt, integral_Ioc_eq_integral_Ioo]
  exact integral_congr_ae hfg

private theorem orderedDualL1Truncations_intervalIntegral_congr_of_forall
    {r t : ℝ} {f g : ℝ → ℝ}
    (hfg : ∀ τ, f τ = g τ) :
    (∫ τ in r..t, f τ) = ∫ τ in r..t, g τ := by
  apply intervalIntegral.integral_congr
  intro τ _
  exact hfg τ

/-- The ordered negative-part balance for the actual L²-dual and L¹ interior
pivot sources. It is obtained by applying the positive-source balance to the
literally negated physical solution and source data. -/
theorem orderedTimeMollify_negativePart_dualL1_balance_all_endpoints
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
    (hExterior : 0 ≤ᵐ[(volume : Measure (SpaceTime d)).restrict
      (Ioo a b ×ˢ Dᶜ)] u)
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
      ParabolicEnergy.Represents P (fun z => negativePart (u z)) ∧
      (∀ᵐ τ ∂volume.restrict (Ioo a b),
        HsZero.toL2Domain s D (P.val.1 τ) = Lp.negPart (h τ)) ∧
      Integrable (fun τ => G τ (P.val.1 τ)) (volume.restrict (Ioo a b)) ∧
      Integrable (fun τ => inner ℝ (k τ) (Lp.negPart (h τ)))
        (volume.restrict (Ioo a b)) ∧
      ∀ r t, a ≤ r → r ≤ t → t ≤ b →
        negativePartPotential (h t) - negativePartPotential (h r) =
          -(∫ τ in r..t, G τ (P.val.1 τ)) -
          (∫ τ in r..t, inner ℝ (k τ) (Lp.negPart (h τ))) := by
  let : NormedAddCommGroup (HsZero d s D) := inferInstance
  let : InnerProductSpace ℝ (HsZero d s D) := inferInstance
  let I : Set ℝ := Ioo a b
  let T := energyTriple hd s hs0 hs1 D hD
  let uNeg : SpaceTime d → ℝ := fun z => -u z
  let hNeg : ℝ → Lp ℝ 2 (volume.restrict D) := fun τ => -h τ
  let GNeg : Lp (HsZero d s D →L[ℝ] ℝ) 2 (volume.restrict I) := -G
  let kNeg : ℝ → Lp ℝ 2 (volume.restrict D) := fun τ => -k τ
  have huNeg : AEStronglyMeasurable uNeg
      ((volume : Measure (SpaceTime d)).restrict
        (Ioo a b ×ˢ (Set.univ : Set (Space d)))) := by
    simpa only [uNeg, Pi.neg_def] using hu.neg
  have hL2Neg : MemLp uNeg 2
      ((volume : Measure (SpaceTime d)).restrict (Ioo a b ×ˢ D)) := by
    simpa only [uNeg, Pi.neg_def] using hL2.neg
  have hEnergyNeg : (∫⁻ τ in Ioo a b,
      fractionalEnergy s D univ (fun x => uNeg (τ, x))) < (∞ : ℝ≥0∞) := by
    have heq (τ : ℝ) : fractionalEnergy s D univ (fun x => uNeg (τ, x)) =
        fractionalEnergy s D univ (fun x => u (τ, x)) := by
      simpa only [uNeg, neg_one_mul, neg_one_sq, ENNReal.ofReal_one, one_mul]
        using fractionalEnergy_smul s (-1) D univ (fun x => u (τ, x))
    exact (lintegral_congr (fun τ => heq τ)).trans_lt hEnergy
  have hTailNeg : (∫⁻ τ in Ioo a b,
      weightedTailNorm s (fun x => uNeg (τ, x))) < (∞ : ℝ≥0∞) := by
    have heq (τ : ℝ) : weightedTailNorm s (fun x => uNeg (τ, x)) =
        weightedTailNorm s (fun x => u (τ, x)) := by
      simpa only [uNeg, neg_one_mul, abs_neg, abs_one, ENNReal.ofReal_one, one_mul]
        using weightedTailNorm_smul s (-1) (fun x => u (τ, x))
    exact (lintegral_congr (fun τ => heq τ)).trans_lt hTail
  have hExteriorNeg : uNeg ≤ᵐ[(volume : Measure (SpaceTime d)).restrict
      (Ioo a b ×ˢ Dᶜ)] 0 := by
    filter_upwards [hExterior] with z hz
    exact neg_nonpos.mpr hz
  have hcontNeg : ContinuousOn hNeg (Icc a b) := by
    simpa only [hNeg, Pi.neg_def] using hcont.neg
  have htraceNeg : ∀ᵐ τ ∂(volume.restrict (Ioo a b)),
      (hNeg τ : Space d → ℝ) =ᵐ[volume.restrict D]
        (fun x => uNeg (τ, x)) := by
    filter_upwards [htrace] with τ hτ
    have hcoe : (hNeg τ : Space d → ℝ) =ᵐ[volume.restrict D]
        (fun x => -(h τ : Space d → ℝ) x) := by
      simpa only [hNeg, Pi.neg_def] using Lp.coeFn_neg (h τ)
    have hτneg : (fun x => -(h τ : Space d → ℝ) x) =ᵐ[volume.restrict D]
        (fun x => -u (τ, x)) := by
      filter_upwards [hτ] with x hx
      exact congrArg Neg.neg hx
    exact hcoe.trans hτneg
  have hkNeg : Integrable kNeg (volume.restrict I) := by
    simpa only [kNeg, Pi.neg_def] using hk.neg
  have hweakNeg : ∀ (η : ℝ → ℝ) (hη : ContDiff ℝ ∞ η)
      (hc : HasCompactSupport η), tsupport η ⊆ I →
      ∀ v : HsZero d s D,
        -(∫ τ in I, deriv η τ * T.pivot (hNeg τ) v) =
          (∫ τ in I, η τ * GNeg τ v) +
            (∫ τ in I, η τ * inner ℝ (kNeg τ)
              (HsZero.toL2Domain s D v)) := by
    intro η hη hc hηI v
    have hOriginal := hweak η hη hc (by simpa only [I] using hηI) v
    have hGterm : (∫ τ in I, η τ * GNeg τ v) =
        -(∫ τ in I, η τ * G τ v) := by
      have hGae : (fun τ => GNeg τ v) =ᵐ[volume.restrict I]
          (fun τ => -(G τ v)) := by
        filter_upwards [Lp.coeFn_neg G] with τ hτ
        exact congrArg (fun L : HsZero d s D →L[ℝ] ℝ => L v) hτ
      calc
        _ = ∫ τ in I, -(η τ * G τ v) := by
          apply integral_congr_ae
          filter_upwards [hGae] with τ hτ
          exact (congrArg (fun x : ℝ => η τ * x) hτ).trans (mul_neg _ _)
        _ = -(∫ τ in I, η τ * G τ v) := integral_neg _
    have hKterm : (∫ τ in I, η τ * inner ℝ (kNeg τ)
        (HsZero.toL2Domain s D v)) =
          -(∫ τ in I, η τ * inner ℝ (k τ)
            (HsZero.toL2Domain s D v)) := by
      calc
        _ = ∫ τ in I, -(η τ * inner ℝ (k τ)
            (HsZero.toL2Domain s D v)) := by
          apply integral_congr_ae
          filter_upwards with τ
          simp only [kNeg, inner_neg_left, mul_neg]
        _ = -(∫ τ in I, η τ * inner ℝ (k τ)
            (HsZero.toL2Domain s D v)) := integral_neg _
    have hPivotTime : (∫ τ in I, deriv η τ * T.pivot (hNeg τ) v) =
        -(∫ τ in I, deriv η τ * T.pivot (h τ) v) := by
      calc
        _ = ∫ τ in I, -(deriv η τ * T.pivot (h τ) v) := by
          apply integral_congr_ae
          filter_upwards with τ
          simp only [hNeg, ← T.pivotCLM_apply, map_neg,
            _root_.neg_apply, mul_neg]
        _ = -(∫ τ in I, deriv η τ * T.pivot (h τ) v) := integral_neg _
    exact orderedDualL1Truncations_negated_weak
      hOriginal hGterm hKterm hPivotTime
  have hpositive := orderedTimeMollify_positivePart_dualL1_balance_all_endpoints
    hd s a b hs0 hs1 hab D hD uNeg huNeg hL2Neg hEnergyNeg hTailNeg
    hExteriorNeg hNeg hcontNeg htraceNeg GNeg kNeg hkNeg hweakNeg
  let P : ParabolicEnergy d s D I := Classical.choose hpositive
  have hpositiveFacts := Classical.choose_spec hpositive
  have hPRep : ParabolicEnergy.Represents P (fun z => negativePart (u z)) :=
    hpositiveFacts.1
  have hPdomain : ∀ᵐ τ ∂volume.restrict I,
      HsZero.toL2Domain s D (P.val.1 τ) = Lp.negPart (h τ) :=
    hpositiveFacts.2.1
  have hGpos := hpositiveFacts.2.2.1
  have hPivPos := hpositiveFacts.2.2.2.1
  have hbalancePos := hpositiveFacts.2.2.2.2
  have hGae : (fun τ => GNeg τ (P.val.1 τ)) =ᵐ[volume.restrict I]
      (fun τ => -(G τ (P.val.1 τ))) := by
    filter_upwards [Lp.coeFn_neg G] with τ hτ
    exact congrArg (fun L : HsZero d s D →L[ℝ] ℝ => L (P.val.1 τ)) hτ
  have hGint : Integrable (fun τ => G τ (P.val.1 τ)) (volume.restrict I) :=
    integrable_neg_iff.mp (hGpos.congr hGae)
  have hPivIntegrand (τ : ℝ) :
      inner ℝ (kNeg τ) (positivePartL2 (hNeg τ)) =
        -(inner ℝ (k τ) (Lp.negPart (h τ))) := by
    simp only [kNeg, hNeg, positivePartL2, Lp.negPart, inner_neg_left]
  have hPivint : Integrable
      (fun τ => inner ℝ (k τ) (Lp.negPart (h τ))) (volume.restrict I) :=
    integrable_neg_iff.mp
      (hPivPos.congr (Filter.Eventually.of_forall hPivIntegrand))
  have hGinterval (r t : ℝ) (har : a ≤ r) (hrt : r ≤ t) (htb : t ≤ b) :
      (∫ τ in r..t, GNeg τ (P.val.1 τ)) =
        -(∫ τ in r..t, G τ (P.val.1 τ)) := by
    have hsub : Ioo r t ⊆ I := by
      intro τ hτ
      exact ⟨lt_of_le_of_lt har hτ.1, hτ.2.trans_le htb⟩
    exact (orderedDualL1Truncations_intervalIntegral_congr hrt
      (ae_restrict_of_ae_restrict_of_subset hsub hGae)).trans
        intervalIntegral.integral_neg
  refine ⟨P, hPRep, hPdomain, hGint, hPivint, ?_⟩
  intro r t har hrt htb
  have hGinterval' := hGinterval r t har hrt htb
  have hPivinterval :
      (∫ τ in r..t, inner ℝ (kNeg τ) (positivePartL2 (hNeg τ))) =
        -(∫ τ in r..t, inner ℝ (k τ) (Lp.negPart (h τ))) := by
    calc
      _ = ∫ τ in r..t, -(inner ℝ (k τ) (Lp.negPart (h τ))) :=
        orderedDualL1Truncations_intervalIntegral_congr_of_forall hPivIntegrand
      _ = -(∫ τ in r..t, inner ℝ (k τ) (Lp.negPart (h τ))) :=
        intervalIntegral.integral_neg
  have hbalanceNegForms :
      positivePartPotential (hNeg t) - positivePartPotential (hNeg r) =
        (∫ τ in r..t, GNeg τ (P.val.1 τ)) +
          (∫ τ in r..t, inner ℝ (kNeg τ) (positivePartL2 (hNeg τ))) :=
    hbalancePos r t har hrt htb
  calc
    negativePartPotential (h t) - negativePartPotential (h r) =
        positivePartPotential (hNeg t) - positivePartPotential (hNeg r) := rfl
    _ = (∫ τ in r..t, GNeg τ (P.val.1 τ)) +
          (∫ τ in r..t, inner ℝ (kNeg τ) (positivePartL2 (hNeg τ))) :=
      hbalanceNegForms
    _ = -(∫ τ in r..t, G τ (P.val.1 τ)) -
          (∫ τ in r..t, inner ℝ (k τ) (Lp.negPart (h τ))) := by
      exact (congrArg₂ (fun x y : ℝ => x + y) hGinterval' hPivinterval).trans
        (sub_eq_add_neg _ _).symm

/-- The ordered positive-part balance above a nonnegative level, obtained by
subtracting that constant only in the bounded-domain interior `L²` space. -/
theorem orderedTimeMollify_levelPositivePart_dualL1_balance_all_endpoints
    {d : ℕ} (hd : 0 < d) (s a b : ℝ) (hs0 : 0 < s) (hs1 : s < 1)
    (hab : a < b) (D : Set (Space d)) (hD : IsOpen D)
    (hDbounded : Bornology.IsBounded D)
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
      ParabolicEnergy.Represents P (fun z => levelPositivePart κ (u z)) ∧
      (∀ᵐ τ ∂volume.restrict (Ioo a b),
        HsZero.toL2Domain s D (P.val.1 τ) = levelPositivePartL2 hκ (h τ)) ∧
      Integrable (fun τ => G τ (P.val.1 τ)) (volume.restrict (Ioo a b)) ∧
      Integrable (fun τ => inner ℝ (k τ) (levelPositivePartL2 hκ (h τ)))
        (volume.restrict (Ioo a b)) ∧
      ∀ r t, a ≤ r → r ≤ t → t ≤ b →
        levelPositivePartPotential hκ (h t) - levelPositivePartPotential hκ (h r) =
          (∫ τ in r..t, G τ (P.val.1 τ)) +
          (∫ τ in r..t, inner ℝ (k τ) (levelPositivePartL2 hκ (h τ))) := by
  let : NormedAddCommGroup (HsZero d s D) := inferInstance
  let : InnerProductSpace ℝ (HsZero d s D) := inferInstance
  let I : Set ℝ := Ioo a b
  have hShiftData := orderedLevelShift_physicalData hd hs0 D hDbounded u hu hL2
    hEnergy hTail hExterior κ hκ
  have hShiftMeas := hShiftData.1
  have hShiftL2 := hShiftData.2.1
  have hShiftEnergy := hShiftData.2.2.1
  have hShiftTail := hShiftData.2.2.2.1
  have hShiftExterior := hShiftData.2.2.2.2
  have hTraceData := orderedLevelShift_trace (u := u) hd hs0 hs1 hab D hD
    hDbounded κ hκ h hcont htrace
  let hShiftTrace : ℝ → Lp ℝ 2 (volume.restrict D) := Classical.choose hTraceData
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
          (∫ τ in I, η τ * inner ℝ (k τ) (HsZero.toL2Domain s D v)) := by
    intro η hη hc hηI v
    calc
      _ = -(∫ τ in I, deriv η τ *
          (energyTriple hd s hs0 hs1 D hD).pivot (h τ) v) :=
        hTraceDerivative η hη (by simpa only [I] using hηI) v
      _ = (∫ τ in I, η τ * G τ v) +
          (∫ τ in I, η τ * inner ℝ (k τ) (HsZero.toL2Domain s D v)) := by
        exact hweak η hη hc (by simpa only [I] using hηI) v
  have hsource := orderedTimeMollify_positivePart_dualL1_balance_all_endpoints
    hd s a b hs0 hs1 hab D hD (fun z => u z - κ) hShiftMeas hShiftL2
    hShiftEnergy hShiftTail hShiftExterior hShiftTrace hShiftTraceCont hShiftTraceAE
    G k hk hweakShift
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
  have hsourceBalance := hsourceFacts.2.2.2.2
  refine ⟨P, hPRep, hPdomain, hGIntegrable, hPivotIntegrable, ?_⟩
  intro r t har hrt htb
  have hPivotInterval :
      (∫ τ in r..t, inner ℝ (k τ) (positivePartL2 (hShiftTrace τ))) =
        ∫ τ in r..t, inner ℝ (k τ) (levelPositivePartL2 hκ (h τ)) :=
    orderedDualL1Truncations_intervalIntegral_congr_of_forall fun τ =>
      congrArg (fun w => inner ℝ (k τ) w) (hTracePositive τ)
  have hPotentialDifference :
      levelPositivePartPotential hκ (h t) - levelPositivePartPotential hκ (h r) =
        positivePartPotential (hShiftTrace t) -
          positivePartPotential (hShiftTrace r) :=
    congrArg₂ (fun x y : ℝ => x - y)
      (hTracePotential t).symm (hTracePotential r).symm
  calc
    _ = positivePartPotential (hShiftTrace t) -
        positivePartPotential (hShiftTrace r) := hPotentialDifference
    _ = (∫ τ in r..t, G τ (P.val.1 τ)) +
          (∫ τ in r..t, inner ℝ (k τ) (positivePartL2 (hShiftTrace τ))) :=
      hsourceBalance r t har hrt htb
    _ = (∫ τ in r..t, G τ (P.val.1 τ)) +
          (∫ τ in r..t, inner ℝ (k τ) (levelPositivePartL2 hκ (h τ))) := by
      exact congrArg (fun x : ℝ => (∫ τ in r..t, G τ (P.val.1 τ)) + x)
        hPivotInterval

end MathLeanDirichletHeatKernelBounds.Internal.Variational

end
