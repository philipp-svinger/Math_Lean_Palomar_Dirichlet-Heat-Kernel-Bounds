/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Interface.Definitions
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Basic
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.Tails
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.FractionalEnergy
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Hilbert.Triple
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.TensorRepresentatives
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.SourceEndpointBalance
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.PositivePartPotential
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.MixedSourceIntervalFunctional

import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.OrderedPositiveTesting

/-! The physical ordered negative-part test with two actual strict mixed
sources, an L²-dual source, and an L¹ interior pivot source. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ContDiff ENNReal Interval InnerProductSpace

private theorem orderedNegativeTesting_scalar_weak
    {a b c d e p q r : ℝ} (h : -a = b + c + d - e)
    (hp : p = -b) (hq : q = -c) (hr : r = -a) : -r = p + q + e - d := by
  rw [hp, hq, hr]
  linarith only [h]

private theorem orderedNegativeTesting_scalar_rhs
    {a b c d p q : ℝ} (hp : p = -a) (hq : q = -b) :
    p + q + d - c = -a - b - c + d := by
  rw [hp, hq]
  ring

private theorem orderedNegativeTesting_intervalIntegral_congr
    {r t : ℝ} (hrt : r ≤ t) {f g : ℝ → ℝ}
    (hfg : f =ᵐ[volume.restrict (Ioo r t)] g) :
    (∫ τ in r..t, f τ) = ∫ τ in r..t, g τ := by
  simp only [intervalIntegral.integral_of_le hrt, integral_Ioc_eq_integral_Ioo]
  exact integral_congr_ae hfg

/-- The physical ordered negative-part balance on every closed subinterval.
It follows from the positive-part balance for the literally negated solution,
with the two independent physical source pairs exchanged. -/
theorem orderedTimeMollify_negativePart_physical_balance_all_endpoints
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
      ParabolicEnergy.Represents P (fun z => negativePart (u z)) ∧
      (∀ᵐ τ ∂volume.restrict (Ioo a b),
        HsZero.toL2Domain s D (P.val.1 τ) = Lp.negPart (h τ)) ∧
      Integrable (fun τ => G τ (P.val.1 τ)) (volume.restrict (Ioo a b)) ∧
      Integrable (fun τ => inner ℝ (k τ) (Lp.negPart (h τ)))
        (volume.restrict (Ioo a b)) ∧
      Integrable (fun z => f₁ z * negativePart (u z))
        (volume.restrict (Ioo a b ×ˢ D)) ∧
      Integrable (fun z => f₂ z * negativePart (u z))
        (volume.restrict (Ioo a b ×ˢ D)) ∧
      ∀ r t, a ≤ r → r ≤ t → t ≤ b →
        negativePartPotential (h t) - negativePartPotential (h r) =
          -(∫ τ in r..t, G τ (P.val.1 τ)) -
          (∫ τ in r..t, inner ℝ (k τ) (Lp.negPart (h τ))) -
          (∫ z in Ioo r t ×ˢ D, f₁ z * negativePart (u z)) +
          (∫ z in Ioo r t ×ˢ D, f₂ z * negativePart (u z)) := by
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
              (HsZero.toL2Domain s D v)) +
            (∫ τ in I, η τ * ∫ x in D, f₂ (τ, x) * energyTestRep v x) -
            (∫ τ in I, η τ * ∫ x in D, f₁ (τ, x) * energyTestRep v x) := by
    intro η hη hc hηI v
    have hOriginal := hweak η hη hc hηI v
    have hGae : (fun τ => GNeg τ v) =ᵐ[volume.restrict I]
        (fun τ => -(G τ v)) := by
      filter_upwards [Lp.coeFn_neg G] with τ hτ
      exact congrArg (fun L : HsZero d s D →L[ℝ] ℝ => L v) hτ
    have hGterm : (∫ τ in I, η τ * GNeg τ v) =
        -(∫ τ in I, η τ * G τ v) := by
      exact (integral_congr_ae (hGae.mono fun τ hτ => by
        change GNeg τ v = -(G τ v) at hτ
        rw [hτ, mul_neg])).trans (integral_neg _)
    have hKterm : (∫ τ in I, η τ * inner ℝ (kNeg τ) (HsZero.toL2Domain s D v)) =
        -(∫ τ in I, η τ * inner ℝ (k τ) (HsZero.toL2Domain s D v)) := by
      simp only [kNeg, inner_neg_left, mul_neg, integral_neg]
    have hPivotTime : (∫ τ in I, deriv η τ * T.pivot (hNeg τ) v) =
        -(∫ τ in I, deriv η τ * T.pivot (h τ) v) := by
      simp only [hNeg, ← T.pivotCLM_apply, map_neg, _root_.neg_apply, mul_neg, integral_neg]
    exact orderedNegativeTesting_scalar_weak hOriginal hGterm hKterm hPivotTime
  obtain ⟨P, hPRep, hPdomain, hGpos, hPivPos, hF₂pos, hF₁pos, hbalancePos⟩ :=
    orderedTimeMollify_positivePart_physical_balance_all_endpoints
      hd s a b hs0 hs1 hab D hD uNeg huNeg hL2Neg hEnergyNeg hTailNeg
      hExteriorNeg hNeg hcontNeg htraceNeg hmix
      q₂ r₂ q₁ r₁ hq₂ hr₂ hq₁ hr₁ hgap₂ hgap₁ R hR t₀ x₀ hDB hIR
      f₂ f₁ hf₂ hN₂ hf₁ hN₁ GNeg kNeg hkNeg hweakNeg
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
  have hF₁int : Integrable (fun z => f₁ z * negativePart (u z))
      (volume.restrict (Ioo a b ×ˢ D)) := by
    simpa only [uNeg, positivePart, negativePart] using hF₁pos
  have hF₂int : Integrable (fun z => f₂ z * negativePart (u z))
      (volume.restrict (Ioo a b ×ˢ D)) := by
    simpa only [uNeg, positivePart, negativePart] using hF₂pos
  have hGintegral (r t : ℝ) (har : a ≤ r) (hrt : r ≤ t) (htb : t ≤ b) :
      (∫ τ in r..t, GNeg τ (P.val.1 τ)) = -(∫ τ in r..t, G τ (P.val.1 τ)) := by
    have hsub : Ioo r t ⊆ I := by
      intro τ hτ
      exact ⟨lt_of_le_of_lt har hτ.1, hτ.2.trans_le htb⟩
    exact (orderedNegativeTesting_intervalIntegral_congr hrt
      (ae_restrict_of_ae_restrict_of_subset hsub hGae)).trans intervalIntegral.integral_neg
  refine ⟨P, hPRep, hPdomain, hGint, hPivint, hF₁int, hF₂int, ?_⟩
  intro r t har hrt htb
  have hGinterval := hGintegral r t har hrt htb
  have hPivinterval :
      (∫ τ in r..t, inner ℝ (kNeg τ) (positivePartL2 (hNeg τ))) =
        -(∫ τ in r..t, inner ℝ (k τ) (Lp.negPart (h τ))) := by
    exact (intervalIntegral.integral_congr (fun τ _ => hPivIntegrand τ)).trans
      intervalIntegral.integral_neg
  exact (hbalancePos r t har hrt htb).trans
    (orderedNegativeTesting_scalar_rhs hGinterval hPivinterval)

end MathLeanDirichletHeatKernelBounds.Internal.Variational

end
