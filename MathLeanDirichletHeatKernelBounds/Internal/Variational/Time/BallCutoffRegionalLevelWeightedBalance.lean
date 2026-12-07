/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.BallCutoffRegionalLevelBalance
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.BallCutoffRegionalLevelHomogeneousBalance
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.PhysicalWeightedBalance

/-! C¹-weighted localized level testing from the actual original endpoint
balance. The constructed continuous shifted trace supplies the endpoint terms. -/

@[expose] public section
noncomputable section
namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ENNReal Interval InnerProductSpace

/-- Every C¹ time weight is legal in the actual strict-mixed localized positive
level balance, retaining the original physical form and spacetime forcing.
The positive-part potential of the genuine shifted trace is absolutely
continuous; no value of an arbitrary original representative is asserted. -/
theorem publicWeak_mixed_ballCutoff_positiveLevel_weighted_balance_exactRadius
    {d : ℕ} {s lambda Lambda : ℝ}
    (hd : 0 < d) (hs0 : 0 < s) (hs1 : s < 1)
    (hds : 2 * s < (d : ℝ))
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
      (Ω ∩ Metric.ball x₀ R) f < ∞)
    (κ : ℝ) (hκ : 0 ≤ κ) :
    let I : Set ℝ := Ioo a b
    let D : Set (Space d) := Ω ∩ Metric.ball x₀ R
    let E : Set (Space d) := Ω ∩ Metric.ball x₀ (7 * R / 8)
    let ξ : Space d → ℝ := ballCutoff x₀ R hR
    letI : NormedAddCommGroup (HsZero d s E) := inferInstance
    letI : InnerProductSpace ℝ (HsZero d s E) := inferInstance
    ∃ hlevel : ℝ → Lp ℝ 2 (volume.restrict E),
      ∃ P : ParabolicEnergy d s E I,
        ContinuousOn hlevel (Icc a b) ∧
        (∀ᵐ t ∂volume.restrict I,
          (hlevel t : Space d → ℝ) =ᵐ[volume.restrict E]
            (fun x => ξ x * (u (t, x) - κ))) ∧
        (∀ᵐ t ∂volume.restrict I,
          (positivePartL2 (hlevel t) : Space d → ℝ) =ᵐ[
            volume.restrict E]
            (fun x => ξ x * levelPositivePart κ (u (t, x)))) ∧
        ParabolicEnergy.Represents P
          (fun z => ξ z.2 * levelPositivePart κ (u z)) ∧
        (∀ᵐ t ∂volume.restrict I,
          HsZero.toL2Domain s E (P.val.1 t) = positivePartL2 (hlevel t)) ∧
        Integrable (fun t => energyForm K t (fun x => u (t, x))
          (fun x => ξ x ^ 2 * levelPositivePart κ (u (t, x))))
          (volume.restrict I) ∧
        Integrable (fun z => f z * (ξ z.2 ^ 2 * levelPositivePart κ (u z)))
          (volume.restrict (I ×ˢ D)) ∧
        AbsolutelyContinuousOnInterval
          (fun t => positivePartPotential (hlevel t)) a b ∧
        ∀ c e, c ∈ Icc a b → e ∈ Icc a b → c ≤ e →
          ∀ η : ℝ → ℝ, ContDiff ℝ 1 η →
          IntervalIntegrable (fun t => η t * energyForm K t
            (fun x => u (t, x))
            (fun x => ξ x ^ 2 * levelPositivePart κ (u (t, x)))) volume c e ∧
          IntervalIntegrable
            (fun t => deriv η t * positivePartPotential (hlevel t)) volume c e ∧
          Integrable (fun z => η z.1 *
            (f z * (ξ z.2 ^ 2 * levelPositivePart κ (u z))))
            (volume.restrict (Ioo c e ×ˢ D)) ∧
          η e * positivePartPotential (hlevel e) -
              η c * positivePartPotential (hlevel c) +
            (∫ t in c..e, η t * energyForm K t (fun x => u (t, x))
              (fun x => ξ x ^ 2 * levelPositivePart κ (u (t, x)))) =
            (∫ t in c..e, deriv η t * positivePartPotential (hlevel t)) +
              ∫ z in Ioo c e ×ˢ D, η z.1 *
                (f z * (ξ z.2 ^ 2 * levelPositivePart κ (u z))) := by
  classical
  let I : Set ℝ := Ioo a b
  let D : Set (Space d) := Ω ∩ Metric.ball x₀ R
  let E : Set (Space d) := Ω ∩ Metric.ball x₀ (7 * R / 8)
  let ξ : Space d → ℝ := ballCutoff x₀ R hR
  let : NormedAddCommGroup (HsZero d s E) := inferInstance
  let : InnerProductSpace ℝ (HsZero d s E) := inferInstance
  have hdata := publicWeak_mixed_ballCutoff_positiveLevel_balance_all_endpoints
    hd hs0 hs1 hds hq hr hgap hab Ω hΩ x₀ hR hK hlambda hLambda hu hzero hfnorm κ hκ
  let hlevel : ℝ → Lp ℝ 2 (volume.restrict E) := Classical.choose hdata
  have hdata₁ := Classical.choose_spec hdata
  let P : ParabolicEnergy d s E I := Classical.choose hdata₁
  have h := Classical.choose_spec hdata₁
  have hcont := h.1
  have htrace := h.2.1
  have hposTrace := h.2.2.1
  have hrep := h.2.2.2.1
  have hdomain := h.2.2.2.2.1
  have hform := h.2.2.2.2.2.1
  have hsource := h.2.2.2.2.2.2.1
  have hbalance := h.2.2.2.2.2.2.2
  have hweighted := physicalEnergyBalance_weighted_identity hab.le D
    (hΩ.inter Metric.isOpen_ball).measurableSet
    (fun t => positivePartPotential (hlevel t))
    (fun t => energyForm K t (fun x => u (t, x))
      (fun x => ξ x ^ 2 * levelPositivePart κ (u (t, x))))
    (fun z => f z * (ξ z.2 ^ 2 * levelPositivePart κ (u z)))
    hform hsource hbalance
  exact ⟨hlevel, P, hcont, htrace, hposTrace, hrep, hdomain, hform, hsource,
    hweighted.1, hweighted.2⟩

/-- The homogeneous C¹-weighted localized level balance retains every positive
spatial dimension and 0<s<1. Its initial/final terms use the actual shifted
continuous trace, and no mixed forcing exponents are introduced. -/
theorem publicWeak_zero_ballCutoff_positiveLevel_weighted_balance_exactRadius
    {d : ℕ} {s lambda Lambda : ℝ}
    (hd : 0 < d) (hs0 : 0 < s) (hs1 : s < 1)
    {a b : ℝ} (hab : a < b)
    (Ω : Set (Space d)) (hΩ : IsOpen Ω) (x₀ : Space d)
    {R : ℝ} (hR : 0 < R) {K : Kernel d}
    (hK : IsEllipticKernel s lambda Lambda K)
    (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda)
    {u : SpaceTime d → ℝ}
    (hu : IsWeakSolution s K (Ioo a b)
      (Ω ∩ Metric.ball x₀ R) u 0)
    (hzero : u =ᵐ[volume.restrict
      (Ioo a b ×ˢ (Metric.ball x₀ R \ Ω))] 0)
    (κ : ℝ) (hκ : 0 ≤ κ) :
    let I : Set ℝ := Ioo a b
    let E : Set (Space d) := Ω ∩ Metric.ball x₀ (7 * R / 8)
    let ξ : Space d → ℝ := ballCutoff x₀ R hR
    letI : NormedAddCommGroup (HsZero d s E) := inferInstance
    letI : InnerProductSpace ℝ (HsZero d s E) := inferInstance
    ∃ hlevel : ℝ → Lp ℝ 2 (volume.restrict E),
      ∃ P : ParabolicEnergy d s E I,
        ContinuousOn hlevel (Icc a b) ∧
        (∀ᵐ t ∂volume.restrict I,
          (hlevel t : Space d → ℝ) =ᵐ[volume.restrict E]
            (fun x => ξ x * (u (t, x) - κ))) ∧
        (∀ᵐ t ∂volume.restrict I,
          (positivePartL2 (hlevel t) : Space d → ℝ) =ᵐ[
            volume.restrict E]
            (fun x => ξ x * levelPositivePart κ (u (t, x)))) ∧
        ParabolicEnergy.Represents P
          (fun z => ξ z.2 * levelPositivePart κ (u z)) ∧
        (∀ᵐ t ∂volume.restrict I,
          HsZero.toL2Domain s E (P.val.1 t) = positivePartL2 (hlevel t)) ∧
        Integrable (fun t => energyForm K t (fun x => u (t, x))
          (fun x => ξ x ^ 2 * levelPositivePart κ (u (t, x))))
          (volume.restrict I) ∧
        AbsolutelyContinuousOnInterval
          (fun t => positivePartPotential (hlevel t)) a b ∧
        ∀ c e, c ∈ Icc a b → e ∈ Icc a b → c ≤ e →
          ∀ η : ℝ → ℝ, ContDiff ℝ 1 η →
          IntervalIntegrable (fun t => η t * energyForm K t
            (fun x => u (t, x))
            (fun x => ξ x ^ 2 * levelPositivePart κ (u (t, x)))) volume c e ∧
          IntervalIntegrable
            (fun t => deriv η t * positivePartPotential (hlevel t)) volume c e ∧
          η e * positivePartPotential (hlevel e) -
              η c * positivePartPotential (hlevel c) +
            (∫ t in c..e, η t * energyForm K t (fun x => u (t, x))
              (fun x => ξ x ^ 2 * levelPositivePart κ (u (t, x)))) =
            ∫ t in c..e, deriv η t * positivePartPotential (hlevel t) := by
  classical
  let I : Set ℝ := Ioo a b
  let D : Set (Space d) := Ω ∩ Metric.ball x₀ R
  let E : Set (Space d) := Ω ∩ Metric.ball x₀ (7 * R / 8)
  let ξ : Space d → ℝ := ballCutoff x₀ R hR
  let : NormedAddCommGroup (HsZero d s E) := inferInstance
  let : InnerProductSpace ℝ (HsZero d s E) := inferInstance
  have hdata := publicWeak_zero_ballCutoff_positiveLevel_balance_all_endpoints
    hd hs0 hs1 hab Ω hΩ x₀ hR hK hlambda hLambda hu hzero κ hκ
  let hlevel : ℝ → Lp ℝ 2 (volume.restrict E) := Classical.choose hdata
  have hdata₁ := Classical.choose_spec hdata
  let P : ParabolicEnergy d s E I := Classical.choose hdata₁
  have h := Classical.choose_spec hdata₁
  have hcont := h.1
  have htrace := h.2.1
  have hposTrace := h.2.2.1
  have hrep := h.2.2.2.1
  have hdomain := h.2.2.2.2.1
  have hform := h.2.2.2.2.2.1
  have hbalance := h.2.2.2.2.2.2
  have hbalance' : ∀ r t, a ≤ r → r ≤ t → t ≤ b →
      positivePartPotential (hlevel t) - positivePartPotential (hlevel r) +
        (∫ τ in r..t, energyForm K τ (fun x => u (τ, x))
          (fun x => ξ x ^ 2 * levelPositivePart κ (u (τ, x)))) =
        ∫ z : SpaceTime d in Ioo r t ×ˢ D, (0 : ℝ) := by
    intro r t har hrt htb
    exact (hbalance r t har hrt htb).trans (integral_zero _ _).symm
  have hweighted := physicalEnergyBalance_weighted_identity hab.le D
    (hΩ.inter Metric.isOpen_ball).measurableSet
    (fun t => positivePartPotential (hlevel t))
    (fun t => energyForm K t (fun x => u (t, x))
      (fun x => ξ x ^ 2 * levelPositivePart κ (u (t, x))))
    (fun _ => 0) hform (integrable_zero _ _ _) hbalance'
  refine ⟨hlevel, P, hcont, htrace, hposTrace, hrep, hdomain, hform,
    hweighted.1, ?_⟩
  intro c e hc he hce η hη
  have hw := hweighted.2 c e hc he hce η hη
  refine ⟨hw.1, hw.2.1, ?_⟩
  simpa only [mul_zero, integral_zero, add_zero] using hw.2.2.2

end MathLeanDirichletHeatKernelBounds.Internal.Variational

end
