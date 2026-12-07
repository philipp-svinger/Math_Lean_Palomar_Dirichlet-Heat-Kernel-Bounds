/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Interior.InteriorMixedLevelBalance
import MathLeanDirichletHeatKernelBounds.Internal.Interior.TruncatedMixedCoercivity
import MathLeanDirichletHeatKernelBounds.Internal.Interior.MixedBalanceSupport
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Actual interior arbitrary-level mixed balance with the truncation tail.
The existing interior producer supplies the same cutoff, shifted trace and
energy path, and its exact original-source PDE identity. Its coarse
inequality is discarded. A new sharp spatial estimate is integrated after
all truncation-tail and far-density classes have been derived. -/

@[expose] public section
noncomputable section
namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open MeasureTheory Set Filter
open MathLeanDirichletHeatKernelBounds.Internal
open MathLeanDirichletHeatKernelBounds.Internal.Variational
open scoped Topology ENNReal NNReal Interval InnerProductSpace

/-- Actual weighted mixed energy balance on an interior ball, at every real
level, retaining the ordinary tail of the positive truncation. The cutoff
precedes all PDE and level data. Every trace, path, source and endpoint
identity comes from the same actual per-level response; no original
pointwise initial value or common unshifted trace is asserted. -/
theorem publicWeak_interiorCutoff_arbitraryLevel_truncated_mixed_weighted_balance_exists
    {d : ℕ} (hd : 0 < d) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hds : 2 * s < (d : ℝ))
    (q r : ℝ≥0∞) (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hgap : 2 * s * invExponent q + (d : ℝ) * invExponent r < 2 * s) :
    ∃ Cchi : ℝ, 0 < Cchi ∧
      ∃ Cnear : ℝ, 0 < Cnear ∧
        Cnear = (Cchi ^ 2 + 1) *
          ((d : ℝ) * (volume : Measure (Space d)).real
            (Metric.ball (0 : Space d) 1) * ((2 - 2 * s)⁻¹ + (2 * s)⁻¹)) ∧
      ∀ (x₀ : Space d) (R rho sigma : ℝ), 0 < R →
        R / 2 ≤ rho → rho < sigma → sigma ≤ R →
        let theta := (rho + 3 * sigma) / 4
        ∃ eta : Space d → ℝ,
          ContDiff ℝ (↑(⊤ : ℕ∞)) eta ∧
          (∀ x, eta x ∈ Icc (0 : ℝ) 1) ∧
          (∀ x ∈ Metric.closedBall x₀ rho, eta x = 1) ∧
          HasCompactSupport eta ∧
          tsupport eta ⊆ Metric.ball x₀ ((rho + theta) / 2) ∧
          tsupport eta ⊆ Metric.ball x₀ ((rho + sigma) / 2) ∧
          LipschitzWith (Real.toNNReal (Cchi / (sigma - rho))) eta ∧
        ∀ (a b : ℝ), a < b →
          ∀ (lambda Lambda : ℝ) (K : Kernel d),
            IsEllipticKernel s lambda Lambda K →
            0 < lambda → lambda ≤ Lambda →
          ∀ (u f : SpaceTime d → ℝ),
            IsWeakSolution s K (Ioo a b) (Metric.ball x₀ R) u f →
            MemLp (fun t => (tail s (R / 2) x₀ u t).toReal) 2
              (volume.restrict (Ioo a b)) →
            mixedLpNorm q r (Ioo a b) (Metric.ball x₀ R) f < ∞ →
            ∀ k : ℝ,
            let I := Ioo a b
            let E := Metric.ball x₀ theta
            letI : NormedAddCommGroup (HsZero d s E) := inferInstance
            letI : InnerProductSpace ℝ (HsZero d s E) := inferInstance
            ∃ (hlevel : ℝ → Lp ℝ 2 (volume.restrict E))
              (P : ParabolicEnergy d s E I),
                MemLp (fun t => (tail s (R / 2) x₀ (fun z => levelPositivePart k (u z)) t).toReal) 2
                  (volume.restrict I) ∧
                (∀ᵐ t ∂volume.restrict I,
                  tail s (R / 2) x₀ (fun z => levelPositivePart k (u z)) t < ∞) ∧
                ContinuousOn hlevel (Icc a b) ∧
                (∀ᵐ t ∂volume.restrict I,
                  (hlevel t : Space d → ℝ) =ᵐ[volume.restrict E]
                    (fun x => eta x * (u (t, x) - k))) ∧
                (∀ᵐ t ∂volume.restrict I,
                  (positivePartL2 (hlevel t) : Space d → ℝ) =ᵐ[volume.restrict E]
                    (fun x => eta x * levelPositivePart k (u (t, x)))) ∧
                ParabolicEnergy.Represents P
                  (fun z => eta z.2 * levelPositivePart k (u z)) ∧
                (∀ᵐ t ∂volume.restrict I,
                  HsZero.toL2Domain s E (P.val.1 t) = positivePartL2 (hlevel t)) ∧
                (∀ᵐ t ∂volume.restrict I,
                  Integrable (energyIntegrand K t (fun x => u (t, x))
                    (fun x => eta x ^ 2 * levelPositivePart k (u (t, x)))) volume) ∧
                Integrable (fun t => energyForm K t (fun x => u (t, x))
                  (fun x => eta x ^ 2 * levelPositivePart k (u (t, x))))
                  (volume.restrict I) ∧
                Integrable (fun z => f z * (eta z.2 ^ 2 * levelPositivePart k (u z)))
                  (volume.restrict (I ×ˢ E)) ∧
                (∀ᵐ t ∂volume.restrict I,
                  fractionalEnergy s univ univ
                    (fun x => eta x * levelPositivePart k (u (t, x))) < ∞) ∧
                Integrable (fun t => (fractionalEnergy s univ univ
                  (fun x => eta x * levelPositivePart k (u (t, x)))).toReal)
                  (volume.restrict I) ∧
                Integrable (fun t => ∫ x in Metric.ball x₀ sigma,
                  levelPositivePart k (u (t, x)) ^ 2) (volume.restrict I) ∧
                Integrable (fun t => (∫ x in Metric.ball x₀ sigma,
                  |levelPositivePart k (u (t, x))|) *
                  ((R / 2) ^ (-2 * s) * (tail s (R / 2) x₀ (fun z => levelPositivePart k (u z))
                    t).toReal))
                  (volume.restrict I) ∧
                (∀ t : ℝ, 0 ≤
                  (lambda / (2 * rho) ^ ((d : ℝ) + 2 * s)) *
                    (∫ x in Metric.ball x₀ rho, levelPositivePart k (u (t, x))) *
                    (∫ y in Metric.ball x₀ rho, negativePart (u (t, y) - k))) ∧
                Integrable (fun t =>
                  (lambda / (2 * rho) ^ ((d : ℝ) + 2 * s)) *
                    (∫ x in Metric.ball x₀ rho, levelPositivePart k (u (t, x))) *
                    (∫ y in Metric.ball x₀ rho, negativePart (u (t, y) - k)))
                  (volume.restrict I) ∧
                AbsolutelyContinuousOnInterval
                  (fun t => positivePartPotential (hlevel t)) a b ∧
                (∀ c e : ℝ, c ∈ Icc a b → e ∈ Icc a b → c ≤ e →
                  ∀ chi : ℝ → ℝ, ContDiff ℝ 1 chi →
                  IntervalIntegrable (fun t => chi t * energyForm K t
                    (fun x => u (t, x))
                    (fun x => eta x ^ 2 * levelPositivePart k (u (t, x)))) volume c e ∧
                  IntervalIntegrable
                    (fun t => deriv chi t * positivePartPotential (hlevel t)) volume c e ∧
                  Integrable (fun z : SpaceTime d =>
                    chi z.1 * (f z * (eta z.2 ^ 2 * levelPositivePart k (u z))))
                    (volume.restrict (Ioo c e ×ˢ E)) ∧
                  chi e * positivePartPotential (hlevel e) -
                      chi c * positivePartPotential (hlevel c) +
                      (∫ t in c..e, chi t * energyForm K t (fun x => u (t, x))
                        (fun x => eta x ^ 2 * levelPositivePart k (u (t, x)))) =
                    (∫ t in c..e, deriv chi t * positivePartPotential (hlevel t)) +
                      ∫ z in Ioo c e ×ˢ E,
                        chi z.1 * (f z * (eta z.2 ^ 2 * levelPositivePart k (u z)))) ∧
                ∀ c e : ℝ, c ∈ Icc a b → e ∈ Icc a b → c ≤ e →
                  ∀ chi : ℝ → ℝ, ContDiff ℝ 1 chi →
                  (∀ t ∈ Icc c e, 0 ≤ chi t) →
                  IntervalIntegrable (fun t => chi t *
                    (fractionalEnergy s univ univ
                      (fun x => eta x * levelPositivePart k (u (t, x)))).toReal)
                    volume c e ∧
                  IntervalIntegrable (fun t => chi t *
                    ((lambda / (2 * rho) ^ ((d : ℝ) + 2 * s)) *
                      (∫ x in Metric.ball x₀ rho, levelPositivePart k (u (t, x))) *
                      (∫ y in Metric.ball x₀ rho, negativePart (u (t, y) - k))))
                    volume c e ∧
                  IntervalIntegrable (fun t => chi t *
                    (∫ x in Metric.ball x₀ sigma, levelPositivePart k (u (t, x)) ^ 2))
                    volume c e ∧
                  IntervalIntegrable (fun t => chi t *
                    ((∫ x in Metric.ball x₀ sigma, |levelPositivePart k (u (t, x))|) *
                      ((R / 2) ^ (-2 * s) * (tail s (R / 2) x₀ (fun z => levelPositivePart k
                        (u z)) t).toReal)))
                    volume c e ∧
                  chi e * positivePartPotential (hlevel e) -
                      chi c * positivePartPotential (hlevel c) +
                      (lambda / 2) * (∫ t in c..e, chi t *
                        (fractionalEnergy s univ univ
                          (fun x => eta x * levelPositivePart k (u (t, x)))).toReal) +
                      (∫ t in c..e, chi t *
                        ((lambda / (2 * rho) ^ ((d : ℝ) + 2 * s)) *
                          (∫ x in Metric.ball x₀ rho, levelPositivePart k (u (t, x))) *
                          (∫ y in Metric.ball x₀ rho, negativePart (u (t, y) - k)))) ≤
                    (∫ t in c..e, deriv chi t * positivePartPotential (hlevel t)) +
                      Cnear * Lambda * (sigma - rho) ^ (-2 * s) *
                        (∫ t in c..e, chi t *
                          (∫ x in Metric.ball x₀ sigma, levelPositivePart k (u (t, x)) ^ 2)) +
                      Lambda * (2 * sigma / (sigma - rho)) ^ ((d : ℝ) + 2 * s) *
                        (∫ t in c..e, chi t *
                          ((∫ x in Metric.ball x₀ sigma, |levelPositivePart k (u (t, x))|) *
                            ((R / 2) ^ (-2 * s) * (tail s (R / 2) x₀ (fun z => levelPositivePart k
                              (u z)) t).toReal))) +
                      ∫ z in Ioo c e ×ˢ E,
                        chi z.1 * (f z * (eta z.2 ^ 2 * levelPositivePart k (u z))) := by
  obtain ⟨Cchi, hCchi, Cnear, hCnear, hCnearEq, hgeometry⟩ :=
    publicWeak_interiorCutoff_arbitraryLevel_mixed_weighted_balance_exists
      hd hs0 hs1 hds q r hq hr hgap
  refine ⟨Cchi, hCchi, Cnear, hCnear, hCnearEq, ?_⟩
  intro x₀ R rho sigma hR hhalf hrs hsigmaR theta
  obtain ⟨eta, hsmooth, hrange, hone, hcompact, hsupport, hsupport', hlip, hpaths⟩ :=
    hgeometry x₀ R rho sigma hR hhalf hrs hsigmaR
  refine ⟨eta, hsmooth, hrange, hone, hcompact, hsupport, hsupport', hlip, ?_⟩
  intro a b hab lambda Lambda K hK hlambda hLambda u f hu hTail2 hN k I E
  let : NormedAddCommGroup (HsZero d s E) := inferInstance
  let : InnerProductSpace ℝ (HsZero d s E) := inferInstance
  obtain ⟨hlevel, P, hShiftTail2, hShiftFin, hcont, hshift, hpositive, hPrep,
    hPdomain, hpair, hform, hsource, hEfinite, henergy, hmass, hfarCoarse,
    hMixed0, hMixed, hAC, hbalance, _⟩ :=
    hpaths a b hab lambda Lambda K hK hlambda hLambda u f hu hTail2 hN k
  let N := Metric.ball x₀ sigma
  let D := Metric.ball x₀ R
  let v : SpaceTime d → ℝ := fun z => levelPositivePart k (u z)
  let energy : ℝ → ℝ := fun t =>
    (fractionalEnergy s univ univ (fun x => eta x * v (t, x))).toReal
  let form : ℝ → ℝ := fun t => energyForm K t (fun x => u (t, x))
    (fun x => eta x ^ 2 * v (t, x))
  let mass : ℝ → ℝ := fun t => ∫ x in N, v (t, x) ^ 2
  let far : ℝ → ℝ := fun t => (∫ x in N, |v (t, x)|) *
    ((R / 2) ^ (-2 * s) * (tail s (R / 2) x₀ v t).toReal)
  let mixed : ℝ → ℝ := fun t => (lambda / (2 * rho) ^ ((d : ℝ) + 2 * s)) *
    (∫ x in Metric.ball x₀ rho, v (t, x)) *
    (∫ y in Metric.ball x₀ rho, negativePart (u (t, y) - k))
  let A : ℝ := Cnear * Lambda * (sigma - rho) ^ (-2 * s)
  let B : ℝ := Lambda * (2 * sigma / (sigma - rho)) ^ ((d : ℝ) + 2 * s)
  have hum : AEStronglyMeasurable u (volume.restrict (I ×ˢ univ)) := hu.2.2.2.1
  obtain ⟨hTailP2, hTailFin, hfar⟩ := mixedBalance_truncated_tail_data hum
    (Real.rpow_nonneg (half_pos hR).le (-2 * s)) hShiftTail2 hShiftFin hfarCoarse
  have hNR : N ⊆ D := Metric.ball_subset_ball hsigmaR
  have hNm : MeasurableSet N := Metric.isOpen_ball.measurableSet
  have hDm : MeasurableSet D := Metric.isOpen_ball.measurableSet
  have hzeroN : u =ᵐ[volume.restrict (I ×ˢ (N \ D))] 0 := by
    apply ae_restrict_of_forall_mem (measurableSet_Ioo.prod (hNm.diff hDm))
    intro z hz
    exact (hz.2.2 (hNR hz.2.1)).elim
  have sections := mixedBalance_regional_sections hd hs0 hu hNm hzeroN
  have spatial : ∀ᵐ t ∂volume.restrict I,
      (lambda / 2) * energy t + mixed t ≤ form t + A * mass t + B * far t := by
    filter_upwards [sections] with t ⟨hlocal, hMeas, hTail⟩
    have sharp := givenCutoff_arbitraryLevel_truncated_mixed_coercivity
      hd hs0 hs1 Cchi hCchi.le x₀ R rho sigma hR hhalf hrs hsigmaR
      eta hsmooth hrange hone hsupport' hlip hlambda hLambda hK t u k hlocal
      hMeas.aemeasurable.restrict hTail
    rcases sharp with ⟨_, _, _, _, _, _, _, _, hbound⟩
    simpa only [energy, mixed, form, mass, far, A, B, v, N, hCnearEq, mul_assoc] using hbound
  refine ⟨hlevel, P, hTailP2, hTailFin, hcont, hshift, hpositive, hPrep,
    hPdomain, hpair, hform, hsource, hEfinite, henergy, hmass, hfar,
    hMixed0, hMixed, hAC, hbalance, ?_⟩
  intro c e hc he hce chi hchi hchi0
  have hb := hbalance c e hc he hce chi hchi
  exact mixedBalance_weighted hc he hce hchi.continuous hchi0
    henergy hMixed hmass hfar hb.1 spatial hb.2.2.2

end MathLeanDirichletHeatKernelBounds.Internal.Interior
