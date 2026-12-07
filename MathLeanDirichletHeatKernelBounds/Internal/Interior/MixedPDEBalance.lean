/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Interior.NestedPositiveCoerciveBalance
import MathLeanDirichletHeatKernelBounds.Internal.Interior.MixedGlobalCoercivity
import MathLeanDirichletHeatKernelBounds.Internal.Interior.MixedBalanceSupport
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Actual original-public positive-level weighted balance retaining the
regional positive-negative mass. The cutoff and unshifted trace are selected
by the existing joint producer; no new path or cutoff is chosen at a level.
The full energy and exact mixed coefficient are retained together. -/

@[expose] public section
noncomputable section
namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open MeasureTheory Set Filter
open MathLeanDirichletHeatKernelBounds.Internal
open MathLeanDirichletHeatKernelBounds.Internal.Variational
open scoped Topology ENNReal NNReal Interval InnerProductSpace

/-- The actual weighted positive-level public-PDE balance, with the full
cutoff energy and exact regional mixed-sign mass. Integrability of the mixed
density is derived from the actual regional classes and global form bound.
The same unshifted trace works for every nonnegative level; the temporal
identity is retained for all C¹ weights, and coercivity for nonnegative ones. -/
theorem publicWeak_nestedCutoff_positiveLevel_mixed_weighted_balance_exists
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
        ∀ (a b : ℝ), a < b → ∀ (Ω : Set (Space d)), IsOpen Ω →
          ∀ (lambda Lambda : ℝ) (K : Kernel d),
            IsEllipticKernel s lambda Lambda K →
            0 < lambda → lambda ≤ Lambda →
          ∀ (u f : SpaceTime d → ℝ),
            IsWeakSolution s K (Ioo a b) (Ω ∩ Metric.ball x₀ R) u f →
            u =ᵐ[volume.restrict
              (Ioo a b ×ˢ (Metric.ball x₀ R \ Ω))] 0 →
            MemLp (fun t => (tail s (R / 2) x₀ u t).toReal) 2
              (volume.restrict (Ioo a b)) →
            mixedLpNorm q r (Ioo a b) (Ω ∩ Metric.ball x₀ R) f < ∞ →
            let I := Ioo a b
            let E := Ω ∩ Metric.ball x₀ theta
            letI : NormedAddCommGroup (HsZero d s E) := inferInstance
            letI : InnerProductSpace ℝ (HsZero d s E) := inferInstance
            ∃ h : ℝ → Lp ℝ 2 (volume.restrict E),
              ContinuousOn h (Icc a b) ∧
              (∀ᵐ t ∂volume.restrict I,
                (h t : Space d → ℝ) =ᵐ[volume.restrict E]
                  (fun x => eta x * u (t, x))) ∧
              ∀ k : ℝ, 0 ≤ k →
              ∃ (cE : Lp ℝ 2 (volume.restrict E))
                (hlevel : ℝ → Lp ℝ 2 (volume.restrict E))
                (P : ParabolicEnergy d s E I),
                (cE : Space d → ℝ) =ᵐ[volume.restrict E] (fun x => k * eta x) ∧
                hlevel = (fun t => h t - cE) ∧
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
                  ((R / 2) ^ (-2 * s) * (tail s (R / 2) x₀ u t).toReal))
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
                      ((R / 2) ^ (-2 * s) * (tail s (R / 2) x₀ u t).toReal)))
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
                            ((R / 2) ^ (-2 * s) * (tail s (R / 2) x₀ u t).toReal))) +
                      ∫ z in Ioo c e ×ˢ E,
                        chi z.1 * (f z * (eta z.2 ^ 2 * levelPositivePart k (u z))) := by
  obtain ⟨Cchi, hCchi, Cnear, hCnear, hCnearEq, hgeometry⟩ :=
    publicWeak_nestedCutoff_positiveLevel_coercive_weighted_balance_exists
      hd hs0 hs1 hds q r hq hr hgap
  refine ⟨Cchi, hCchi, Cnear, hCnear, hCnearEq, ?_⟩
  intro x₀ R rho sigma hR hhalf hrs hsigmaR theta
  obtain ⟨eta, hsmooth, hrange, hone, hcompact, hsupport, hsupport', hlip, hpaths⟩ :=
    hgeometry x₀ R rho sigma hR hhalf hrs hsigmaR
  refine ⟨eta, hsmooth, hrange, hone, hcompact, hsupport, hsupport', hlip, ?_⟩
  intro a b hab Ω hΩ lambda Lambda K hK hlambda hLambda u f hu hzero hTail2 hN I E
  let : NormedAddCommGroup (HsZero d s E) := inferInstance
  let : InnerProductSpace ℝ (HsZero d s E) := inferInstance
  let N := Metric.ball x₀ sigma
  have sections := mixedBalance_ball_sections hd hs0 hsigmaR hu hzero
  obtain ⟨h, hcontBase, hrepBase, hlevelData⟩ := hpaths a b hab Ω hΩ lambda Lambda K hK hlambda
    hLambda u f hu hzero hTail2 hN
  refine ⟨h, hcontBase, hrepBase, ?_⟩
  intro k hk
  obtain ⟨cE, hlevel, P, hcE, hlevelEq, hcont, hshift, hpositive, hPrep,
    hPdomain, hpair, hform, hsource, hEfinite, henergy, hmass, hfar,
    hAC, hbalance, _⟩ := hlevelData k hk
  let v : SpaceTime d → ℝ := fun z => levelPositivePart k (u z)
  let energy : ℝ → ℝ := fun t =>
    (fractionalEnergy s univ univ (fun x => eta x * v (t, x))).toReal
  let form : ℝ → ℝ := fun t => energyForm K t (fun x => u (t, x))
    (fun x => eta x ^ 2 * v (t, x))
  let mass : ℝ → ℝ := fun t => ∫ x in N, v (t, x) ^ 2
  let far : ℝ → ℝ := fun t => (∫ x in N, |v (t, x)|) *
    ((R / 2) ^ (-2 * s) * (tail s (R / 2) x₀ u t).toReal)
  let A : ℝ := Cnear * Lambda * (sigma - rho) ^ (-2 * s)
  let B : ℝ := Lambda * (2 * sigma / (sigma - rho)) ^ ((d : ℝ) + 2 * s)
  let small : Set (Space d) := Metric.ball x₀ rho
  let coeff : ℝ := lambda / (2 * rho) ^ ((d : ℝ) + 2 * s)
  let mixed : ℝ → ℝ := fun t => coeff * (∫ x in small, v (t, x)) *
    (∫ y in small, negativePart (u (t, y) - k))
  have hrho : 0 < rho := (half_pos hR).trans_le hhalf
  have hcoeff0 : 0 ≤ coeff := by dsimp [coeff]; positivity
  have spatial : ∀ᵐ t ∂volume.restrict I,
      (lambda / 2) * energy t + mixed t ≤ form t + A * mass t + B * far t := by
    filter_upwards [sections] with t ⟨hlocal, hMeas, hTail⟩
    have hordinary : tail s (R / 2) x₀ u t < ∞ :=
      tail_lt_top_of_weightedTailNorm_lt_top hd s hs0 hTail x₀ (R / 2) (half_pos hR)
    have lower := givenCutoff_level_global_mixed_coercivity hd hs0 hs1 Cchi hCchi.le
      x₀ R rho sigma hR hhalf hrs hsigmaR eta hsmooth hrange hone hsupport' hlip
      hlambda hLambda hK t u k hk hlocal hMeas.aemeasurable.restrict hTail hordinary
    simpa only [energy, mixed, coeff, small, form, mass, far, A, B, v, N,
      hCnearEq, mul_assoc] using lower.2.2.2.2.2
  obtain ⟨hMixed0, hMixed⟩ := mixedBalance_level_mass_integrable (D := small) hu.2.2.2.1
    k coeff hcoeff0 (fun t => mul_nonneg (half_pos hlambda).le ENNReal.toReal_nonneg)
    hform hmass hfar spatial
  refine ⟨cE, hlevel, P, hcE, hlevelEq, hcont, hshift, hpositive, hPrep,
    hPdomain, hpair, hform, hsource, hEfinite, henergy, hmass, hfar,
    hMixed0, hMixed, hAC, hbalance, ?_⟩
  intro c e hc he hce chi hchi hchi0
  have hb := hbalance c e hc he hce chi hchi
  exact mixedBalance_weighted hc he hce hchi.continuous hchi0
    henergy hMixed hmass hfar hb.1 spatial hb.2.2.2

end MathLeanDirichletHeatKernelBounds.Internal.Interior
