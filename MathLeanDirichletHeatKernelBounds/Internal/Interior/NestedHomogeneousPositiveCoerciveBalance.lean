/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Interior.NestedHomogeneousPositiveWeightedBalance
public import MathLeanDirichletHeatKernelBounds.Internal.Interior.GivenCutoffLevelEnergy
import MathLeanDirichletHeatKernelBounds.Internal.Interior.NestedPositiveCoerciveBalance
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.PublicRegionalData
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.LocalEnergyTailSections
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Positive-level weighted coercivity with the original
unsquared tail and physical source. All scalar time densities are integrable. -/

@[expose] public section
noncomputable section
namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open MeasureTheory Set Filter
open MathLeanDirichletHeatKernelBounds.Internal
open MathLeanDirichletHeatKernelBounds.Internal.Variational
open scoped Topology ENNReal NNReal Interval InnerProductSpace

/-- Actual public positive-level coercivity, retaining the unsquared original
ordinary tail times level L¹ mass and the actual weighted physical source. -/
theorem publicWeak_nestedCutoff_homogeneous_positiveLevel_coercive_weighted_balance_exists
    {d : ℕ} (hd : 0 < d) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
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
          ∀ (u : SpaceTime d → ℝ),
            IsWeakSolution s K (Ioo a b) (Ω ∩ Metric.ball x₀ R) u (0 : SpaceTime d → ℝ) →
            u =ᵐ[volume.restrict
              (Ioo a b ×ˢ (Metric.ball x₀ R \ Ω))] 0 →
            MemLp (fun t => (tail s (R / 2) x₀ u t).toReal) 2
              (volume.restrict (Ioo a b)) →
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
                Integrable (fun z => (0 : SpaceTime d → ℝ) z * (eta z.2 ^ 2 * levelPositivePart k
                  (u z)))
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
                    chi z.1 * ((0 : SpaceTime d → ℝ) z * (eta z.2 ^ 2 * levelPositivePart k (u z))))
                    (volume.restrict (Ioo c e ×ˢ E)) ∧
                  chi e * positivePartPotential (hlevel e) -
                      chi c * positivePartPotential (hlevel c) +
                      (∫ t in c..e, chi t * energyForm K t (fun x => u (t, x))
                        (fun x => eta x ^ 2 * levelPositivePart k (u (t, x)))) =
                    (∫ t in c..e, deriv chi t * positivePartPotential (hlevel t)) +
                      ∫ z in Ioo c e ×ˢ E,
                        chi z.1 * ((0 : SpaceTime d → ℝ) z * (eta z.2 ^ 2 * levelPositivePart k
                          (u z)))) ∧
                ∀ c e : ℝ, c ∈ Icc a b → e ∈ Icc a b → c ≤ e →
                  ∀ chi : ℝ → ℝ, ContDiff ℝ 1 chi →
                  (∀ t ∈ Icc c e, 0 ≤ chi t) →
                  IntervalIntegrable (fun t => chi t *
                    (fractionalEnergy s univ univ
                      (fun x => eta x * levelPositivePart k (u (t, x)))).toReal)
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
                          (fun x => eta x * levelPositivePart k (u (t, x)))).toReal) ≤
                    (∫ t in c..e, deriv chi t * positivePartPotential (hlevel t)) +
                      Cnear * Lambda * (sigma - rho) ^ (-2 * s) *
                        (∫ t in c..e, chi t *
                          (∫ x in Metric.ball x₀ sigma, levelPositivePart k (u (t, x)) ^ 2)) +
                      Lambda * (2 * sigma / (sigma - rho)) ^ ((d : ℝ) + 2 * s) *
                        (∫ t in c..e, chi t *
                          ((∫ x in Metric.ball x₀ sigma, |levelPositivePart k (u (t, x))|) *
                            ((R / 2) ^ (-2 * s) * (tail s (R / 2) x₀ u t).toReal))) +
                      ∫ z in Ioo c e ×ˢ E,
                        chi z.1 * ((0 : SpaceTime d → ℝ) z * (eta z.2 ^ 2 * levelPositivePart k
                          (u z))) := by
  have base := publicWeak_nestedCutoff_homogeneous_positiveLevel_weighted_balance_exists
    hd hs0 hs1
  refine base.elim ?_
  intro Cchi hCchi
  let Cnear : ℝ := (Cchi ^ 2 + 1) *
    ((d : ℝ) * (volume : Measure (Space d)).real
      (Metric.ball (0 : Space d) 1) * ((2 - 2 * s)⁻¹ + (2 * s)⁻¹))
  have hA : 0 < (d : ℝ) * (volume : Measure (Space d)).real
      (Metric.ball (0 : Space d) 1) * ((2 - 2 * s)⁻¹ + (2 * s)⁻¹) :=
    mul_pos (mul_pos (Nat.cast_pos.mpr hd) (unit_ball_volume_real_pos hd))
      (add_pos (inv_pos.mpr (by linarith only [hs1]))
        (inv_pos.mpr (by linarith only [hs0])))
  have hCnear : 0 < Cnear := mul_pos (by positivity) hA
  refine ⟨Cchi, hCchi.1, Cnear, hCnear, rfl, ?_⟩
  intro x₀ R rho sigma hR hhalf hrs hsigmaR theta
  have geometry := hCchi.2 x₀ R rho sigma hR hhalf hrs hsigmaR
  refine geometry.elim ?_
  intro eta heta
  rcases heta with ⟨hsmooth, hrange, hone, hcompact, hsupport, hsupport', hlip, hpaths⟩
  refine ⟨eta, hsmooth, hrange, hone, hcompact, hsupport, hsupport', hlip, ?_⟩
  intro a b hab Ω hΩ lambda Lambda K hK hlambda hLambda u hu hzero hTail2 I E
  let : NormedAddCommGroup (HsZero d s E) := inferInstance
  let : InnerProductSpace ℝ (HsZero d s E) := inferInstance
  let N := Metric.ball x₀ sigma
  let D := Ω ∩ Metric.ball x₀ R
  have hNR : N ⊆ Metric.ball x₀ R := Metric.ball_subset_ball hsigmaR
  have hzeroN : u =ᵐ[volume.restrict (I ×ˢ (N \ D))] 0 := by
    apply ae_restrict_of_ae_restrict_of_subset
      (Set.prod_mono (Subset.refl I) ?_) hzero
    intro x hx
    exact ⟨hNR hx.1, fun hxΩ => hx.2 ⟨hxΩ, hNR hx.1⟩⟩
  have regional := publicWeak_localZero_regionalData hd hs0 a b K D N u (0 : SpaceTime d → ℝ) hu
    Metric.isOpen_ball.measurableSet hzeroN
  have hum : AEStronglyMeasurable u (volume.restrict (I ×ˢ univ)) := hu.2.2.2.1
  have hweighted : (∫⁻ t in I, weightedTailNorm s (fun x => u (t, x))) < ∞ :=
    hu.2.2.2.2.2.2.2.2.1
  have paths := hpaths a b hab Ω hΩ lambda Lambda K hK hlambda hLambda
    u hu hzero hTail2
  refine paths.elim ?_
  intro h hdata
  refine ⟨h, hdata.1, hdata.2.1, ?_⟩
  intro k hk
  have levels := hdata.2.2 k hk
  refine levels.elim ?_
  intro cE afterC
  refine afterC.elim ?_
  intro hlevel afterH
  refine afterH.elim ?_
  intro P pdata
  rcases pdata with ⟨hcE, hlevelEq, hcont, hshift, hpositive, hPrep,
    hPdomain, hpair, hform, hsource, hAC, hbalance⟩
  obtain ⟨spatial, henergy, hmass, hfar⟩ :=
    nestedLevel_cutoff_coercive_densities hd hs0 hs1 hCchi.1.le hR hhalf hrs hsigmaR
      hsmooth hrange hone hsupport' hlip hlambda hLambda hK hk
      hum regional.1 regional.2.1 hweighted regional.2.2 hTail2 hform
  refine ⟨cE, hlevel, P, hcE, hlevelEq, hcont, hshift, hpositive, hPrep,
    hPdomain, hpair, hform, hsource, spatial.mono (fun _ ht => ht.1),
    henergy, hmass, hfar, hAC, hbalance, ?_⟩
  intro c e hc he hce chi hchi hchi0
  have hb := hbalance c e hc he hce chi hchi
  exact nestedLevel_weighted_coercivity hc he hce hchi.continuous hchi0 henergy hmass hfar
    (spatial.mono fun _ ht => ht.2) hb.1 hb.2.2.2

end MathLeanDirichletHeatKernelBounds.Internal.Interior
