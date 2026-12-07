/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Interior.GivenCutoffHomogeneousPositiveBalance
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.PhysicalWeightedBalance
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.HomogeneousNestedBallCutoffWeightedBalance

/-! One nested cutoff and one unshifted continuous trace
serve every nonnegative level. The action in every balance is the original
kernel action on the original public solution. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open MeasureTheory Set Filter
open MathLeanDirichletHeatKernelBounds.Internal
open MathLeanDirichletHeatKernelBounds.Internal.Variational
open scoped Topology ENNReal NNReal Interval InnerProductSpace

/-- A nested cutoff chosen before the PDE data admits positive-level weighted
balances at every level, using one actual unshifted continuous trace. -/
theorem publicWeak_nestedCutoff_homogeneous_positiveLevel_weighted_balance_exists
    {d : ℕ} (hd : 0 < d) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    ∃ Cchi : ℝ, 0 < Cchi ∧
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
                AbsolutelyContinuousOnInterval
                  (fun t => positivePartPotential (hlevel t)) a b ∧
                ∀ c e : ℝ, c ∈ Icc a b → e ∈ Icc a b → c ≤ e →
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
                          (u z))) := by
  have base := publicWeak_homogeneous_nestedBallCutoff_weighted_balance_exists
    hd hs0 hs1
  refine base.elim ?_
  intro Cchi hCchi
  refine ⟨Cchi, hCchi.1, ?_⟩
  intro x₀ R rho sigma hR hhalf hrs hsigmaR theta
  have hrho : 0 < rho := (half_pos hR).trans_le hhalf
  have hrtheta : rho < theta := by dsimp [theta]; linarith only [hrs]
  have hthetas : theta < sigma := by dsimp [theta]; linarith only [hrs]
  have hr₀ : 0 < (rho + theta) / 2 := by linarith only [hrho, hrtheta]
  have hr₀theta : (rho + theta) / 2 < theta := by linarith only [hrtheta]
  have hhalfSigma : R / 2 ≤ sigma := hhalf.trans hrs.le
  have geometry := hCchi.2 x₀ R rho sigma hR hhalf hrs hsigmaR
  refine geometry.elim ?_
  intro eta heta
  have hsmooth := heta.1
  have hrange := heta.2.1
  have hone := heta.2.2.1
  have hcompact := heta.2.2.2.1
  have hsupport := heta.2.2.2.2.1
  have hsupport' := heta.2.2.2.2.2.1
  have hlip := heta.2.2.2.2.2.2.1
  have multipliers := heta.2.2.2.2.2.2.2
  refine multipliers.elim ?_
  intro M hM
  refine ⟨eta, hsmooth, hrange, hone, hcompact, hsupport, hsupport', hlip, ?_⟩
  intro a b hab Ω hΩ lambda Lambda K hK hlambda hLambda u hu hzero hTail2 I E
  let : NormedAddCommGroup (HsZero d s E) := inferInstance
  let : InnerProductSpace ℝ (HsZero d s E) := inferInstance
  have paths := hM.2 a b hab Ω hΩ lambda Lambda K hK hlambda hLambda
    u hu hzero hTail2
  refine paths.elim ?_
  intro M_E afterM
  refine afterM.elim ?_
  intro W afterW
  refine afterW.elim ?_
  intro U afterU
  refine afterU.elim ?_
  intro h data
  have hME := data.2.1
  have hWrep := data.2.2.1
  have hcont := data.2.2.2.2.2.1
  have hcompat := data.2.2.2.2.2.2.1
  have htrace : ∀ᵐ t ∂volume.restrict I,
      (h t : Space d → ℝ) =ᵐ[volume.restrict E]
        (fun x => eta x * u (t, x)) := by
    filter_upwards [hcompat, hWrep] with t ht hw
    have hLp : h t = HsZero.toL2Domain s E (((W : ℝ → HsZero d s E) t)) := ht
    have hpoint : (h t : Space d → ℝ) =ᵐ[volume.restrict E]
        (HsZero.toL2Domain s E (((W : ℝ → HsZero d s E) t)) : Space d → ℝ) :=
      Filter.Eventually.of_forall fun x =>
        congrArg (fun z : Lp ℝ 2 (volume.restrict E) => z x) hLp
    exact hpoint.trans ((LpToLpRestrictCLM_coeFn ℝ E
      (Hs.toL2 s (((W : ℝ → HsZero d s E) t) : Hs d s))).trans
        (hw.filter_mono (ae_mono Measure.restrict_le_self)))
  refine ⟨h, hcont, htrace, ?_⟩
  intro k hk
  have levels := publicWeak_givenCutoff_homogeneous_positiveLevel_balance_all_endpoints
    hd hs0 hs1 a b hab Ω hΩ x₀ R
    ((rho + theta) / 2) theta sigma hR hhalfSigma hsigmaR
    hr₀ hr₀theta hthetas eta hsmooth hrange hsupport
    (Real.toNNReal (Cchi / (sigma - rho))) hlip
    K hK hlambda hLambda u hu hzero hTail2 M_E hME h hcont htrace k hk
  refine levels.elim ?_
  intro cE afterC
  refine afterC.elim ?_
  intro hlevel afterLevel
  refine afterLevel.elim ?_
  intro P pdata
  rcases pdata with ⟨hcE, hlevelEq, hlevelCont, hshift, hpositive,
    hPrep, hPdomain, hpair, hform, hsource, hbalance⟩
  have weighted := physicalEnergyBalance_weighted_identity hab.le E
    (hΩ.inter Metric.isOpen_ball).measurableSet
    (fun t => positivePartPotential (hlevel t))
    (fun t => energyForm K t (fun x => u (t, x))
      (fun x => eta x ^ 2 * levelPositivePart k (u (t, x))))
    (fun z => (0 : SpaceTime d → ℝ) z * (eta z.2 ^ 2 * levelPositivePart k (u z)))
    hform hsource hbalance
  exact ⟨cE, hlevel, P, hcE, hlevelEq, hlevelCont, hshift, hpositive,
    hPrep, hPdomain, hpair, hform, hsource, weighted.1, weighted.2⟩

end MathLeanDirichletHeatKernelBounds.Internal.Interior
