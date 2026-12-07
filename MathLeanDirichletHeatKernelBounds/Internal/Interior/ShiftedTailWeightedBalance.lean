/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Interior.ShiftedTailCancellation
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.WeightedEnergyBalance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Kassmann2024-v2-main.tex:736--794.
Actual weighted modified-level cancellation. The continuous positive L2 trace
supplies the endpoint potential. Every density and the all-subinterval closed
balance come from the actual original weak-solution factory. No strong time
derivative of the solution or endpoint vanishing of the weight is required.
-/

@[expose] public section
noncomputable section
namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open MeasureTheory Set Filter
open MathLeanDirichletHeatKernelBounds.Internal
open MathLeanDirichletHeatKernelBounds.Internal.Variational
open scoped ENNReal NNReal Topology Interval

/-- Private scalar calculation, applied below only to the actual PDE output.
The identity holds for every smooth weight; nonnegativity is used only to
integrate the actual pointwise coercivity inequality. -/
private theorem shifted_tail_weighted_scalar
    {c e alpha nu beta : ℝ} (hce : c ≤ e)
    (P F Z D M A : ℝ → ℝ)
    (hF : IntervalIntegrable F volume c e)
    (hZ : IntervalIntegrable Z volume c e)
    (hD : IntervalIntegrable D volume c e)
    (hM : IntervalIntegrable M volume c e)
    (hA : IntervalIntegrable A volume c e)
    (hclosed : ∀ t ∈ uIcc c e,
      IntervalIntegrable F volume c t ∧
      IntervalIntegrable Z volume c t ∧
      P t - P c + (∫ τ in c..t, F τ) = -(∫ τ in c..t, Z τ))
    (hpoint : ∀ᵐ t ∂volume.restrict (Ioo c e),
      alpha * D t ≤ F t + nu * M t + beta * A t + Z t)
    (chi : ℝ → ℝ) (hchi : ContDiff ℝ 1 chi) :
    IntervalIntegrable (fun t => chi t * F t) volume c e ∧
    IntervalIntegrable (fun t => chi t * Z t) volume c e ∧
    IntervalIntegrable (fun t => chi t * D t) volume c e ∧
    IntervalIntegrable (fun t => chi t * M t) volume c e ∧
    IntervalIntegrable (fun t => chi t * A t) volume c e ∧
    IntervalIntegrable (fun t => deriv chi t * P t) volume c e ∧
    chi e * P e - chi c * P c + (∫ t in c..e, chi t * F t) =
      (∫ t in c..e, deriv chi t * P t) - (∫ t in c..e, chi t * Z t) ∧
    ((∀ t ∈ Icc c e, 0 ≤ chi t) →
      chi e * P e - chi c * P c + alpha * (∫ t in c..e, chi t * D t) ≤
        (∫ t in c..e, deriv chi t * P t) +
          nu * (∫ t in c..e, chi t * M t) +
          beta * (∫ t in c..e, chi t * A t)) := by
  let density : ℝ → ℝ := fun t => -(F t + Z t)
  have hDensity : IntervalIntegrable density volume c e := (hF.add hZ).neg
  have hPrimitive : ∀ t ∈ uIcc c e,
      P t = P c + ∫ τ in c..t, density τ := by
    intro t ht
    obtain ⟨hFt, hZt, hbal⟩ := hclosed t ht
    change P t = P c + ∫ τ in c..t, -(F τ + Z τ)
    rw [intervalIntegral.integral_neg, intervalIntegral.integral_add hFt hZt]
    linarith only [hbal]
  have hWF := hF.continuousOn_mul hchi.continuous.continuousOn
  have hWZ := hZ.continuousOn_mul hchi.continuous.continuousOn
  have hWD := hD.continuousOn_mul hchi.continuous.continuousOn
  have hWM := hM.continuousOn_mul hchi.continuous.continuousOn
  have hWA := hA.continuousOn_mul hchi.continuous.continuousOn
  obtain ⟨hDerivP, _, hweighted⟩ :=
    energyBalance_weighted_identity P density hDensity hPrimitive chi hchi
  have hDensityEq : (fun t => chi t * density t) =
      (fun t => -(chi t * F t + chi t * Z t)) := by
    funext t
    dsimp only [density]
    ring
  rw [hDensityEq, intervalIntegral.integral_neg,
    intervalIntegral.integral_add hWF hWZ] at hweighted
  have hidentity : chi e * P e - chi c * P c + (∫ t in c..e, chi t * F t) =
      (∫ t in c..e, deriv chi t * P t) - (∫ t in c..e, chi t * Z t) := by
    linarith only [hweighted]
  refine And.intro hWF (And.intro hWZ (And.intro hWD
    (And.intro hWM (And.intro hWA (And.intro hDerivP (And.intro hidentity ?_))))))
  intro hchiNonneg
  have hweightedPoint : ∀ᵐ t ∂volume.restrict (Ioo c e),
      alpha * (chi t * D t) ≤ chi t * F t + nu * (chi t * M t) +
        beta * (chi t * A t) + chi t * Z t := by
    filter_upwards [hpoint, ae_restrict_mem (μ := volume) measurableSet_Ioo]
      with t ht htime
    have hmul := mul_le_mul_of_nonneg_left ht
      (hchiNonneg t (Ioo_subset_Icc_self htime))
    calc
      alpha * (chi t * D t) = chi t * (alpha * D t) := by ring
      _ ≤ chi t * (F t + nu * M t + beta * A t + Z t) := hmul
      _ = chi t * F t + nu * (chi t * M t) +
          beta * (chi t * A t) + chi t * Z t := by ring
  have hLeft : IntervalIntegrable (fun t => alpha * (chi t * D t)) volume c e :=
    hWD.const_mul alpha
  have hRight : IntervalIntegrable (fun t => chi t * F t +
      nu * (chi t * M t) + beta * (chi t * A t) + chi t * Z t) volume c e :=
    ((hWF.add (hWM.const_mul nu)).add (hWA.const_mul beta)).add hWZ
  have hInt := integral_mono_ae
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hce).1 hLeft)
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hce).1 hRight) hweightedPoint
  have hIntInterval :
      (∫ t in c..e, alpha * (chi t * D t)) ≤
        ∫ t in c..e, chi t * F t + nu * (chi t * M t) +
          beta * (chi t * A t) + chi t * Z t := by
    simpa only [intervalIntegral.integral_of_le hce,
      integral_Ioc_eq_integral_Ioo] using hInt
  have hSum : (∫ t in c..e, chi t * F t + nu * (chi t * M t) +
      beta * (chi t * A t) + chi t * Z t) =
      (∫ t in c..e, chi t * F t) + nu * (∫ t in c..e, chi t * M t) +
        beta * (∫ t in c..e, chi t * A t) + (∫ t in c..e, chi t * Z t) := by
    rw [intervalIntegral.integral_add
        ((hWF.add (hWM.const_mul nu)).add (hWA.const_mul beta)) hWZ,
      intervalIntegral.integral_add (hWF.add (hWM.const_mul nu)) (hWA.const_mul beta),
      intervalIntegral.integral_add hWF (hWM.const_mul nu)]
    simp only [intervalIntegral.integral_const_mul]
  rw [intervalIntegral.integral_const_mul, hSum] at hIntInterval
  -- The exact same exterior density Z cancels, with coefficient one.
  linarith only [hIntInterval, hidentity]

/-- Actual original weak-solution weighted modified-level cancellation.
Constants/cutoffs precede the kernel and solution; the common continuous
localized trace precedes every level and weight. The identity allows signed
weights. Coercivity requires nonnegativity only on the chosen closed interval.
All six weighted densities are genuinely interval integrable. -/
theorem publicWeak_original_shiftedTail_weighted_cancelled_balance_exists
    {d : ℕ} (hd : 0 < d) {s lambda Lambda : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hds : 2 * s < (d : ℝ))
    (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda) :
    ∃ Cchi : ℝ, 0 < Cchi ∧ ∃ Cstatic : ℝ, 0 < Cstatic ∧
    ∀ rho sigma : ℝ, 1 / 2 ≤ rho → rho < sigma → sigma ≤ 3 / 4 →
    let theta := (rho + 3 * sigma) / 4
    let E := (univ : Set (Space d)) ∩ Metric.ball (0 : Space d) theta
    ∃ eta : Space d → ℝ,
      ContDiff ℝ (↑(⊤ : ℕ∞)) eta ∧
      (∀ x, eta x ∈ Icc (0 : ℝ) 1) ∧
      (∀ x ∈ Metric.closedBall 0 rho, eta x = 1) ∧
      HasCompactSupport eta ∧
      tsupport eta ⊆ Metric.ball 0 ((rho + theta) / 2) ∧
      tsupport eta ⊆ Metric.ball 0 ((rho + sigma) / 2) ∧
      LipschitzWith (Real.toNNReal (Cchi / (sigma - rho))) eta ∧
    ∀ (K : Kernel d), IsEllipticKernel s lambda Lambda K →
    ∀ (u : SpaceTime d → ℝ),
      IsWeakSolution s K (Ioo (-1) 0) (Metric.ball 0 (16 / 7)) u (fun _ => 0) →
      (∀ᵐ z ∂volume.restrict (Ioo (-1) 0 ×ˢ (univ : Set (Space d))), 0 ≤ u z) →
    ∀ pTail : ℝ≥0∞, 2 ≤ pTail →
      tailTimeNorm pTail (Ioo (-1) 0) s (8 / 7) 0 u < ∞ →
    let I := Ioo (-1 : ℝ) 0
    let T : ℝ → ℝ := fun t => (tail s 1 0 u t).toReal
    let H : ℝ → ℝ := fun t => Cstatic * ∫ τ in (-1 : ℝ)..t, T τ
    let v : SpaceTime d → ℝ := fun z => u z - H z.1
    ContinuousOn H (Icc (-1) 0) ∧
    (∀ t ∈ Icc (-1) 0, 0 ≤ H t) ∧
    (∀ᵐ t ∂volume.restrict I, tail s 1 0 u t < ∞) ∧
    MemLp T 2 (volume.restrict I) ∧
    ∃ h : ℝ → Lp ℝ 2 (volume.restrict E),
      ContinuousOn h (Icc (-1) 0) ∧
      (∀ᵐ t ∂volume.restrict I, (h t : Space d → ℝ) =ᵐ[volume.restrict E]
        (fun x => eta x * v (t, x))) ∧
    ∀ k : ℝ, 0 ≤ k →
    ∃ (cE : Lp ℝ 2 (volume.restrict E))
      (hlevel : ℝ → Lp ℝ 2 (volume.restrict E)),
      (cE : Space d → ℝ) =ᵐ[volume.restrict E] (fun x => k * eta x) ∧
      hlevel = (fun t => h t - cE) ∧
      ContinuousOn hlevel (Icc (-1) 0) ∧
      (∀ᵐ t ∂volume.restrict I,
        (positivePartL2 (hlevel t) : Space d → ℝ) =ᵐ[volume.restrict E]
          (fun x => eta x * levelPositivePart k (v (t, x)))) ∧
      (∀ t ∈ Icc (-1) 0, 0 ≤ H t + k) ∧
      (∀ t x, levelPositivePart (H t + k) (u (t, x)) =
        levelPositivePart k (v (t, x))) ∧
      (∀ᵐ t ∂volume.restrict I,
        MemHs s (fun x => eta x * levelPositivePart k (v (t, x))) ∧
        MemHs s (fun x => eta x ^ 2 * levelPositivePart k (v (t, x))) ∧
        Integrable (energyIntegrand K t (fun x => u (t, x))
          (fun x => eta x ^ 2 * levelPositivePart k (v (t, x)))) volume ∧
        fractionalEnergy s univ univ
          (fun x => eta x * levelPositivePart k (v (t, x))) < ∞ ∧
        (lambda / 2) * (fractionalEnergy s univ univ
          (fun x => eta x * levelPositivePart k (v (t, x)))).toReal ≤
          energyForm K t (fun x => u (t, x))
            (fun x => eta x ^ 2 * levelPositivePart k (v (t, x))) +
          Cstatic * (sigma - rho) ^ (-2 * s) *
            (∫ x in Metric.ball 0 sigma, levelPositivePart k (v (t, x)) ^ 2) +
          Cstatic * (sigma - rho) ^ (-((d : ℝ) + 2 * s)) *
            ((∫ x in Metric.ball 0 sigma, levelPositivePart k (v (t, x))) *
              (∫ x in Metric.ball 0 1, u (t, x))) +
          Cstatic * T t * (∫ x in Metric.ball 0 sigma,
            eta x ^ 2 * levelPositivePart k (v (t, x)))) ∧
      Integrable (fun t => energyForm K t (fun x => u (t, x))
        (fun x => eta x ^ 2 * levelPositivePart k (v (t, x)))) (volume.restrict I) ∧
      Integrable (fun t => (fractionalEnergy s univ univ
        (fun x => eta x * levelPositivePart k (v (t, x)))).toReal) (volume.restrict I) ∧
      Integrable (fun t => ∫ x in Metric.ball 0 sigma,
        levelPositivePart k (v (t, x)) ^ 2) (volume.restrict I) ∧
      Integrable (fun t => (∫ x in Metric.ball 0 sigma, levelPositivePart k (v (t, x))) *
        (∫ x in Metric.ball 0 1, u (t, x))) (volume.restrict I) ∧
      Integrable (fun t => Cstatic * T t * (∫ x in Metric.ball 0 sigma,
        eta x ^ 2 * levelPositivePart k (v (t, x)))) (volume.restrict I) ∧
      Integrable (fun z => (-Cstatic * T z.1) *
        (eta z.2 ^ 2 * levelPositivePart k (v z))) (volume.restrict (I ×ˢ E)) ∧
      AbsolutelyContinuousOnInterval (fun t => positivePartPotential (hlevel t)) (-1) 0 ∧
      let P : ℝ → ℝ := fun t => positivePartPotential (hlevel t)
      let F : ℝ → ℝ := fun t => energyForm K t (fun x => u (t, x))
        (fun x => eta x ^ 2 * levelPositivePart k (v (t, x)))
      let Z : ℝ → ℝ := fun t => Cstatic * T t * (∫ x in Metric.ball 0 sigma,
        eta x ^ 2 * levelPositivePart k (v (t, x)))
      let D : ℝ → ℝ := fun t => (fractionalEnergy s univ univ
        (fun x => eta x * levelPositivePart k (v (t, x)))).toReal
      let M : ℝ → ℝ := fun t => ∫ x in Metric.ball 0 sigma,
        levelPositivePart k (v (t, x)) ^ 2
      let A : ℝ → ℝ := fun t =>
        (∫ x in Metric.ball 0 sigma, levelPositivePart k (v (t, x))) *
          (∫ x in Metric.ball 0 1, u (t, x))
      ∀ c e : ℝ, c ∈ Icc (-1) 0 → e ∈ Icc (-1) 0 → c ≤ e →
      ∀ chi : ℝ → ℝ, ContDiff ℝ 1 chi →
        IntervalIntegrable (fun t => chi t * F t) volume c e ∧
        IntervalIntegrable (fun t => chi t * Z t) volume c e ∧
        IntervalIntegrable (fun t => chi t * D t) volume c e ∧
        IntervalIntegrable (fun t => chi t * M t) volume c e ∧
        IntervalIntegrable (fun t => chi t * A t) volume c e ∧
        IntervalIntegrable (fun t => deriv chi t * P t) volume c e ∧
        chi e * P e - chi c * P c + (∫ t in c..e, chi t * F t) =
          (∫ t in c..e, deriv chi t * P t) - (∫ t in c..e, chi t * Z t) ∧
        ((∀ t ∈ Icc c e, 0 ≤ chi t) →
          chi e * P e - chi c * P c +
            (lambda / 2) * (∫ t in c..e, chi t * D t) ≤
              (∫ t in c..e, deriv chi t * P t) +
                Cstatic * (sigma - rho) ^ (-2 * s) * (∫ t in c..e, chi t * M t) +
                Cstatic * (sigma - rho) ^ (-((d : ℝ) + 2 * s)) *
                  (∫ t in c..e, chi t * A t)) := by
  obtain ⟨Cchi, hCchi, Cstatic, hCstatic, hfamily⟩ :=
    publicWeak_original_shiftedTail_cancelled_balance_exists
      hd hs0 hs1 hds hlambda hLambda
  refine ⟨Cchi, hCchi, Cstatic, hCstatic, ?_⟩
  intro rho sigma hrho hrs hsigma theta E
  obtain ⟨eta, hsmooth, hrange, hone, hcompact, hsupp, hsupp', hlip, hpaths⟩ :=
    hfamily rho sigma hrho hrs hsigma
  refine ⟨eta, hsmooth, hrange, hone, hcompact, hsupp, hsupp', hlip, ?_⟩
  intro K hK u hu hu0 pTail hpTail htail I T H v
  obtain ⟨hHcont, hH0, hTfin, hT2, h, hhcont, hhrep, hlevels⟩ :=
    hpaths K hK u hu hu0 pTail hpTail htail
  refine ⟨hHcont, hH0, hTfin, hT2, h, hhcont, hhrep, ?_⟩
  intro k hk
  obtain ⟨cE, hlevel, hcE, hlevelEq, hlevelCont, hpositive, hlevel0, hlevelAlgebra,
      hrefined, hF, hD, hM, hA, hZ, hsource, hAC, hclosed⟩ := hlevels k hk
  -- E remains literally univ intersect ball, including all dependent Lp types.
  refine ⟨cE, hlevel, hcE, hlevelEq, hlevelCont, hpositive, hlevel0, hlevelAlgebra,
    hrefined, hF, hD, hM, hA, hZ, hsource, hAC, ?_⟩
  intro P F Z D M A c e hc he hce chi hchi
  obtain ⟨hFI, hDI, hMI, hAI, hZI, _, _⟩ := hclosed c e hc he hce
  have hPrimitiveBalances : ∀ t ∈ uIcc c e,
      IntervalIntegrable F volume c t ∧
      IntervalIntegrable Z volume c t ∧
      P t - P c + (∫ τ in c..t, F τ) = -(∫ τ in c..t, Z τ) := by
    intro t ht
    have ht' : t ∈ Icc c e := by simpa only [uIcc_of_le hce] using ht
    have htGlobal : t ∈ Icc (-1 : ℝ) 0 :=
      ⟨hc.1.trans ht'.1, ht'.2.trans he.2⟩
    obtain ⟨hFt, _, _, _, hZt, hbal, _⟩ := hclosed c t hc htGlobal ht'.1
    exact And.intro hFt (And.intro hZt hbal)
  have hsub : Ioo c e ⊆ Ioo (-1 : ℝ) 0 :=
    fun t ht => ⟨lt_of_le_of_lt hc.1 ht.1, lt_of_lt_of_le ht.2 he.2⟩
  have hpoint : ∀ᵐ t ∂volume.restrict (Ioo c e),
      (lambda / 2) * D t ≤ F t +
        Cstatic * (sigma - rho) ^ (-2 * s) * M t +
        Cstatic * (sigma - rho) ^ (-((d : ℝ) + 2 * s)) * A t + Z t :=
    ae_restrict_of_ae_restrict_of_subset hsub
      (hrefined.mono (fun _ ht => ht.2.2.2.2))
  exact shifted_tail_weighted_scalar hce P F Z D M A
    hFI hZI hDI hMI hAI hPrimitiveBalances hpoint chi hchi

end MathLeanDirichletHeatKernelBounds.Internal.Interior
