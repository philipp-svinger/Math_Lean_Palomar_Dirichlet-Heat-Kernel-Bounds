/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Interior.NestedHomogeneousPositiveCoerciveBalance
import MathLeanDirichletHeatKernelBounds.Internal.Interior.UnitPositiveCutoffData
import MathLeanDirichletHeatKernelBounds.Internal.Interior.PositiveWeightedEndpoint
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.WeakSolutionTransport
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.WeightedParabolicEnergy
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Estimates.NestedTimeCutoff
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The actual unit-cylinder homogeneous positive-level testing estimate.
The physical mass and ordinary-tail terms are retained. The zero forcing is
eliminated from the literal energy balance inside the proof. -/

@[expose] public section
noncomputable section
namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open MeasureTheory Set Filter
open MathLeanDirichletHeatKernelBounds.Internal
open MathLeanDirichletHeatKernelBounds.Internal.Variational
open scoped Topology ENNReal NNReal Interval InnerProductSpace

private theorem unitHomogeneousRaw_potential {d : ℕ} {D : Set (Space d)}
    (h : Lp ℝ 2 (volume.restrict D)) :
    ‖positivePartL2 h‖ ^ 2 / 2 = positivePartPotential h := by
  rw [positivePartPotential]
  ring

private theorem unitHomogeneousRaw_weighted_potential {d : ℕ} {D : Set (Space d)}
    (c : ℝ) (h : Lp ℝ 2 (volume.restrict D)) :
    c * ‖positivePartL2 h‖ ^ 2 / 2 = c * positivePartPotential h := by
  rw [mul_div_assoc, unitHomogeneousRaw_potential]

private theorem unitHomogeneousRaw_scalar (lambda D X Y : ℝ) (hlambda : 0 < lambda)
    (hX : X ≤ D) (hY : (lambda / 2) * Y ≤ D) :
    2 * X + Y ≤ (2 + 2 / lambda) * D := by
  have hhalf : 0 < lambda / 2 := by positivity
  have hy : Y ≤ D / (lambda / 2) :=
    (le_div_iff₀ hhalf).2 (by linarith only [hY])
  have hquot : D / (lambda / 2) = (2 / lambda) * D := by
    field_simp [hlambda.ne']
  rw [hquot] at hy
  calc
    2 * X + Y ≤ 2 * D + (2 / lambda) * D :=
      add_le_add (mul_le_mul_of_nonneg_left hX (by norm_num)) hy
    _ = (2 + 2 / lambda) * D := by ring

private abbrev UnitHomogeneousRawFlow {d : ℕ}
    (s a rho sigma Cnear lambda Lambda : ℝ) (K : Kernel d)
    (eta : Space d → ℝ) (u : SpaceTime d → ℝ) (E : Set (Space d)) (I : Set ℝ) : Prop :=
  ∃ h : ℝ → Lp ℝ 2 (volume.restrict E),
    ContinuousOn h (Icc a 0) ∧
    (∀ᵐ t ∂volume.restrict I,
      (h t : Space d → ℝ) =ᵐ[volume.restrict E]
        (fun x => eta x * u (t, x))) ∧
    ∀ k : ℝ, 0 ≤ k →
    ∃ (cE : Lp ℝ 2 (volume.restrict E))
      (hlevel : ℝ → Lp ℝ 2 (volume.restrict E))
      (P : ParabolicEnergy d s E I),
      (cE : Space d → ℝ) =ᵐ[volume.restrict E] (fun x => k * eta x) ∧
      hlevel = (fun t => h t - cE) ∧
      ContinuousOn hlevel (Icc a 0) ∧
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
      Integrable (fun z => (0 : SpaceTime d → ℝ) z * (eta z.2 ^ 2 * levelPositivePart k (u z)))
        (volume.restrict (I ×ˢ E)) ∧
      (∀ᵐ t ∂volume.restrict I,
        fractionalEnergy s univ univ
          (fun x => eta x * levelPositivePart k (u (t, x))) < ∞) ∧
      Integrable (fun t => (fractionalEnergy s univ univ
        (fun x => eta x * levelPositivePart k (u (t, x)))).toReal)
        (volume.restrict I) ∧
      Integrable (fun t => ∫ x in Metric.ball (0 : Space d) sigma,
        levelPositivePart k (u (t, x)) ^ 2) (volume.restrict I) ∧
      Integrable (fun t => (∫ x in Metric.ball (0 : Space d) sigma,
        |levelPositivePart k (u (t, x))|) *
        ((1 / 2 : ℝ) ^ (-2 * s) * (tail s (1 / 2 : ℝ) (0 : Space d) u t).toReal))
        (volume.restrict I) ∧
      AbsolutelyContinuousOnInterval
        (fun t => positivePartPotential (hlevel t)) a 0 ∧
      (∀ c e : ℝ, c ∈ Icc a 0 → e ∈ Icc a 0 → c ≤ e →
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
              chi z.1 * ((0 : SpaceTime d → ℝ) z * (eta z.2 ^ 2 * levelPositivePart k (u z)))) ∧
      ∀ c e : ℝ, c ∈ Icc a 0 → e ∈ Icc a 0 → c ≤ e →
        ∀ chi : ℝ → ℝ, ContDiff ℝ 1 chi →
        (∀ t ∈ Icc c e, 0 ≤ chi t) →
        IntervalIntegrable (fun t => chi t *
          (fractionalEnergy s univ univ
            (fun x => eta x * levelPositivePart k (u (t, x)))).toReal)
          volume c e ∧
        IntervalIntegrable (fun t => chi t *
          (∫ x in Metric.ball (0 : Space d) sigma, levelPositivePart k (u (t, x)) ^ 2))
          volume c e ∧
        IntervalIntegrable (fun t => chi t *
          ((∫ x in Metric.ball (0 : Space d) sigma, |levelPositivePart k (u (t, x))|) *
            ((1 / 2 : ℝ) ^ (-2 * s) * (tail s (1 / 2 : ℝ) (0 : Space d) u t).toReal)))
          volume c e ∧
        chi e * positivePartPotential (hlevel e) -
            chi c * positivePartPotential (hlevel c) +
            (lambda / 2) * (∫ t in c..e, chi t *
              (fractionalEnergy s univ univ
                (fun x => eta x * levelPositivePart k (u (t, x)))).toReal) ≤
          (∫ t in c..e, deriv chi t * positivePartPotential (hlevel t)) +
            Cnear * Lambda * (sigma - rho) ^ (-2 * s) *
              (∫ t in c..e, chi t *
                (∫ x in Metric.ball (0 : Space d) sigma, levelPositivePart k (u (t, x)) ^ 2)) +
            Lambda * (2 * sigma / (sigma - rho)) ^ ((d : ℝ) + 2 * s) *
              (∫ t in c..e, chi t *
                ((∫ x in Metric.ball (0 : Space d) sigma, |levelPositivePart k (u (t, x))|) *
                  ((1 / 2 : ℝ) ^ (-2 * s) * (tail s (1 / 2 : ℝ) (0 : Space d) u t).toReal))) +
            ∫ z in Ioo c e ×ˢ E,
              chi z.1 * ((0 : SpaceTime d → ℝ) z * (eta z.2 ^ 2 * levelPositivePart k (u z)))

private theorem unitHomogeneousRaw_endpoint
    {d : ℕ} {a lambda Ac Bc : ℝ} {E : Set (Space d)}
    (hab : a ≤ 0) (hlambda : 0 < lambda) (hAc : 0 ≤ Ac) (hBc : 0 ≤ Bc)
    (zeta : ℝ → ℝ) (hzeta : ContDiff ℝ (↑(⊤ : ℕ∞)) zeta)
    (hzrange : ∀ t, zeta t ∈ Icc (0 : ℝ) 1) (hza : zeta a = 0)
    (hlevel : ℝ → Lp ℝ 2 (volume.restrict E)) (hcont : ContinuousOn hlevel (Icc a 0))
    (energy mass far : ℝ → ℝ)
    (henergyInt : IntegrableOn energy (Ioo a 0) volume)
    (hmassInt : IntegrableOn mass (Ioo a 0) volume)
    (hfarInt : IntegrableOn far (Ioo a 0) volume)
    (hE0 : ∀ t ∈ Icc a 0, 0 ≤ energy t) (hM0 : ∀ t ∈ Icc a 0, 0 ≤ mass t)
    (hT0 : ∀ t ∈ Icc a 0, 0 ≤ far t) :
    let chi := fun t => zeta t ^ 2
    let X := traceWeightedSup a 0 zeta (fun t => positivePartL2 (hlevel t))
    let Y := ∫ t in a..0, chi t * energy t
    let D := (∫ t in a..0, |deriv chi t| * positivePartPotential (hlevel t)) +
      Ac * (∫ t in a..0, chi t * mass t) + Bc * (∫ t in a..0, chi t * far t)
    (∀ e ∈ Icc a 0,
      chi e * positivePartPotential (hlevel e) - chi a * positivePartPotential (hlevel a) +
          (lambda / 2) * (∫ t in a..e, chi t * energy t) ≤
        (∫ t in a..e, deriv chi t * positivePartPotential (hlevel t)) +
          Ac * (∫ t in a..e, chi t * mass t) + Bc * (∫ t in a..e, chi t * far t) +
          (∫ z in Ioo a e ×ˢ E, chi z.1 * (0 : SpaceTime d → ℝ) z)) →
    0 ≤ D ∧ X ≤ D ∧ (lambda / 2) * Y ≤ D ∧
      IntervalIntegrable (fun t => chi t * energy t) volume a 0 := by
  intro chi X Y D hcoercive
  let hplus := fun t => positivePartL2 (hlevel t)
  let F : ℝ → ℝ := fun _ => 0
  have hbalance : ∀ e ∈ Icc a 0,
      zeta e ^ 2 * ‖hplus e‖ ^ 2 / 2 - zeta a ^ 2 * ‖hplus a‖ ^ 2 / 2 +
          (lambda / 2) * (∫ t in a..e, chi t * energy t) ≤
        (∫ t in a..e, deriv chi t * (‖hplus t‖ ^ 2 / 2)) +
          Ac * (∫ t in a..e, chi t * mass t) +
          Bc * (∫ t in a..e, chi t * far t) +
          ∫ t in a..e, chi t * F t := by
    intro e he
    have hc' := hcoercive e he
    have hsourceZero :
        (∫ z in Ioo a e ×ˢ E,
          chi z.1 * ((0 : SpaceTime d → ℝ) z)) = 0 := by
      simp only [Pi.zero_apply, mul_zero, integral_zero]
    rw [hsourceZero] at hc'
    simpa only [chi, hplus, F, mul_zero,
      intervalIntegral.integral_zero, add_zero,
      unitHomogeneousRaw_weighted_potential,
      unitHomogeneousRaw_potential] using hc'
  have hplusCont : ContinuousOn hplus (Icc a 0) :=
    positivePartL2_continuous.comp_continuousOn hcont
  have endpoint := positiveWeightedEndpoint_sup_energy_le a 0 hab hplus hplusCont
    zeta (hzeta.of_le (by simp)) hzrange hza (lambda / 2) Ac Bc
    (by positivity) hAc hBc energy mass far F henergyInt hmassInt hfarInt
    (by exact integrableOn_zero)
    hE0 hM0 hT0 hbalance
  have hEndpoint : 0 ≤ D ∧ X ≤ D ∧ (lambda / 2) * Y ≤ D ∧
      IntervalIntegrable (fun t => chi t * energy t) volume a 0 := by
    simpa only [D, X, Y, hplus, F, mul_zero, abs_zero,
      intervalIntegral.integral_zero, add_zero,
      unitHomogeneousRaw_potential] using endpoint
  exact hEndpoint

private theorem unitHomogeneousRaw_energy_budget
    {d : ℕ} {s a lambda D : ℝ} {E : Set (Space d)} (hab : a ≤ 0)
    (hlambda : 0 < lambda) (zeta : ℝ → ℝ) (hzeta : Continuous zeta)
    (hplus : ℝ → Lp ℝ 2 (volume.restrict E))
    (hplusCont : ContinuousOn hplus (Icc a 0)) (v : SpaceTime d → ℝ) :
    let I := Ioo a 0
    let chi := fun t => zeta t ^ 2
    let energy := fun t => (fractionalEnergy s univ univ (fun x => v (t, x))).toReal
    let X := traceWeightedSup a 0 zeta hplus
    let Y := ∫ t in a..0, chi t * energy t
    (∀ᵐ t ∂volume.restrict I, fractionalEnergy s univ univ (fun x => v (t, x)) < ∞) →
    IntervalIntegrable (fun t => chi t * energy t) volume a 0 →
    X ≤ D → (lambda / 2) * Y ≤ D →
    (mixedLpNorm ∞ 2 I univ (fun z => zeta z.1 * v z)) ^ 2 ≤ ENNReal.ofReal (2 * X) →
    (mixedLpNorm ∞ 2 I univ (fun z => zeta z.1 * v z)) ^ 2 +
      (∫⁻ t in I, fractionalEnergy s univ univ (fun x => zeta t * v (t, x))) ≤
        ENNReal.ofReal ((2 + 2 / lambda) * D) := by
  intro I chi energy X Y henergyFinite hweighted hX hY hsingle
  have hweightedEnergyInt : Integrable (fun t => chi t * energy t) (volume.restrict I) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).1 hweighted
  have hEnergyEq :
      (∫⁻ t in I, fractionalEnergy s univ univ
        (fun x => zeta t * v (t, x))) = ENNReal.ofReal Y := by
    have hpoint :
        (fun t => fractionalEnergy s univ univ (fun x => zeta t * v (t, x))) =ᵐ[
          volume.restrict I] (fun t => ENNReal.ofReal (chi t * energy t)) := by
      filter_upwards [henergyFinite] with t ht
      rw [fractionalEnergy_smul, ENNReal.ofReal_mul (sq_nonneg (zeta t)),
        ENNReal.ofReal_toReal ht.ne]
    calc
      _ = ∫⁻ t in I, ENNReal.ofReal (chi t * energy t) := lintegral_congr_ae hpoint
      _ = ENNReal.ofReal (∫ t in I, chi t * energy t) :=
        (ofReal_integral_eq_lintegral_ofReal hweightedEnergyInt
          (Eventually.of_forall fun t =>
            mul_nonneg (sq_nonneg (zeta t)) ENNReal.toReal_nonneg)).symm
      _ = ENNReal.ofReal Y := by
        dsimp [Y]
        rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo]
  have hX0 : 0 ≤ X :=
    (traceWeightedSup_spec hab zeta hzeta hplus hplusCont).1
  have hY0 : 0 ≤ Y := intervalIntegral.integral_nonneg hab
    (fun t _ => mul_nonneg (sq_nonneg (zeta t)) ENNReal.toReal_nonneg)
  have hreal := unitHomogeneousRaw_scalar lambda D X Y hlambda
    hX hY
  have hbound :
      (mixedLpNorm ∞ 2 I univ (fun z => zeta z.1 * v z)) ^ 2 +
        (∫⁻ t in I, fractionalEnergy s univ univ
          (fun x => zeta t * v (t, x))) ≤ ENNReal.ofReal ((2 + 2 / lambda) * D) := by
    calc
      _ ≤ ENNReal.ofReal (2 * X) + ENNReal.ofReal Y := by
        rw [hEnergyEq]
        exact add_le_add hsingle le_rfl
      _ = ENNReal.ofReal (2 * X + Y) :=
        (ENNReal.ofReal_add (mul_nonneg (by norm_num) hX0) hY0).symm
      _ ≤ ENNReal.ofReal ((2 + 2 / lambda) * D) := ENNReal.ofReal_le_ofReal hreal
  exact hbound

private theorem unitHomogeneousRaw_test_flow
    {d : ℕ} {s a rho sigma Cnear lambda Lambda k : ℝ} {E : Set (Space d)}
    (hE : MeasurableSet E) (hab : a < 0) (hsigma0 : 0 < sigma) (hrs : rho < sigma)
    (hCnear : 0 ≤ Cnear) (hlambda : 0 < lambda) (hLambda0 : 0 ≤ Lambda) (hk : 0 < k)
    (K : Kernel d) (eta : Space d → ℝ) (u : SpaceTime d → ℝ)
    (zeta : ℝ → ℝ) (hzeta : ContDiff ℝ (↑(⊤ : ℕ∞)) zeta)
    (hzrange : ∀ t, zeta t ∈ Icc (0 : ℝ) 1) (hza : zeta a = 0) :
    let I := Ioo a 0
    UnitHomogeneousRawFlow s a rho sigma Cnear lambda Lambda K eta u E I →
    ∃ (hlevel : ℝ → Lp ℝ 2 (volume.restrict E))
      (P W : ParabolicEnergy d s E I),
      ContinuousOn hlevel (Icc a 0) ∧
      (∀ᵐ t ∂volume.restrict I,
        (hlevel t : Space d → ℝ) =ᵐ[volume.restrict E]
          (fun x => eta x * (u (t, x) - k))) ∧
      ParabolicEnergy.Represents P (fun z => eta z.2 * levelPositivePart k (u z)) ∧
      (∀ᵐ t ∂volume.restrict I,
        HsZero.toL2Domain s E (P.val.1 t) = positivePartL2 (hlevel t)) ∧
      ParabolicEnergy.Represents W
        (fun z => zeta z.1 * (eta z.2 * levelPositivePart k (u z))) ∧
      mixedLpNorm ∞ 2 I univ
        (fun z => zeta z.1 * (eta z.2 * levelPositivePart k (u z))) < ∞ ∧
      (∫⁻ t in I, fractionalEnergy s univ univ
        (fun x => zeta t * (eta x * levelPositivePart k (u (t, x))))) < ∞ ∧
      let D :=
        (∫ t in a..0, |deriv (fun t => zeta t ^ 2) t| *
          positivePartPotential (hlevel t)) +
        Cnear * Lambda * (sigma - rho) ^ (-2 * s) *
          (∫ t in a..0, zeta t ^ 2 *
            (∫ x in Metric.ball (0 : Space d) sigma,
              levelPositivePart k (u (t, x)) ^ 2)) +
        Lambda * (2 * sigma / (sigma - rho)) ^ ((d : ℝ) + 2 * s) *
          (∫ t in a..0, zeta t ^ 2 *
            ((∫ x in Metric.ball (0 : Space d) sigma,
              |levelPositivePart k (u (t, x))|) *
              ((1 / 2 : ℝ) ^ (-2 * s) *
                (tail s (1 / 2) (0 : Space d) u t).toReal)))
      0 ≤ D ∧
        (mixedLpNorm ∞ 2 I univ
          (fun z => zeta z.1 * (eta z.2 * levelPositivePart k (u z)))) ^ 2 +
          (∫⁻ t in I, fractionalEnergy s univ univ
            (fun x => zeta t * (eta x * levelPositivePart k (u (t, x))))) ≤
          ENNReal.ofReal ((2 + 2 / lambda) * D) := by
  intro I actual
  refine actual.elim ?_
  intro h actualSpec
  have levelData := actualSpec.2.2 k hk.le
  refine levelData.elim ?_
  intro cE afterC
  refine afterC.elim ?_
  intro hlevel afterH
  refine afterH.elim ?_
  intro P pdata
  have hcont : ContinuousOn hlevel (Icc a 0) := pdata.2.2.1
  have hshift : ∀ᵐ t ∂volume.restrict I,
      (hlevel t : Space d → ℝ) =ᵐ[volume.restrict E]
        (fun x => eta x * (u (t, x) - k)) := pdata.2.2.2.1
  have hPrep : ParabolicEnergy.Represents P
      (fun z => eta z.2 * levelPositivePart k (u z)) := pdata.2.2.2.2.2.1
  have hPdomain : ∀ᵐ t ∂volume.restrict I,
      HsZero.toL2Domain s E (P.val.1 t) = positivePartL2 (hlevel t) :=
    pdata.2.2.2.2.2.2.1
  have henergyFinite : ∀ᵐ t ∂volume.restrict I,
      fractionalEnergy s univ univ
        (fun x => eta x * levelPositivePart k (u (t, x))) < ∞ :=
    pdata.2.2.2.2.2.2.2.2.2.2.1
  have henergyInt : Integrable (fun t => (fractionalEnergy s univ univ
      (fun x => eta x * levelPositivePart k (u (t, x)))).toReal)
      (volume.restrict I) := pdata.2.2.2.2.2.2.2.2.2.2.2.1
  have hmassInt : Integrable (fun t => ∫ x in Metric.ball (0 : Space d) sigma,
      levelPositivePart k (u (t, x)) ^ 2) (volume.restrict I) :=
    pdata.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hfarInt : Integrable (fun t =>
      (∫ x in Metric.ball (0 : Space d) sigma, |levelPositivePart k (u (t, x))|) *
        ((1 / 2 : ℝ) ^ (-2 * s) * (tail s (1 / 2) (0 : Space d) u t).toReal))
      (volume.restrict I) := pdata.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  let v : SpaceTime d → ℝ := fun z => eta z.2 * levelPositivePart k (u z)
  let energy : ℝ → ℝ := fun t =>
    (fractionalEnergy s univ univ (fun x => v (t, x))).toReal
  let mass : ℝ → ℝ := fun t =>
    ∫ x in Metric.ball (0 : Space d) sigma, levelPositivePart k (u (t, x)) ^ 2
  let far : ℝ → ℝ := fun t =>
    (∫ x in Metric.ball (0 : Space d) sigma, |levelPositivePart k (u (t, x))|) *
      ((1 / 2 : ℝ) ^ (-2 * s) * (tail s (1 / 2) (0 : Space d) u t).toReal)
  let Ac : ℝ := Cnear * Lambda * (sigma - rho) ^ (-2 * s)
  let Bc : ℝ := Lambda * (2 * sigma / (sigma - rho)) ^ ((d : ℝ) + 2 * s)
  let chi : ℝ → ℝ := fun t => zeta t ^ 2
  let hplus : ℝ → Lp ℝ 2 (volume.restrict E) :=
    fun t => positivePartL2 (hlevel t)
  have hAc : 0 ≤ Ac := mul_nonneg (mul_nonneg hCnear hLambda0)
    (Real.rpow_nonneg (sub_pos.mpr hrs).le _)
  have hBc : 0 ≤ Bc := mul_nonneg hLambda0 (Real.rpow_nonneg (by positivity) _)
  have hchi : ContDiff ℝ 1 chi := (hzeta.of_le (by simp)).pow 2
  -- Specialize field 17 to the already named physical functions. The
  -- interval-integrability fields and zero spacetime source are retained.
  have hcoercive : ∀ c e : ℝ, c ∈ Icc a 0 → e ∈ Icc a 0 → c ≤ e →
      ∀ psi : ℝ → ℝ, ContDiff ℝ 1 psi → (∀ t ∈ Icc c e, 0 ≤ psi t) →
      IntervalIntegrable (fun t => psi t * energy t) volume c e ∧
      IntervalIntegrable (fun t => psi t * mass t) volume c e ∧
      IntervalIntegrable (fun t => psi t * far t) volume c e ∧
      psi e * positivePartPotential (hlevel e) -
          psi c * positivePartPotential (hlevel c) +
          (lambda / 2) * (∫ t in c..e, psi t * energy t) ≤
        (∫ t in c..e, deriv psi t * positivePartPotential (hlevel t)) +
          Ac * (∫ t in c..e, psi t * mass t) +
          Bc * (∫ t in c..e, psi t * far t) +
          ∫ z in Ioo c e ×ˢ E,
            psi z.1 * ((0 : SpaceTime d → ℝ) z *
              (eta z.2 ^ 2 * levelPositivePart k (u z))) :=
    pdata.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hzabs : ∀ t, |zeta t| ≤ 1 := fun t => by
    rw [abs_of_nonneg (hzrange t).1]
    exact (hzrange t).2
  let W : ParabolicEnergy d s E I :=
    EnergyIntersection.timeScalar P zeta hzeta.continuous.measurable hzabs
  have hWrep : ParabolicEnergy.Represents W (fun z => zeta z.1 * v z) :=
    parabolicEnergy_represents_timeScalar P v hPrep zeta
      hzeta.continuous.measurable hzabs
  have hAfin : mixedLpNorm ∞ 2 I univ (fun z => zeta z.1 * v z) < ∞ := by
    rw [EnergyIntersection.mixedNorm_eq (parabolicEnergyInclusion d s E) W hWrep]
    exact eNorm_lt_top
  have hEfin := parabolicEnergy_fractionalEnergy_lintegral_lt_top W
    (fun z => zeta z.1 * v z) hWrep
  have hsingle := positiveTrace_timecut_mixedNorm_sq_le
    hE hab.le P v hPrep hlevel hcont hPdomain
    zeta hzeta.continuous hzrange
  have hEndpoint := unitHomogeneousRaw_endpoint hab.le hlambda hAc hBc zeta hzeta hzrange hza
    hlevel hcont energy mass far henergyInt hmassInt hfarInt
    (fun _ _ => ENNReal.toReal_nonneg)
    (fun _ _ => integral_nonneg (fun _ => sq_nonneg _))
    (fun _ _ => mul_nonneg (integral_nonneg (fun _ => abs_nonneg _))
      (mul_nonneg (Real.rpow_nonneg (by norm_num) _) ENNReal.toReal_nonneg))
    (fun e he => by
      have hc := hcoercive a e (left_mem_Icc.mpr hab.le) he he.1 chi hchi
        (fun t _ => sq_nonneg (zeta t))
      simpa only [Pi.zero_apply, zero_mul] using hc.2.2.2)
  have hbound := unitHomogeneousRaw_energy_budget (s := s) hab.le hlambda zeta hzeta.continuous
    hplus (positivePartL2_continuous.comp_continuousOn hcont) v
    henergyFinite hEndpoint.2.2.2 hEndpoint.2.1 hEndpoint.2.2.1 hsingle
  exact ⟨hlevel, P, W, hcont, hshift, hPrep, hPdomain, hWrep, hAfin, hEfin,
    hEndpoint.1, hbound⟩

/-- Unit-cylinder positive-level testing for the original homogeneous PDE.
The geometric cutoffs and their constants are fixed before the PDE data and
level. The common trace, positive-level paths, actual mixed norm, and energy
bound are produced from that PDE for every `d > 0` and `0 < s < 1`. -/
theorem publicWeak_unit_homogeneous_positiveLevel_raw_energy_exists
    {d : ℕ} (hd : 0 < d) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    ∃ Cchi : ℝ, 0 < Cchi ∧ ∃ Cnear : ℝ, 0 < Cnear ∧
      Cnear = (Cchi ^ 2 + 1) *
        ((d : ℝ) * (volume : Measure (Space d)).real (Metric.ball (0 : Space d) 1) *
          ((2 - 2 * s)⁻¹ + (2 * s)⁻¹)) ∧
      ∃ Ctime : ℝ, 0 < Ctime ∧
      ∀ rho sigma : ℝ, 1 / 2 ≤ rho → rho < sigma → sigma ≤ 1 →
      ∃ (eta : Space d → ℝ) (zeta : ℝ → ℝ),
        ContDiff ℝ (↑(⊤ : ℕ∞)) eta ∧
        (∀ x, eta x ∈ Icc (0 : ℝ) 1) ∧
        (∀ x ∈ Metric.closedBall (0 : Space d) rho, eta x = 1) ∧
        HasCompactSupport eta ∧
        tsupport eta ⊆ Metric.ball (0 : Space d) ((rho + sigma) / 2) ∧
        LipschitzWith (Real.toNNReal (Cchi / (sigma - rho))) eta ∧
        ContDiff ℝ (↑(⊤ : ℕ∞)) zeta ∧ (∀ t, zeta t ∈ Icc (0 : ℝ) 1) ∧
        (∀ t, t ≤ -sigma ^ (2 * s) → zeta t = 0) ∧
        (∀ t, -rho ^ (2 * s) ≤ t → zeta t = 1) ∧
        (∀ t, |deriv zeta t| ≤ Ctime / (sigma - rho) ^ 2) ∧
      ∀ (Ω : Set (Space d)), IsOpen Ω → ∀ (lambda Lambda : ℝ) (K : Kernel d),
        IsEllipticKernel s lambda Lambda K → 0 < lambda → lambda ≤ Lambda →
      ∀ (u : SpaceTime d → ℝ),
        IsWeakSolution s K (Ioo (-1) 0) (Ω ∩ Metric.ball (0 : Space d) 1) u
          (0 : SpaceTime d → ℝ) →
        u =ᵐ[volume.restrict (Ioo (-1) 0 ×ˢ (Metric.ball (0 : Space d) 1 \ Ω))] 0 →
      ∀ k : ℝ, 0 < k →
        (∀ᵐ t ∂volume.restrict (Ioo (-1) 0),
          tail s (1 / 2) (0 : Space d) u t ≤ ENNReal.ofReal k) →
      let a := -sigma ^ (2 * s)
      let I := Ioo a 0
      let E := Ω ∩ Metric.ball (0 : Space d) ((rho + 3 * sigma) / 4)
      letI : NormedAddCommGroup (HsZero d s E) := inferInstance
      letI : InnerProductSpace ℝ (HsZero d s E) := inferInstance
      ∃ (hlevel : ℝ → Lp ℝ 2 (volume.restrict E))
        (P W : ParabolicEnergy d s E I),
        ContinuousOn hlevel (Icc a 0) ∧
        (∀ᵐ t ∂volume.restrict I,
          (hlevel t : Space d → ℝ) =ᵐ[volume.restrict E]
            (fun x => eta x * (u (t, x) - k))) ∧
        ParabolicEnergy.Represents P (fun z => eta z.2 * levelPositivePart k (u z)) ∧
        (∀ᵐ t ∂volume.restrict I,
          HsZero.toL2Domain s E (P.val.1 t) = positivePartL2 (hlevel t)) ∧
        ParabolicEnergy.Represents W
          (fun z => zeta z.1 * (eta z.2 * levelPositivePart k (u z))) ∧
        mixedLpNorm ∞ 2 I univ
          (fun z => zeta z.1 * (eta z.2 * levelPositivePart k (u z))) < ∞ ∧
        (∫⁻ t in I, fractionalEnergy s univ univ
          (fun x => zeta t * (eta x * levelPositivePart k (u (t, x))))) < ∞ ∧
        let D :=
          (∫ t in a..0, |deriv (fun t => zeta t ^ 2) t| *
            positivePartPotential (hlevel t)) +
          Cnear * Lambda * (sigma - rho) ^ (-2 * s) *
            (∫ t in a..0, zeta t ^ 2 *
              (∫ x in Metric.ball (0 : Space d) sigma,
                levelPositivePart k (u (t, x)) ^ 2)) +
          Lambda * (2 * sigma / (sigma - rho)) ^ ((d : ℝ) + 2 * s) *
            (∫ t in a..0, zeta t ^ 2 *
              ((∫ x in Metric.ball (0 : Space d) sigma,
                |levelPositivePart k (u (t, x))|) *
                ((1 / 2 : ℝ) ^ (-2 * s) *
                  (tail s (1 / 2) (0 : Space d) u t).toReal)))
        0 ≤ D ∧
          (mixedLpNorm ∞ 2 I univ
            (fun z => zeta z.1 * (eta z.2 * levelPositivePart k (u z)))) ^ 2 +
            (∫⁻ t in I, fractionalEnergy s univ univ
              (fun x => zeta t * (eta x * levelPositivePart k (u (t, x))))) ≤
            ENNReal.ofReal ((2 + 2 / lambda) * D) := by
  have spatial :=
    publicWeak_nestedCutoff_homogeneous_positiveLevel_coercive_weighted_balance_exists
      hd hs0 hs1
  refine spatial.elim ?_
  intro Cchi hCchi
  refine hCchi.2.elim ?_
  intro Cnear hCnear
  have temporal := exists_nested_parabolic_time_cutoff s hs0 hs1
  refine temporal.elim ?_
  intro Ctime htemporal
  have hCtime := htemporal.1
  have htime := htemporal.2
  refine ⟨Cchi, hCchi.1, Cnear, hCnear.1, hCnear.2.1, Ctime, hCtime, ?_⟩
  intro rho sigma hhalf hrs hsigma
  have hgeometry := hCnear.2.2 (0 : Space d) 1 rho sigma (by norm_num) hhalf hrs hsigma
  refine hgeometry.elim ?_
  intro eta heta
  have hsmooth : ContDiff ℝ (↑(⊤ : ℕ∞)) eta := heta.1
  have hrange : ∀ x, eta x ∈ Icc (0 : ℝ) 1 := heta.2.1
  have hone : ∀ x ∈ Metric.closedBall (0 : Space d) rho, eta x = 1 := heta.2.2.1
  have hcompact : HasCompactSupport eta := heta.2.2.2.1
  have hsupport' : tsupport eta ⊆ Metric.ball (0 : Space d) ((rho + sigma) / 2) :=
    heta.2.2.2.2.2.1
  have hlip : LipschitzWith (Real.toNNReal (Cchi / (sigma - rho))) eta :=
    heta.2.2.2.2.2.2.1
  have hpaths := heta.2.2.2.2.2.2.2
  have timeGeometry := htime 1 (by norm_num) rho sigma hhalf hrs hsigma 0
  refine timeGeometry.elim ?_
  intro zeta htimeData
  have hzeta := htimeData.1
  have hzrange := htimeData.2.1
  have hzzero := htimeData.2.2.1
  have hzone := htimeData.2.2.2.1
  have hzderiv := htimeData.2.2.2.2
  have hzderiv' : ∀ t, |deriv zeta t| ≤ Ctime / (sigma - rho) ^ 2 := by
    intro t
    simpa only [Real.one_rpow, mul_one] using hzderiv t
  refine ⟨eta, zeta, hsmooth, hrange, hone, hcompact, hsupport', hlip,
    hzeta, hzrange, ?_, ?_, hzderiv', ?_⟩
  · intro t ht
    exact hzzero t (by simpa only [zero_sub] using ht)
  · intro t ht
    exact hzone t (by simpa only [zero_sub] using ht)
  intro Ω hΩ lambda Lambda K hK hlambda hLambda u hu hzero k hk htailheight a I E
  let : NormedAddCommGroup (HsZero d s E) := inferInstance
  let : InnerProductSpace ℝ (HsZero d s E) := inferInstance
  have hsigma0 : 0 < sigma :=
    lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) (hhalf.trans hrs.le)
  have hsigmapow : 0 < sigma ^ (2 * s) := Real.rpow_pos_of_pos hsigma0 _
  have hsigmapow1 : sigma ^ (2 * s) ≤ 1 := by
    simpa only [Real.one_rpow] using
      Real.rpow_le_rpow hsigma0.le hsigma (by positivity : 0 ≤ 2 * s)
  have hab : a < 0 := by dsimp [a]; linarith only [hsigmapow]
  have hI : I ⊆ Ioo (-1) 0 := fun t ht =>
    ⟨lt_of_le_of_lt (neg_le_neg hsigmapow1) ht.1, ht.2⟩
  have huI := IsWeakSolution.restrict_time s K (Ioo (-1) 0) I
    (Ω ∩ Metric.ball (0 : Space d) 1) u (0 : SpaceTime d → ℝ) hu isOpen_Ioo hI
  have hzeroI :
      u =ᵐ[volume.restrict (I ×ˢ (Metric.ball (0 : Space d) 1 \ Ω))] 0 :=
    ae_restrict_of_ae_restrict_of_subset (Set.prod_mono hI Subset.rfl) hzero
  have htail1 : MemLp (fun t => (tail s (1 / 2) (0 : Space d) u t).toReal) 2
      (volume.restrict (Ioo (-1) 0)) :=
    ordinaryTail_height_memLp s (1 / 2) (0 : Space d) (-1) 0 u
      hu.2.2.2.1 k hk.le htailheight 2
  have htailI : MemLp (fun t => (tail s (1 / 2) (0 : Space d) u t).toReal) 2
      (volume.restrict I) :=
    htail1.mono_measure (Measure.restrict_mono hI le_rfl)
  -- Fold the WHOLE returned factory to E/I and the fixed local instances
  -- before eliminating any dependent witness. Each witness below is a bound
  -- variable, so no Classical.choose expression can unfold through projections.
  have actual : UnitHomogeneousRawFlow s a rho sigma Cnear lambda Lambda K eta u E I :=
    hpaths a 0 hab Ω hΩ lambda Lambda K hK hlambda hLambda u huI hzeroI htailI
  have hza : zeta a = 0 := hzzero a (by dsimp [a]; simp only [zero_sub, le_rfl])
  exact unitHomogeneousRaw_test_flow (hΩ.inter Metric.isOpen_ball).measurableSet
    hab hsigma0 hrs hCnear.1.le hlambda (hlambda.le.trans hLambda) hk
    K eta u zeta hzeta hzrange hza actual

end MathLeanDirichletHeatKernelBounds.Internal.Interior
