/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.OriginalReciprocalBalance
public import MathLeanDirichletHeatKernelBounds.Internal.Interior.ConcreteLogarithmicEnergy
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.WeightedEnergyBalance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Unit-radius original reciprocal testing: absolute continuity on the common
trace and actual spatial logarithmic energy from the weak equation.

This module supplies the reciprocal potential balance and spatial logarithmic
energy. The actual weighted-mean variance evolution is assembled separately.
-/

public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open MeasureTheory Set Filter
open MathLeanDirichletHeatKernelBounds.Internal
open MathLeanDirichletHeatKernelBounds.Internal.Variational
open scoped ENNReal Topology

/-- Negating the second argument in the literal iterated form needs no global
Sobolev assumption on either function. In particular it applies to raw weak
solutions with a tail. -/
theorem energyForm_neg_right_raw {d : ℕ} (K : Kernel d) (t : ℝ)
    (u w : Space d → ℝ) :
    energyForm K t u (fun x => -w x) = -energyForm K t u w := by
  unfold energyForm
  simp_rw [show ∀ x y, (u x - u y) * (-w x - -w y) *
      (K t x y).toReal = -((u x - u y) * (w x - w y) *
        (K t x y).toReal) by intros; ring]
  simp only [integral_neg, mul_neg]

/-- At the unit radius the all-tests integrability supplied by the actual
localized equation applies to the prescribed positive reciprocal test.
There is no assumption that the original solution is globally in `Hs`. -/
theorem publicWeak_unit_reciprocal_integrand_integrable
    {d : ℕ} (hd : 0 < d) {s lambda Lambda : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1)
    {K : Kernel d} (hK : IsEllipticKernel s lambda Lambda K)
    (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda)
    {u : SpaceTime d → ℝ}
    (hu : IsWeakSolution s K (Ioo (-1) 1)
      (Metric.ball (0 : Space d) (16 / 7)) u 0)
    (p : ℝ≥0∞) (hp : 2 ≤ p)
    (htail : tailTimeNorm p (Ioo (-1) 1) s (8 / 7) 0 u < ∞)
    (hnonneg : ∀ᵐ z ∂volume.restrict
      (Ioo (-1) 1 ×ˢ (univ : Set (Space d))), 0 ≤ u z)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ t ∂volume.restrict (Ioo (-1) 1),
      Integrable (energyIntegrand K t (fun x => u (t, x))
        (fun x => (ballCutoff 0 1 zero_lt_one x)^2 / (u (t, x) + ε))) volume := by
  let D : Set (Space d) := Metric.ball (0 : Space d) (2 * 1)
  let : NormedAddCommGroup (HsZero d s D) := inferInstance
  let : InnerProductSpace ℝ (HsZero d s D) := inferInstance
  have hu' : IsWeakSolution s K (Ioo (-1) 1)
      (Metric.ball (0 : Space d) (16 * 1 / 7)) u 0 := by
    simpa only [mul_one] using hu
  have htail' : tailTimeNorm p (Ioo (-1) 1) s (8 * 1 / 7) 0 u < ∞ := by
    simpa only [mul_one] using htail
  have hdata := publicWeak_reciprocal_localization hd hs0 hs1
    (by norm_num : (-1 : ℝ) < 1) (0 : Space d) zero_lt_one
    hK hlambda hLambda hu' p hp htail'
  obtain ⟨W, g, hW, _, _, hall⟩ := hdata
  have hpos : ∀ᵐ t ∂volume.restrict (Ioo (-1) 1),
      ∀ᵐ x ∂volume, 0 ≤ u (t, x) := by
    simpa only [Measure.restrict_univ] using
      ae_slices_of_ae_spacetime_restrict hnonneg
  filter_upwards [hW, hall, hpos] with t hWt ht hpt
  let P := cutoffReciprocalTest hd s hs0 hs1 (0 : Space d) 1 zero_lt_one ε hε
  have htest : (fun x => ballCutoff 0 (16 * 1 / 7) (by norm_num) x *
      energyTestRep (P (W t)) x) =ᵐ[volume]
      (fun x => (ballCutoff 0 1 zero_lt_one x)^2 / (u (t, x) + ε)) := by
    have hrep := (energyTestRep_spec Metric.isOpen_ball.measurableSet (P (W t))).1
    have hrec := cutoffReciprocalTest_ae hd s hs0 hs1
      (0 : Space d) 1 zero_lt_one ε hε (W t)
    filter_upwards [hrep, hrec, hWt, hpt] with x hx hxrec hxW hxpos
    rw [hx, hxrec]
    by_cases hzero : ballCutoff 0 1 zero_lt_one x = 0
    · simp only [hzero, zero_pow (by norm_num : 2 ≠ 0), zero_mul, mul_zero, zero_div]
    · have hxball : x ∈ Metric.ball (0 : Space d) (3 * 1 / 4) := by
        rw [← ballCutoff_support]
        exact hzero
      have houter : ballCutoff 0 (16 * 1 / 7) (by norm_num) x = 1 := by
        apply ballCutoff_one
        apply Metric.mem_closedBall.mpr
        have hxlt := Metric.mem_ball.mp hxball
        linarith only [hxlt]
      rw [hxW, houter]
      simp only [one_mul, clippedLogGradient, max_eq_left hxpos,
        div_eq_mul_inv, add_comm ε (u (t, x))]
  have hpair := ae_pair_difference_product
    (Filter.EventuallyEq.rfl : (fun x => u (t, x)) =ᵐ[volume] (fun x => u (t, x))) htest
  exact (ht (P (W t))).congr (hpair.mono fun z hz =>
    congrArg (fun a : ℝ => a * (K t z.1 z.2).toReal) hz)

/-- A data-only constant and one original continuous trace before all positive
regularizations. The clipped-log potential is absolutely continuous and the
actual logarithmic pair energy is finite at almost every time, with the
correct signed bound. This stops before weighted Poincaré and is not a
weighted-mean theorem. -/
theorem publicWeak_unit_reciprocal_logEnergy_exists
    {d : ℕ} (hd : 0 < d) {s lambda Lambda : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1)
    (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda) :
    ∃ C : ℝ, 0 < C ∧ ∀ (K : Kernel d), IsEllipticKernel s lambda Lambda K →
      ∀ (u : SpaceTime d → ℝ),
      IsWeakSolution s K (Ioo (-1) 1) (Metric.ball (0 : Space d) (16 / 7)) u 0 →
      ∀ (p : ℝ≥0∞), 2 ≤ p →
      tailTimeNorm p (Ioo (-1) 1) s (8 / 7) 0 u < ∞ →
      (∀ᵐ z ∂volume.restrict (Ioo (-1) 1 ×ˢ (univ : Set (Space d))), 0 ≤ u z) →
      ∃ h : ℝ → Lp ℝ 2 (volume.restrict (Metric.ball (0 : Space d) (2 * 1))),
        ContinuousOn h (Icc (-1) 1) ∧
        (∀ᵐ t ∂volume.restrict (Ioo (-1) 1),
          (h t : Space d → ℝ) =ᵐ[volume.restrict (Metric.ball (0 : Space d) (2 * 1))]
            (fun x => ballCutoff 0 (16 / 7) (by norm_num) x * u (t, x))) ∧
        ∀ ε : ℝ, 0 < ε →
          let τ := ballCutoff (0 : Space d) 1 zero_lt_one
          let E := fun t => energyForm K t (fun x => u (t, x))
            (fun x => (τ x)^2 / (u (t, x) + ε))
          let J := fun t => weightedClippedLogPotential ε (fun x => (τ x)^2) (h t)
          let L := fun t (z : Space d × Space d) =>
            min ((τ z.1)^2) ((τ z.2)^2) *
              (Real.log ((u (t, z.1) + ε) / τ z.1) -
                Real.log ((u (t, z.2) + ε) / τ z.2))^2 * (K t z.1 z.2).toReal
          AbsolutelyContinuousOnInterval J (-1) 1 ∧
          Integrable E (volume.restrict (Ioo (-1) 1)) ∧
          (∀ rtime ttime : ℝ, rtime ∈ Icc (-1) 1 → ttime ∈ Icc (-1) 1 →
            rtime ≤ ttime → J ttime - J rtime + ∫ t in rtime..ttime, E t = 0) ∧
          (∀ᵐ t ∂volume.restrict (Ioo (-1) 1),
            Integrable (L t) volume ∧ (∫ z, L t z) ≤ -8 * E t + C) := by
  obtain ⟨C, hC, hspatial⟩ := concrete_logarithmic_energy_exists hd hs0 hs1 hlambda hLambda
  refine ⟨C, hC, ?_⟩
  intro K hK u hu p hp htail hnonneg
  have hu' : IsWeakSolution s K (Ioo (-1) 1)
      (Metric.ball (0 : Space d) (16 * 1 / 7)) u 0 := by
    simpa only [mul_one] using hu
  have htail' : tailTimeNorm p (Ioo (-1) 1) s (8 * 1 / 7) 0 u < ∞ := by
    simpa only [mul_one] using htail
  obtain ⟨h, hc, hae, hbalance⟩ := publicWeak_original_reciprocal_balance hd hs0 hs1
    (by norm_num : (-1 : ℝ) < 1) (0 : Space d) zero_lt_one hK hlambda hLambda
    hu' p hp htail' hnonneg
  have htrace : ∀ᵐ t ∂volume.restrict (Ioo (-1) 1),
      (h t : Space d → ℝ) =ᵐ[volume.restrict (Metric.ball (0 : Space d) (2 * 1))]
        (fun x => ballCutoff 0 (16 / 7) (by norm_num) x * u (t, x)) := by
    filter_upwards [hae] with t ht
    apply ht.trans
    exact Filter.Eventually.of_forall fun x => congrArg (fun q : ℝ => q * u (t, x))
      (show ballCutoff 0 (16 * 1 / 7) (by norm_num) x =
        ballCutoff 0 (16 / 7) (by norm_num) x by simp only [mul_one])
  refine ⟨h, hc, htrace, ?_⟩
  intro ε hε
  let τ := ballCutoff (0 : Space d) 1 zero_lt_one
  let E := fun t => energyForm K t (fun x => u (t, x))
    (fun x => (τ x)^2 / (u (t, x) + ε))
  let J := fun t => weightedClippedLogPotential ε (fun x => (τ x)^2) (h t)
  obtain ⟨hEi, hclosed⟩ := hbalance ε hε
  have hAC : AbsolutelyContinuousOnInterval J (-1) 1 := by
    apply energyBalance_absolutelyContinuous J (fun t => -E t)
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num : (-1 : ℝ) ≤ 1)).2 hEi.neg)
    intro t ht
    rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at ht
    have heq := hclosed (-1) t ⟨le_rfl, by norm_num⟩ ht ht.1
    change J t - J (-1) + (∫ t in (-1)..t, E t) = 0 at heq
    rw [intervalIntegral.integral_neg]
    linarith only [heq]
  refine ⟨hAC, hEi, hclosed, ?_⟩
  have hraw := publicWeak_unit_reciprocal_integrand_integrable hd hs0 hs1 hK
    hlambda hLambda hu p hp htail hnonneg hε
  have hpos : ∀ᵐ t ∂volume.restrict (Ioo (-1) 1), ∀ᵐ x ∂volume, 0 ≤ u (t, x) := by
    simpa only [Measure.restrict_univ] using ae_slices_of_ae_spacetime_restrict hnonneg
  have hum : AEStronglyMeasurable u
      ((volume.restrict (Ioo (-1) 1)).prod (volume : Measure (Space d))) := by
    have hh := hu.2.2.2.1
    rw [spacetime_restrict_eq_prod, Measure.restrict_univ] at hh
    exact hh
  filter_upwards [hraw, hpos, hum.prodMk_left] with t hrt hpt hmt
  have hnegative : Integrable (energyIntegrand K t (fun x => u (t, x))
      (fun x => -(τ x)^2 / (u (t, x) + ε))) volume := by
    convert hrt.neg using 1
    funext z
    simp only [Pi.neg_apply, energyIntegrand, τ]
    ring
  have hbound := hspatial K hK t (0 : Space d) 1 zero_lt_one
    (fun x => u (t, x)) hmt.aemeasurable hpt ε hε hnegative
  have hsign : energyForm K t (fun x => u (t, x))
      (fun x => -(τ x)^2 / (u (t, x) + ε)) = -E t := by
    convert energyForm_neg_right_raw K t (fun x => u (t, x))
      (fun x => (τ x)^2 / (u (t, x) + ε)) using 1;
      simp only [neg_div]
  refine ⟨hbound.1, ?_⟩
  have hb : (∫ z : Space d × Space d,
      min ((τ z.1)^2) ((τ z.2)^2) *
        (Real.log ((u (t, z.1) + ε) / τ z.1) -
          Real.log ((u (t, z.2) + ε) / τ z.2))^2 * (K t z.1 z.2).toReal) ≤
      8 * energyForm K t (fun x => u (t, x))
        (fun x => -(τ x)^2 / (u (t, x) + ε)) + C := by
    simpa only [Real.one_rpow, mul_one] using hbound.2
  calc
    _ ≤ 8 * energyForm K t (fun x => u (t, x))
        (fun x => -(τ x)^2 / (u (t, x) + ε)) + C := hb
    _ = 8 * (-E t) + C := congrArg (fun q : ℝ => 8 * q + C) hsign
    _ = _ := by ring

end MathLeanDirichletHeatKernelBounds.Internal.Interior
