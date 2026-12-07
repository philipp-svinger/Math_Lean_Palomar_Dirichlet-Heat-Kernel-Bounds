/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.ReciprocalEnergyTest
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.ReciprocalLocalization
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.AffinePotentialChain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The original signed reciprocal balance for globally nonnegative homogeneous
public weak solutions, on the canonical localized energy trace. The finite
extended time-Lp tail assumption includes p = infinity. -/

public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set Filter
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ENNReal Topology InnerProductSpace Interval

/-- The outer localization is one wherever the reciprocal weight can be nonzero. -/
private theorem reciprocal_outerCutoff_one {d : ℕ} (x₀ : Space d)
    {r : ℝ} (hr : 0 < r) (hR : 0 < 16 * r / 7) {x : Space d}
    (hx : ballCutoff x₀ r hr x ≠ 0) :
    ballCutoff x₀ (16 * r / 7) hR x = 1 := by
  have hsupport : x ∈ Function.support (ballCutoff x₀ r hr) := hx
  rw [ballCutoff_support] at hsupport
  apply ballCutoff_one
  apply Metric.mem_closedBall.mpr
  have hdist := Metric.mem_ball.mp hsupport
  linarith only [hdist, hr]

/-- Actual support cancellation with the original solution, on the whole space.
Neither the nonlinear representative nor the cutoff cancellation is a premise. -/
private theorem reciprocal_original_test_ae {d : ℕ} (hd : 0 < d)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (x₀ : Space d)
    {r : ℝ} (hr : 0 < r) (hR : 0 < 16 * r / 7)
    {ε : ℝ} (hε : 0 < ε)
    (v : HsZero d s (Metric.ball x₀ (2 * r))) (u : Space d → ℝ)
    (hv : (Hs.toL2 s (v : Hs d s) : Space d → ℝ) =ᵐ[volume]
      (fun x => ballCutoff x₀ (16 * r / 7) hR x * u x))
    (hu : ∀ᵐ x ∂volume, 0 ≤ u x) :
    (fun x => ballCutoff x₀ (16 * r / 7) hR x *
      energyTestRep (cutoffReciprocalTest hd s hs0 hs1 x₀ r hr ε hε v) x)
      =ᵐ[volume] (fun x => (ballCutoff x₀ r hr x) ^ 2 / (u x + ε)) := by
  let P := cutoffReciprocalTest hd s hs0 hs1 x₀ r hr ε hε
  filter_upwards [(energyTestRep_spec Metric.isOpen_ball.measurableSet (P v)).1,
    cutoffReciprocalTest_ae hd s hs0 hs1 x₀ r hr ε hε v, hv, hu]
    with x hrep hP hvx hux
  change ballCutoff x₀ (16 * r / 7) hR x * energyTestRep (P v) x = _
  rw [hrep, hP]
  by_cases hx : ballCutoff x₀ r hr x = 0
  · simp only [hx, zero_pow (by norm_num : 2 ≠ 0), zero_mul, mul_zero, zero_div]
  · have hxi := reciprocal_outerCutoff_one x₀ hr hR hx
    simp only [hvx, hxi, one_mul, clippedLogGradient, max_eq_left hux]
    ring

/-- One continuous canonical trace, chosen before every positive reciprocal
regularization. Every original signed reciprocal pairing is integrable and
satisfies the exact closed-endpoint balance. No endpoint value of raw u is used. -/
theorem publicWeak_original_reciprocal_balance
    {d : ℕ} (hd : 0 < d) {s lambda Lambda : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) {a b : ℝ} (hab : a < b)
    (x₀ : Space d) {r : ℝ} (hr : 0 < r) {K : Kernel d}
    (hK : IsEllipticKernel s lambda Lambda K)
    (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda)
    {u : SpaceTime d → ℝ}
    (hu : IsWeakSolution s K (Ioo a b) (Metric.ball x₀ (16 * r / 7)) u 0)
    (p : ℝ≥0∞) (hp : 2 ≤ p)
    (htail : tailTimeNorm p (Ioo a b) s (8 * r / 7) x₀ u < ∞)
    (hnonneg : ∀ᵐ z ∂volume.restrict (Ioo a b ×ˢ (univ : Set (Space d))),
      0 ≤ u z) :
    ∃ h : ℝ → Lp ℝ 2 (volume.restrict (Metric.ball x₀ (2 * r))),
      ContinuousOn h (Icc a b) ∧
      (∀ᵐ t ∂volume.restrict (Ioo a b),
        (h t : Space d → ℝ) =ᵐ[volume.restrict (Metric.ball x₀ (2 * r))]
          (fun x => ballCutoff x₀ (16 * r / 7) (by positivity) x * u (t, x))) ∧
      ∀ ε : ℝ, 0 < ε →
        Integrable (fun t => energyForm K t (fun x => u (t, x))
          (fun x => (ballCutoff x₀ r hr x) ^ 2 / (u (t, x) + ε)))
            (volume.restrict (Ioo a b)) ∧
        ∀ rtime ttime : ℝ, rtime ∈ Icc a b → ttime ∈ Icc a b → rtime ≤ ttime →
          weightedClippedLogPotential ε (fun x => (ballCutoff x₀ r hr x) ^ 2) (h ttime) -
          weightedClippedLogPotential ε (fun x => (ballCutoff x₀ r hr x) ^ 2) (h rtime) +
          (∫ t in rtime..ttime, energyForm K t (fun x => u (t, x))
            (fun x => (ballCutoff x₀ r hr x) ^ 2 / (u (t, x) + ε))) = 0 := by
  let D : Set (Space d) := Metric.ball x₀ (2 * r)
  let I : Set ℝ := Ioo a b
  let : NormedAddCommGroup (HsZero d s D) := inferInstance
  let : InnerProductSpace ℝ (HsZero d s D) := inferInstance
  let T : HilbertTriple (HsZero d s D) (Lp ℝ 2 (volume.restrict D)) :=
    energyTriple hd s hs0 hs1 D Metric.isOpen_ball
  have hR : 0 < 16 * r / 7 := by positivity
  have hdata := publicWeak_reciprocal_localization hd hs0 hs1
    hab x₀ hr hK hlambda hLambda hu p hp htail
  obtain ⟨W, g, hW, hw, haction, _⟩ := hdata
  let h : ℝ → Lp ℝ 2 (volume.restrict D) :=
    energyTraceRep T a b hab ⟨(W, g), hw⟩
  have hspec := energyTraceRep_spec T a b hab ⟨(W, g), hw⟩
  have htrace : ∀ᵐ t ∂volume.restrict I,
      (h t : Space d → ℝ) =ᵐ[volume.restrict D]
        (fun x => ballCutoff x₀ (16 * r / 7) hR x * u (t, x)) := by
    filter_upwards [hspec.2, hW] with t ht hWt
    change h t = T.inclusion (W t) at ht
    rw [ht]
    change (HsZero.toL2Domain s D (W t) : Space d → ℝ) =ᵐ[volume.restrict D] _
    exact (LpToLpRestrictCLM_coeFn ℝ D (Hs.toL2 s (W t : Hs d s))).trans
      (ae_restrict_of_ae hWt)
  refine ⟨h, hspec.1, htrace, ?_⟩
  intro ε hε
  let := reciprocalBall_finiteMeasure x₀ r hr
  let weight : Space d → ℝ := fun x => (ballCutoff x₀ r hr x) ^ 2
  let P := cutoffReciprocalTest hd s hs0 hs1 x₀ r hr ε hε
  let PH : Lp ℝ 2 (volume.restrict D) → Lp ℝ 2 (volume.restrict D) :=
    weightedClippedLogGradientL2 weight
    (ballCutoff_sq_measurable x₀ r hr) (ballCutoff_sq_mem_Icc x₀ r hr) hε
  let J : Lp ℝ 2 (volume.restrict D) → ℝ := weightedClippedLogPotential ε weight
  let v₀ := cutoffReciprocalBase hd s hs0 hs1 x₀ r hr ε
  let C := cutoffReciprocalGrowthConstant hd s hs0 hs1 x₀ r hr ε
  have hP : Continuous P := cutoffReciprocalTest_continuous hd s hs0 hs1 x₀ r hr ε hε
  have hC : 0 < C := cutoffReciprocalGrowthConstant_pos hd s hs0 hs1 x₀ r hr ε
  have hgrowth : ∀ v, ‖P v - v₀‖ ≤ C * ‖v‖ :=
    cutoffReciprocalTest_growth hd s hs0 hs1 x₀ r hr ε hε
  have hcompat : ∀ v, T.inclusion (P v) = PH (T.inclusion v) :=
    energyTriple_inclusion_cutoffReciprocalTest hd s hs0 hs1 x₀ r hr ε hε
  have hJcont : Continuous J := continuous_weightedClippedLogPotential weight
    (ballCutoff_sq_measurable x₀ r hr) (ballCutoff_sq_mem_Icc x₀ r hr) hε
  have hJ : ∀ x, HasFDerivAt J (innerSL ℝ (PH x)) x :=
    hasFDerivAt_weightedClippedLogPotential weight
      (ballCutoff_sq_measurable x₀ r hr) (ballCutoff_sq_mem_Icc x₀ r hr) hε
  let E : ℝ → ℝ := fun t => energyForm K t (fun x => u (t, x))
    (fun x => (ballCutoff x₀ r hr x) ^ 2 / (u (t, x) + ε))
  have hpos : ∀ᵐ t ∂volume.restrict I, ∀ᵐ x ∂volume, 0 ≤ u (t, x) := by
    simpa only [Measure.restrict_univ] using
      (ae_slices_of_ae_spacetime_restrict hnonneg)
  have hpair : (fun t => g t (P (W t))) =ᵐ[volume.restrict I] (fun t => -E t) := by
    filter_upwards [haction, hW, hpos] with t hact hWt hpt
    have htest := reciprocal_original_test_ae hd hs0 hs1 x₀ hr hR hε (W t)
      (fun x => u (t, x)) hWt hpt
    have hform : energyForm K t (fun x => u (t, x))
        (fun x => ballCutoff x₀ (16 * r / 7) hR x * energyTestRep (P (W t)) x) = E t :=
      energyForm_congr_ae K t Filter.EventuallyEq.rfl htest
    have heq := hact (P (W t))
    have hs : g t (P (W t)) + E t = 0 :=
      ((congrArg (fun z : ℝ => g t (P (W t)) + z) hform).symm).trans heq
    exact eq_neg_of_add_eq_zero_left hs
  have hpairInt : Integrable (fun t => g t (P (W t))) (volume.restrict I) :=
    affineComposition_pair_integrable P hP v₀ C hC hgrowth a b W g
  have hEInt : Integrable E (volume.restrict I) := by
    have hneg : Integrable (fun t => -E t) (volume.restrict I) :=
      hpairInt.congr hpair
    simpa only [Pi.neg_def, neg_neg] using hneg.neg
  refine ⟨hEInt, ?_⟩
  intro rtime ttime hrtI httI hrt
  have hchain := energy_affine_potential_chain_rule T P hP PH J hJcont hJ hcompat
    v₀ C hC hgrowth a b hab W g hw rtime ttime hrtI httI hrt
  have hsub : Ioo rtime ttime ⊆ I := fun t ht =>
    ⟨lt_of_le_of_lt hrtI.1 ht.1, lt_of_lt_of_le ht.2 httI.2⟩
  have hOn := ae_restrict_of_ae_restrict_of_subset hsub hpair
  have hμeq : (volume : Measure ℝ).restrict (Ioo rtime ttime) =
      volume.restrict (Ι rtime ttime) := by
    simpa only [uIoc_of_le hrt] using
      (restrict_Ioo_eq_restrict_Ioc : (volume : Measure ℝ).restrict (Ioo rtime ttime) =
        volume.restrict (Ioc rtime ttime))
  have hOn' : (fun t => g t (P (W t))) =ᵐ[volume.restrict (Ι rtime ttime)]
      (fun t => -E t) :=
    Eq.mp (congrArg (fun μ : Measure ℝ =>
      (fun t => g t (P (W t))) =ᵐ[μ] (fun t => -E t)) hμeq) hOn
  have hintegral : (∫ t in rtime..ttime, g t (P (W t))) =
      -(∫ t in rtime..ttime, E t) := by
    calc
      _ = ∫ t in rtime..ttime, -E t :=
        intervalIntegral.integral_congr_ae_restrict hOn'
      _ = _ := intervalIntegral.integral_neg
  change J (h ttime) - J (h rtime) + (∫ t in rtime..ttime, E t) = 0
  have hend := hchain.symm.trans hintegral
  linarith only [hend]

end MathLeanDirichletHeatKernelBounds.Internal.Variational
