/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.CutoffScalarEnergyTest
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.ReciprocalLocalization
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.WeightedEnergyBalance
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.AffinePotentialChain
import Mathlib.Tactic.Linarith

/-! Original signed scalar balance for natural homogeneous weak solutions.
One canonical localized L² trace precedes every scalar primitive and gradient.
No sign condition on the solution or strong time derivative is imposed. -/

public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set Filter
open MathLeanDirichletHeatKernelBounds.Internal
open scoped NNReal ENNReal Topology InnerProductSpace Interval

private theorem scalar_outerCutoff_one {d : ℕ} (x₀ : Space d)
    {r : ℝ} (hr : 0 < r) (hR : 0 < 16 * r / 7) {x : Space d}
    (hx : ballCutoff x₀ r hr x ≠ 0) :
    ballCutoff x₀ (16 * r / 7) hR x = 1 := by
  have hsupport : x ∈ Function.support (ballCutoff x₀ r hr) := hx
  rw [ballCutoff_support] at hsupport
  apply ballCutoff_one
  apply Metric.mem_closedBall.mpr
  have hdist := Metric.mem_ball.mp hsupport
  linarith only [hdist, hr]

/-- Whole-space cancellation, valid for arbitrary signed scalar inputs. -/
private theorem scalar_original_test_ae {d : ℕ} (hd : 0 < d)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (x₀ : Space d)
    {r : ℝ} (hr : 0 < r) (hR : 0 < 16 * r / 7)
    {L : ℝ≥0} {g : ℝ → ℝ} (hg : LipschitzWith L g)
    (v : HsZero d s (Metric.ball x₀ (2 * r))) (u : Space d → ℝ)
    (hv : (Hs.toL2 s (v : Hs d s) : Space d → ℝ) =ᵐ[volume]
      (fun x => ballCutoff x₀ (16 * r / 7) hR x * u x)) :
    (fun x => ballCutoff x₀ (16 * r / 7) hR x *
      energyTestRep (cutoffScalarTest hd s hs0 hs1 x₀ r hr hg v) x)
      =ᵐ[volume] (fun x => (ballCutoff x₀ r hr x) ^ 2 * g (u x)) := by
  let P := cutoffScalarTest hd s hs0 hs1 x₀ r hr hg
  filter_upwards [(energyTestRep_spec Metric.isOpen_ball.measurableSet (P v)).1,
    cutoffScalarTest_ae hd s hs0 hs1 x₀ r hr hg v, hv] with x hrep hP hvx
  change ballCutoff x₀ (16 * r / 7) hR x * energyTestRep (P v) x = _
  rw [hrep, hP]
  by_cases hx : ballCutoff x₀ r hr x = 0
  · simp only [hx, zero_pow (by norm_num : 2 ≠ 0), zero_mul, mul_zero]
  · have hxi := scalar_outerCutoff_one x₀ hr hR hx
    simp only [hvx, hxi, one_mul]

/-- The actual original pairing has time integrability, spatial integrability
at almost every time, an absolutely continuous potential, and exact balance
at every ordered pair of closed endpoints. All scalar data follow the trace. -/
theorem publicWeak_original_scalar_balance
    {d : ℕ} (hd : 0 < d) {s lambda Lambda : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) {a b : ℝ} (hab : a < b)
    (x₀ : Space d) {r : ℝ} (hr : 0 < r) {K : Kernel d}
    (hK : IsEllipticKernel s lambda Lambda K)
    (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda)
    {u : SpaceTime d → ℝ}
    (hu : IsWeakSolution s K (Ioo a b) (Metric.ball x₀ (16 * r / 7)) u 0)
    (p : ℝ≥0∞) (hp : 2 ≤ p)
    (htail : tailTimeNorm p (Ioo a b) s (8 * r / 7) x₀ u < ∞) :
    ∃ h : ℝ → Lp ℝ 2 (volume.restrict (Metric.ball x₀ (2 * r))),
      ContinuousOn h (Icc a b) ∧
      (∀ᵐ t ∂volume.restrict (Ioo a b),
        (h t : Space d → ℝ) =ᵐ[volume.restrict (Metric.ball x₀ (2 * r))]
          (fun x => ballCutoff x₀ (16 * r / 7) (by positivity) x * u (t, x))) ∧
      ∀ (Φ g : ℝ → ℝ) (L B : ℝ≥0),
        (∀ q, HasDerivAt Φ (g q) q) → LipschitzWith L g →
        (∀ q, ‖g q‖ ≤ (B : ℝ)) →
        Integrable (fun t => energyForm K t (fun x => u (t, x))
          (fun x => (ballCutoff x₀ r hr x) ^ 2 * g (u (t, x))))
            (volume.restrict (Ioo a b)) ∧
        (∀ᵐ t ∂volume.restrict (Ioo a b),
          Integrable (energyIntegrand K t (fun x => u (t, x))
            (fun x => (ballCutoff x₀ r hr x) ^ 2 * g (u (t, x)))) volume) ∧
        AbsolutelyContinuousOnInterval
          (fun t => weightedScalarPotential Φ (fun x => (ballCutoff x₀ r hr x) ^ 2)
            (h t)) a b ∧
        ∀ rtime ttime : ℝ, rtime ∈ Icc a b → ttime ∈ Icc a b → rtime ≤ ttime →
          weightedScalarPotential Φ (fun x => (ballCutoff x₀ r hr x) ^ 2) (h ttime) -
          weightedScalarPotential Φ (fun x => (ballCutoff x₀ r hr x) ^ 2) (h rtime) +
          (∫ t in rtime..ttime, energyForm K t (fun x => u (t, x))
            (fun x => (ballCutoff x₀ r hr x) ^ 2 * g (u (t, x)))) = 0 := by
  let D : Set (Space d) := Metric.ball x₀ (2 * r)
  let I : Set ℝ := Ioo a b
  let energyGroup : NormedAddCommGroup (HsZero d s D) := inferInstance
  let energyInner : InnerProductSpace ℝ (HsZero d s D) := inferInstance
  let T : HilbertTriple (HsZero d s D) (Lp ℝ 2 (volume.restrict D)) :=
    energyTriple hd s hs0 hs1 D Metric.isOpen_ball
  have hR : 0 < 16 * r / 7 := by positivity
  have hdata := publicWeak_reciprocal_localization hd hs0 hs1
    hab x₀ hr hK hlambda hLambda hu p hp htail
  obtain ⟨W, G, hW, hw, haction, hspatial⟩ := hdata
  let h : ℝ → Lp ℝ 2 (volume.restrict D) :=
    energyTraceRep T a b hab ⟨(W, G), hw⟩
  have hspec := energyTraceRep_spec T a b hab ⟨(W, G), hw⟩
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
  intro Φ g L B hΦ hg hB
  let finiteBall : IsFiniteMeasure (volume.restrict D) :=
    scalarTestBall_finiteMeasure x₀ r hr
  let weight : Space d → ℝ := fun x => (ballCutoff x₀ r hr x) ^ 2
  let P := cutoffScalarTest hd s hs0 hs1 x₀ r hr hg
  let PH : Lp ℝ 2 (volume.restrict D) → Lp ℝ 2 (volume.restrict D) :=
    weightedScalarGradientL2 weight (scalarTestCutoff_sq_measurable x₀ r hr)
      (scalarTestCutoff_sq_mem_Icc x₀ r hr) hg hB
  let J : Lp ℝ 2 (volume.restrict D) → ℝ := weightedScalarPotential Φ weight
  let v₀ := cutoffScalarBase hd s hs0 hs1 x₀ r hr g
  let C := cutoffScalarGrowthConstant hd s hs0 hs1 x₀ r hr L
  have hP : Continuous P := cutoffScalarTest_continuous hd s hs0 hs1 x₀ r hr hg
  have hC : 0 < C := cutoffScalarGrowthConstant_pos hd s hs0 hs1 x₀ r hr L
  have hgrowth : ∀ v, ‖P v - v₀‖ ≤ C * ‖v‖ :=
    cutoffScalarTest_growth hd s hs0 hs1 x₀ r hr hg
  have hcompat : ∀ v, T.inclusion (P v) = PH (T.inclusion v) :=
    energyTriple_inclusion_cutoffScalarTest hd s hs0 hs1 x₀ r hr hg hB
  have hJcont : Continuous J := continuous_weightedScalarPotential weight
    (scalarTestCutoff_sq_measurable x₀ r hr) (scalarTestCutoff_sq_mem_Icc x₀ r hr) hΦ hg hB
  have hJ : ∀ x, HasFDerivAt J (innerSL ℝ (PH x)) x :=
    hasFDerivAt_weightedScalarPotential weight (scalarTestCutoff_sq_measurable x₀ r hr)
      (scalarTestCutoff_sq_mem_Icc x₀ r hr) hΦ hg hB
  let E : ℝ → ℝ := fun t => energyForm K t (fun x => u (t, x))
    (fun x => (ballCutoff x₀ r hr x) ^ 2 * g (u (t, x)))
  have htest : ∀ᵐ t ∂volume.restrict I,
      (fun x => ballCutoff x₀ (16 * r / 7) hR x * energyTestRep (P (W t)) x)
        =ᵐ[volume] (fun x => (ballCutoff x₀ r hr x) ^ 2 * g (u (t, x))) := by
    filter_upwards [hW] with t hWt
    exact scalar_original_test_ae hd hs0 hs1 x₀ hr hR hg (W t)
      (fun x => u (t, x)) hWt
  have hpair : (fun t => G t (P (W t))) =ᵐ[volume.restrict I] (fun t => -E t) := by
    filter_upwards [haction, htest] with t hact htt
    have hform : energyForm K t (fun x => u (t, x))
        (fun x => ballCutoff x₀ (16 * r / 7) hR x * energyTestRep (P (W t)) x) = E t :=
      energyForm_congr_ae K t Filter.EventuallyEq.rfl htt
    have heq := hact (P (W t))
    have hs : G t (P (W t)) + E t = 0 :=
      ((congrArg (fun z : ℝ => G t (P (W t)) + z) hform).symm).trans heq
    exact eq_neg_of_add_eq_zero_left hs
  have hpairInt : Integrable (fun t => G t (P (W t))) (volume.restrict I) :=
    affineComposition_pair_integrable P hP v₀ C hC hgrowth a b W G
  have hEInt : Integrable E (volume.restrict I) := by
    have hneg : Integrable (fun t => -E t) (volume.restrict I) := hpairInt.congr hpair
    simpa only [Pi.neg_def, neg_neg] using hneg.neg
  refine ⟨hEInt, ?_, ?_, ?_⟩
  · filter_upwards [hspatial, htest] with t hst htt
    apply (hst (P (W t))).congr
    filter_upwards [ae_pair_difference_product
      (Filter.EventuallyEq.rfl : (fun x => u (t, x)) =ᵐ[volume] (fun x => u (t, x))) htt] with z hz
    exact congrArg (fun q : ℝ => q * (K t z.1 z.2).toReal) hz
  · have hpairI : IntervalIntegrable (fun t => G t (P (W t))) volume a b :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).2 hpairInt
    apply energyBalance_absolutelyContinuous (fun t => J (h t))
      (fun t => G t (P (W t))) hpairI
    intro t ht
    have htI : t ∈ Icc a b := by simpa only [uIcc_of_le hab.le] using ht
    have hc := energy_affine_potential_chain_rule T P hP PH J hJcont hJ hcompat
      v₀ C hC hgrowth a b hab W G hw a t ⟨le_rfl, hab.le⟩ htI htI.1
    change (∫ q in a..t, G q (P (W q))) = J (h t) - J (h a) at hc
    linarith only [hc]
  · intro rtime ttime hrtI httI hrt
    have hchain := energy_affine_potential_chain_rule T P hP PH J hJcont hJ hcompat
      v₀ C hC hgrowth a b hab W G hw rtime ttime hrtI httI hrt
    have hsub : Ioo rtime ttime ⊆ I := fun t ht =>
      ⟨lt_of_le_of_lt hrtI.1 ht.1, lt_of_lt_of_le ht.2 httI.2⟩
    have hOn := ae_restrict_of_ae_restrict_of_subset hsub hpair
    have hμeq : (volume : Measure ℝ).restrict (Ioo rtime ttime) =
        volume.restrict (Ι rtime ttime) := by
      simpa only [uIoc_of_le hrt] using
        (restrict_Ioo_eq_restrict_Ioc : (volume : Measure ℝ).restrict (Ioo rtime ttime) =
          volume.restrict (Ioc rtime ttime))
    have hOn' : (fun t => G t (P (W t))) =ᵐ[volume.restrict (Ι rtime ttime)]
        (fun t => -E t) :=
      Eq.mp (congrArg (fun μ : Measure ℝ =>
        (fun t => G t (P (W t))) =ᵐ[μ] (fun t => -E t)) hμeq) hOn
    have hintegral : (∫ t in rtime..ttime, G t (P (W t))) =
        -(∫ t in rtime..ttime, E t) := by
      calc
        _ = ∫ t in rtime..ttime, -E t :=
          intervalIntegral.integral_congr_ae_restrict hOn'
        _ = _ := intervalIntegral.integral_neg
    change J (h ttime) - J (h rtime) + (∫ t in rtime..ttime, E t) = 0
    have hend := hchain.symm.trans hintegral
    linarith only [hend]

end MathLeanDirichletHeatKernelBounds.Internal.Variational
