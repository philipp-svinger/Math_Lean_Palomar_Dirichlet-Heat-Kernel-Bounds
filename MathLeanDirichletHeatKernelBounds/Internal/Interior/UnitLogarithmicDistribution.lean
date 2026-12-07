/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Interior.UnitLogarithmicMeanVariance
public import MathLeanDirichletHeatKernelBounds.Internal.Interior.CommonSplitLogDistribution
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Actual unforced unit logarithmic distribution, following FK13,
`prop:loglemma`, lines 1037--1131. The split value is the logarithmic
potential of the common continuous L² trace, never a raw time-zero slice.
The original weak solution is only AE measurable. -/

public section
noncomputable section
namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open MeasureTheory Set Filter
open MathLeanDirichletHeatKernelBounds.Internal
open MathLeanDirichletHeatKernelBounds.Internal.Variational
open scoped ENNReal Topology

/-- A single data-only constant controls both half cylinders, for every
positive regularization. The common offset may depend on the regularization.
No boundedness, supplied mean, variance, or distribution estimate is assumed. -/
theorem publicWeak_unit_logarithmic_distribution_exists
    {d : ℕ} (hd : 0 < d) {s lambda Lambda : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1)
    (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda) :
    ∃ Clog : ℝ, 0 < Clog ∧
      ∀ (K : Kernel d), IsEllipticKernel s lambda Lambda K →
      ∀ (u : SpaceTime d → ℝ),
      IsWeakSolution s K (Ioo (-1) 1) (Metric.ball (0 : Space d) (16 / 7)) u 0 →
      ∀ (p : ℝ≥0∞), 2 ≤ p →
      tailTimeNorm p (Ioo (-1) 1) s (8 / 7) 0 u < ∞ →
      (∀ᵐ z ∂volume.restrict (Ioo (-1) 1 ×ˢ (univ : Set (Space d))), 0 ≤ u z) →
      ∀ ε : ℝ, 0 < ε → ∃ a : ℝ, ∀ q : ℝ, 0 < q →
        (volume.restrict (Ioo 0 1 ×ˢ Metric.ball (0 : Space d) (1 / 2)))
            {z | Real.log (u z + ε) < -q - a} ≤ ENNReal.ofReal (Clog / q) ∧
        (volume.restrict (Ioo (-1) 0 ×ˢ Metric.ball (0 : Space d) (1 / 2)))
            {z | q - a < Real.log (u z + ε)} ≤ ENNReal.ofReal (Clog / q) := by
  classical
  let T : Measure ℝ := volume.restrict (Ioo (-1) 1)
  let ν : Measure (Space d) := volume.restrict (Metric.ball 0 (1 / 2))
  let : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr
    (ball_volume_pos_finite (0 : Space d) (by norm_num : (0 : ℝ) < 1 / 2)).2.ne
  obtain ⟨c, C, hc, hC, hproducer⟩ :=
    publicWeak_unit_logarithmic_mean_variance_exists hd hs0 hs1 hlambda hLambda
  obtain ⟨Clog, hClog, hdistribution⟩ := common_split_log_distribution ν
    (a := -1) (z := 0) (b := 1) (by norm_num) (by norm_num) hc hC.le
  refine ⟨Clog, hClog, ?_⟩
  intro K hK u hu p hp htail hnonneg
  obtain ⟨h, hhc, htrace, hmean⟩ := hproducer K hK u hu p hp htail hnonneg
  have hum : AEStronglyMeasurable u (T.prod (volume : Measure (Space d))) := by
    have hh := hu.2.2.2.1
    rw [spacetime_restrict_eq_prod, Measure.restrict_univ] at hh
    exact hh
  have hpos : ∀ᵐ z ∂T.prod (volume : Measure (Space d)), 0 ≤ u z := by
    simpa only [spacetime_restrict_eq_prod, Measure.restrict_univ] using hnonneg
  let f : SpaceTime d → ℝ := fun z => max (hum.aemeasurable.mk u z) 0
  have hfm : Measurable f := hum.aemeasurable.measurable_mk.max measurable_const
  have huf : u =ᵐ[T.prod (volume : Measure (Space d))] f := by
    filter_upwards [hum.aemeasurable.ae_eq_mk, hpos] with z hz hz0
    dsimp only [f]
    rw [← hz, max_eq_left hz0]
  have hfib : ∀ᵐ t ∂T, (fun x => u (t, x)) =ᵐ[volume] (fun x => f (t, x)) :=
    Measure.ae_ae_of_ae_prod huf
  have hlocal : ∀ᵐ t ∂T, MemLp (fun x => f (t, x)) 2 ν := by
    filter_upwards [htrace, hfib] with t ht htf
    have hsub : ν ≤ volume.restrict (Metric.ball (0 : Space d) (2 * 1)) :=
      Measure.restrict_mono (Metric.ball_subset_ball (by norm_num)) le_rfl
    have hht := ht.filter_mono (ae_mono hsub)
    have heq : (h t : Space d → ℝ) =ᵐ[ν] (fun x => f (t, x)) := by
      filter_upwards [hht, ae_restrict_of_ae htf,
        ae_restrict_mem measurableSet_ball] with x hx hxf hxc
      have hout : ballCutoff 0 (16 / 7) (by norm_num) x = 1 := by
        apply ballCutoff_one
        apply Metric.mem_closedBall.mpr
        have hh := Metric.mem_ball.mp hxc
        linarith only [hh]
      simpa only [hout, one_mul, hxf] using hx
    exact (memLp_congr_ae heq).1 ((Lp.memLp (h t)).mono_measure hsub)
  intro ε hε
  let τ := ballCutoff (0 : Space d) 1 zero_lt_one
  let μ := (volume.restrict (Metric.ball (0 : Space d) 1)).withDensity
    (fun x => ENNReal.ofReal ((τ x)^2))
  let m := μ.real univ
  let V : ℝ → ℝ := fun t =>
    (-weightedClippedLogPotential ε (fun x => (τ x)^2) (h t) +
      ((∫ x, Real.log (τ x) ∂μ) - m * Real.log ε)) / m
  let Q : ℝ → ℝ := fun t => ∫ x, (-Real.log (u (t, x) + ε) - V t)^2 ∂ν
  let v : SpaceTime d → ℝ := fun z => -Real.log (f z + ε)
  obtain ⟨hVc, hVAC, hVm, hQi, hclosed⟩ := hmean ε hε
  change ContinuousOn V (Icc (-1) 1) at hVc
  change AbsolutelyContinuousOnInterval V (-1) 1 at hVAC
  change Integrable Q T at hQi
  change ∀ r t : ℝ, r ∈ Icc (-1) 1 → t ∈ Icc (-1) 1 → r ≤ t →
    V t - V r + c * (∫ z in r..t, Q z) ≤ C * (t - r) at hclosed
  have hvm : Measurable v := (Real.measurable_log.comp
    (hfm.add measurable_const)).neg
  have hsquares : ∀ᵐ t ∂T, Integrable (fun x => (v (t, x) - V t)^2) ν := by
    filter_upwards [hlocal] with t ht
    have hft : Measurable (fun x => f (t, x)) :=
      hfm.comp (measurable_const.prodMk measurable_id)
    have hlog := memLp_log_div_weightedDensity hft
      (fun x => le_max_right _ _) ht
      (measurable_const : Measurable (fun _ : Space d => (1 : ℝ)))
      (fun _ => zero_le_one) (fun _ => le_rfl) hε
    have hlog' : MemLp (fun x => Real.log (f (t, x) + ε)) 2 ν := by
      simpa only [one_pow, ENNReal.ofReal_one, ← Pi.one_def, withDensity_one, div_one] using hlog
    exact (hlog'.neg.sub (memLp_const (V t))).integrable_sq
  have hQeq : (fun t => ∫ x, (v (t, x) - V t)^2 ∂ν) =ᵐ[T] Q := by
    filter_upwards [hfib] with t ht
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae ht] with x hx
    dsimp only [v]
    rw [← hx]
  have hmodelQi : IntegrableOn (fun t => ∫ x, (v (t, x) - V t)^2 ∂ν)
      (Ioo (-1) 1) volume := hQi.congr hQeq.symm
  have hmodelClosed : ∀ r t : ℝ,
      r ∈ Icc (-1) 1 → t ∈ Icc (-1) 1 → r ≤ t →
      V t - V r + c * (∫ z in r..t, ∫ x, (v (z, x) - V z)^2 ∂ν) ≤
        C * (t - r) := by
    intro r t hr ht hrt
    have heqcc : (fun z => ∫ x, (v (z, x) - V z)^2 ∂ν) =ᵐ[
        volume.restrict (Icc r t)] Q := by
      have hlocal := hQeq.filter_mono (ae_mono (Measure.restrict_mono
        (Ioo_subset_Ioo hr.1 ht.2) le_rfl))
      have hμ : (volume : Measure ℝ).restrict (Ioo r t) = volume.restrict (Icc r t) :=
        restrict_Ioo_eq_restrict_Icc
      exact Eq.mp (congrArg (fun μ : Measure ℝ =>
        (fun z => ∫ x, (v (z, x) - V z)^2 ∂ν) =ᵐ[μ] Q) hμ) hlocal
    have heqI : (fun z => ∫ x, (v (z, x) - V z)^2 ∂ν) =ᵐ[
        volume.restrict (uIoc r t)] Q := by
      apply heqcc.filter_mono (ae_mono (Measure.restrict_mono _ le_rfl))
      simpa only [uIcc_of_le hrt] using (uIoc_subset_uIcc : uIoc r t ⊆ uIcc r t)
    rw [intervalIntegral.integral_congr_ae_restrict heqI]
    exact hclosed r t hr ht hrt
  have hdist := hdistribution V v hVAC hvm hmodelQi hsquares hmodelClosed
  -- Transfer arbitrary raw predicates by AE set equality; raw level sets
  -- need not be measurable. Both half-cylinder measures lie below T × volume.
  have hufHalf {l r : ℝ} (hsub : Ioo l r ⊆ Ioo (-1 : ℝ) 1) :
      u =ᵐ[(volume.restrict (Ioo l r)).prod ν] f := by
    exact huf.filter_mono (ae_mono (Measure.prod_mono
      (Measure.restrict_mono hsub le_rfl) Measure.restrict_le_self))
  have hfuture := hufHalf (l := 0) (r := 1) (by
    intro t ht
    exact ⟨by linarith only [ht.1], ht.2⟩)
  have hpast := hufHalf (l := -1) (r := 0) (by
    intro t ht
    exact ⟨ht.1, by linarith only [ht.2]⟩)
  refine ⟨V 0, ?_⟩
  intro q hq
  obtain ⟨hplus, hminus⟩ := hdist q hq
  constructor
  · rw [spacetime_restrict_eq_prod]
    have heq : {z | Real.log (u z + ε) < -q - V 0} =ᵐ[
        (volume.restrict (Ioo 0 1)).prod ν] {z | V 0 + q < v z} := by
      filter_upwards [hfuture] with z hz
      simp only [v, ← hz]
      constructor <;> intro hh <;> linarith only [hh]
    exact (measure_congr heq).le.trans hplus
  · rw [spacetime_restrict_eq_prod]
    have heq : {z | q - V 0 < Real.log (u z + ε)} =ᵐ[
        (volume.restrict (Ioo (-1) 0)).prod ν] {z | v z < V 0 - q} := by
      filter_upwards [hpast] with z hz
      simp only [v, ← hz]
      constructor <;> intro hh <;> linarith only [hh]
    exact (measure_congr heq).le.trans hminus

end MathLeanDirichletHeatKernelBounds.Internal.Interior
