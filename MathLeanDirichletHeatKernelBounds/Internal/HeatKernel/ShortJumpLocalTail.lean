/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.RadialIntegrals
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.KernelBasics
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Hilbert.TruncatedForms
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Local tail control for the literal finite-range jump truncation. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set Metric
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ENNReal

/-- The dimensional factor from the volume of a ball of radius `2 * ρ`. -/
def shortJumpLocalTailConstant (d : ℕ) : ℝ :=
  Real.sqrt ((2 : ℝ) ^ d *
    (volume : Measure (Space d)).real (Metric.ball (0 : Space d) 1))

theorem shortJumpLocalTailConstant_pos {d : ℕ} (hd : 0 < d) :
    0 < shortJumpLocalTailConstant d := by
  unfold shortJumpLocalTailConstant
  apply Real.sqrt_pos.2
  exact mul_pos (pow_pos (by norm_num : (0 : ℝ) < 2) _)
    (unit_ball_volume_real_pos hd)

/-- The far annulus is separated from the inner ball by the literal gap `r / 2`. -/
theorem shortJump_far_separated {d : ℕ} {x₀ x y : Space d} {R r : ℝ}
    (_hr : 0 < r) (hx : x ∈ Metric.ball x₀ (R + r / 2))
    (hy : y ∉ Metric.ball x₀ (R + r)) :
    r / 2 ≤ ‖x - y‖ := by
  have hxnorm : ‖x - x₀‖ < R + r / 2 := by
    simpa only [Metric.mem_ball, dist_eq_norm] using hx
  have hynorm : R + r ≤ ‖y - x₀‖ := by
    apply le_of_not_gt
    simpa only [Metric.mem_ball, dist_eq_norm] using hy
  have htriangle : ‖y - x₀‖ ≤ ‖x - y‖ + ‖x - x₀‖ := by
    calc
      ‖y - x₀‖ = ‖(y - x) + (x - x₀)‖ := by congr 1; abel
      _ ≤ ‖y - x‖ + ‖x - x₀‖ := norm_add_le _ _
      _ = ‖x - y‖ + ‖x - x₀‖ := by rw [norm_sub_rev]
  linarith only [hynorm, hxnorm, htriangle]

/-- If the pair lies in the exact short-jump support, its far endpoint lies in
the doubled localization ball. The cutoff hypothesis is `≤ ρ`, as in the
definition of `jumpTruncatedKernel`. -/
theorem shortJump_support_inside_double_ball {d : ℕ} {x₀ x y : Space d}
    {R r ρ : ℝ} (hfit : R + r / 2 ≤ ρ)
    (hx : x ∈ Metric.ball x₀ (R + r / 2)) (hshort : ‖x - y‖ ≤ ρ) :
    y ∈ Metric.ball x₀ (2 * ρ) := by
  have hxnorm : ‖x - x₀‖ < R + r / 2 := by
    simpa only [Metric.mem_ball, dist_eq_norm] using hx
  have htriangle : ‖y - x₀‖ ≤ ‖x - y‖ + ‖x - x₀‖ := by
    calc
      ‖y - x₀‖ = ‖(y - x) + (x - x₀)‖ := by congr 1; abel
      _ ≤ ‖y - x‖ + ‖x - x₀‖ := norm_add_le _ _
      _ = ‖x - y‖ + ‖x - x₀‖ := by rw [norm_sub_rev]
  rw [Metric.mem_ball, dist_eq_norm]
  linarith only [hxnorm, hfit, hshort, htriangle]

/-- The real short-jump kernel has the original upper bound at the separated
scale. No lower estimate for the truncated kernel is asserted. -/
theorem jumpTruncatedKernel_real_gap_bound {d : ℕ} {s lambda Lambda : ℝ}
    {K : Kernel d} (hd : 0 < d) (hs : 0 < s)
    (hK : IsEllipticKernel s lambda Lambda K) (hlambda : 0 < lambda)
    (hLambda : lambda ≤ Lambda) (ρ r t : ℝ) (hr : 0 < r)
    {x y : Space d} (hsep : r / 2 ≤ ‖x - y‖) :
    (jumpTruncatedKernel K ρ t x y).toReal ≤
      Lambda / (r / 2) ^ ((d : ℝ) + 2 * s) := by
  have hgap : 0 < r / 2 := half_pos hr
  have hdist : 0 < ‖x - y‖ := lt_of_lt_of_le hgap hsep
  have hxy : x ≠ y := by
    intro h
    subst y
    simp at hdist
  have hq : 0 ≤ (d : ℝ) + 2 * s := by positivity
  have hpow : (r / 2) ^ ((d : ℝ) + 2 * s) ≤
      ‖x - y‖ ^ ((d : ℝ) + 2 * s) :=
    Real.rpow_le_rpow (by positivity) hsep hq
  have hdiv : Lambda / ‖x - y‖ ^ ((d : ℝ) + 2 * s) ≤
      Lambda / (r / 2) ^ ((d : ℝ) + 2 * s) :=
    div_le_div_of_nonneg_left (le_trans hlambda.le hLambda)
      (Real.rpow_pos_of_pos hgap _) hpow
  by_cases hcut : ‖x - y‖ ≤ ρ
  · simp only [jumpTruncatedKernel, ite_eq_left hcut]
    exact ((kernel_toReal_bounds hK hlambda hLambda t hxy).2).trans hdiv
  · simp only [jumpTruncatedKernel, ite_eq_right hcut, ENNReal.toReal_zero]
    exact div_nonneg (hlambda.le.trans hLambda) (Real.rpow_nonneg hgap.le _)

private theorem shortJump_ball_sqrt_volume {d : ℕ} (hd : 0 < d)
    (x₀ : Space d) {ρ : ℝ} (hρ : 0 < ρ) :
    Real.sqrt ((volume : Measure (Space d)).real (Metric.ball x₀ (2 * ρ))) =
      shortJumpLocalTailConstant d * ρ ^ ((d : ℝ) / 2) := by
  have h2ρ : 0 < 2 * ρ := by positivity
  have hunit : 0 ≤
      (volume : Measure (Space d)).real (Metric.ball (0 : Space d) 1) :=
    measureReal_nonneg
  have hfactor : (2 * ρ) ^ d *
      (volume : Measure (Space d)).real (Metric.ball (0 : Space d) 1) =
      ((2 : ℝ) ^ d *
        (volume : Measure (Space d)).real (Metric.ball (0 : Space d) 1)) *
        ρ ^ (d : ℝ) := by
    rw [mul_pow, ← Real.rpow_natCast ρ d]
    ring
  rw [ball_volume_real_eq_radius_pow hd x₀ h2ρ, hfactor]
  unfold shortJumpLocalTailConstant
  have hRoot : Real.sqrt (ρ ^ (d : ℝ)) = ρ ^ ((d : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hρ.le]
    congr 1
    ring
  rw [Real.sqrt_mul (mul_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _) hunit), hRoot]

private theorem shortJumpLocalTail_l1_bound {d : ℕ} (hd : 0 < d)
    (x₀ : Space d) {ρ : ℝ} (hρ : 0 < ρ) (u : Space d → ℝ)
    (hu : MemLp u 2 (volume : Measure (Space d))) :
    (∫ y in Metric.ball x₀ (2 * ρ), |u y|) ≤
      shortJumpLocalTailConstant d * ρ ^ ((d : ℝ) / 2) *
        Real.sqrt (∫ y in Metric.ball x₀ (2 * ρ), u y ^ 2) := by
  let B : Set (Space d) := Metric.ball x₀ (2 * ρ)
  let μ : Measure (Space d) := (volume : Measure (Space d)).restrict B
  let E : ℝ := ∫ y in B, u y ^ 2
  let V : ℝ := (volume : Measure (Space d)).real B
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have hu' : MemLp u (ENNReal.ofReal (2 : ℝ)) μ := by
    simpa only [μ, ENNReal.ofReal_ofNat] using
      (hu.mono_measure Measure.restrict_le_self)
  have hone : MemLp (fun _ : Space d => (1 : ℝ))
      (ENNReal.ofReal (2 : ℝ)) μ := by
    simpa only [ENNReal.ofReal_ofNat] using
      (memLp_const (1 : ℝ) : MemLp _ 2 μ)
  have hcs := integral_mul_norm_le_Lp_mul_Lq
    (μ := μ) (p := (2 : ℝ)) (q := (2 : ℝ))
    Real.HolderConjugate.two_two hu' hone
  simp only [Real.norm_eq_abs, one_div] at hcs
  have hsq : (∫ y, |u y| ^ (2 : ℝ) ∂μ) = E := by
    change (∫ y, |u y| ^ (2 : ℝ) ∂μ) = ∫ y, u y ^ 2 ∂μ
    apply integral_congr_ae
    filter_upwards [] with y
    rw [Real.rpow_two, sq_abs]
  have honeInt : (∫ y, |(1 : ℝ)| ^ (2 : ℝ) ∂μ) = V := by
    simp [V, μ, B, Measure.real_def]
  rw [hsq, honeInt] at hcs
  have hcs' : (∫ y, |u y| ∂μ) ≤ Real.sqrt E * Real.sqrt V := by
    simpa only [abs_one, mul_one, one_div, Real.sqrt_eq_rpow] using hcs
  have hscale : Real.sqrt V =
      shortJumpLocalTailConstant d * ρ ^ ((d : ℝ) / 2) := by
    dsimp [V, B, μ]
    exact shortJump_ball_sqrt_volume hd x₀ hρ
  calc
    (∫ y in Metric.ball x₀ (2 * ρ), |u y|) = ∫ y, |u y| ∂μ := by
      rfl
    _ ≤ Real.sqrt E * Real.sqrt V := by
      simpa only [B] using hcs'
    _ = Real.sqrt (∫ y in Metric.ball x₀ (2 * ρ), u y ^ 2) *
        (shortJumpLocalTailConstant d * ρ ^ ((d : ℝ) / 2)) := by
      rw [hscale]
    _ = _ := by ring

private theorem jumpTruncatedKernel_real_measurable_section {d : ℕ}
    {s lambda Lambda : ℝ} {K : Kernel d}
    (hK : IsEllipticKernel s lambda Lambda K) (ρ t : ℝ) (x : Space d) :
    Measurable (fun y : Space d => (jumpTruncatedKernel K ρ t x y).toReal) := by
  let J : ℝ × Space d × Space d → ℝ≥0∞ :=
    fun z => jumpTruncatedKernel K ρ z.1 z.2.1 z.2.2
  let sectionMap : Space d → ℝ × Space d × Space d := fun y => (t, x, y)
  have hJ : Measurable J := jumpTruncatedKernel_measurable hK ρ
  have hSection : Measurable sectionMap :=
    measurable_const.prodMk (measurable_const.prodMk measurable_id)
  have hSlice : Measurable (J ∘ sectionMap) := hJ.comp hSection
  change Measurable (ENNReal.toReal ∘ (J ∘ sectionMap))
  exact ENNReal.measurable_toReal.comp hSlice

/-- The separated tail for the literal finite-range kernel is integrable for
global `L²` data, with the sharp local `L²(B_{2ρ})` mass on the right. -/
theorem shortJump_far_tail_integrable_and_bound {d : ℕ}
    {s lambda Lambda : ℝ} {K : Kernel d}
    (hd : 0 < d) (hs : 0 < s)
    (hK : IsEllipticKernel s lambda Lambda K)
    (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda)
    {ρ : ℝ} (hρ : 0 < ρ) (t : ℝ) (x₀ x : Space d) (R r : ℝ)
    (hr : 0 < r) (hfit : R + r / 2 ≤ ρ)
    (hx : x ∈ Metric.ball x₀ (R + r / 2))
    (u : Space d → ℝ) (hu : MemLp u 2 (volume : Measure (Space d))) :
    IntegrableOn
        (fun y => |u y| * (jumpTruncatedKernel K ρ t x y).toReal)
        (Metric.ball x₀ (R + r))ᶜ volume ∧
      (∫ y in (Metric.ball x₀ (R + r))ᶜ,
          |u y| * (jumpTruncatedKernel K ρ t x y).toReal) ≤
        shortJumpLocalTailConstant d * Lambda *
          (r / 2) ^ (-((d : ℝ) + 2 * s)) *
          ρ ^ ((d : ℝ) / 2) *
          Real.sqrt (∫ y in Metric.ball x₀ (2 * ρ), u y ^ 2) := by
  let B : Set (Space d) := Metric.ball x₀ (2 * ρ)
  let F : Set (Space d) := (Metric.ball x₀ (R + r))ᶜ
  let f : Space d → ℝ := fun y => |u y| * (jumpTruncatedKernel K ρ t x y).toReal
  let G : Space d → ℝ := B.indicator (fun y =>
    (Lambda / (r / 2) ^ ((d : ℝ) + 2 * s)) * |u y|)
  let M : ℝ := Lambda / (r / 2) ^ ((d : ℝ) + 2 * s)
  change IntegrableOn f F volume ∧
    (∫ y in F, f y) ≤ shortJumpLocalTailConstant d * Lambda *
      (r / 2) ^ (-((d : ℝ) + 2 * s)) *
      ρ ^ ((d : ℝ) / 2) * Real.sqrt (∫ y in B, u y ^ 2)
  have hB : MeasurableSet B := Metric.isOpen_ball.measurableSet
  have hF : MeasurableSet F := Metric.isOpen_ball.measurableSet.compl
  have hM : 0 ≤ M :=
    div_nonneg (hlambda.le.trans hLambda) (Real.rpow_nonneg (half_pos hr).le _)
  have hUabs : IntegrableOn (fun y : Space d => |u y|) B volume := by
    let μ : Measure (Space d) := (volume : Measure (Space d)).restrict B
    let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
    have hu' : MemLp u 2 μ := by
      simpa only [μ] using (hu.mono_measure Measure.restrict_le_self)
    have hu1 : MemLp u 1 μ :=
      hu'.mono_exponent (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    have huInt : Integrable u μ := memLp_one_iff_integrable.mp hu1
    change Integrable (fun y : Space d => |u y|) μ
    simpa only [Real.norm_eq_abs] using huInt.norm
  have hG : Integrable G volume := by
    change Integrable (B.indicator
      (fun y : Space d => (Lambda / (r / 2) ^ ((d : ℝ) + 2 * s)) * |u y|)) volume
    exact (integrable_indicator_iff hB).mpr (hUabs.const_mul M)
  have hkernel := jumpTruncatedKernel_real_measurable_section hK ρ t x
  have hf : AEStronglyMeasurable f volume := by
    have huabs : AEStronglyMeasurable (fun y : Space d => |u y|) volume := by
      simpa only [Real.norm_eq_abs] using hu.aestronglyMeasurable.norm
    exact (huabs.mul hkernel.aestronglyMeasurable)
  have hFindicator : AEStronglyMeasurable (F.indicator f) volume :=
    hf.indicator hF
  have hmajorant (y : Space d) : ‖F.indicator f y‖ ≤ G y := by
    change ‖F.indicator f y‖ ≤ B.indicator
      (fun z : Space d => M * |u z|) y
    by_cases hyF : y ∈ F
    · rw [Set.indicator_of_mem hyF]
      by_cases hyB : y ∈ B
      · rw [Set.indicator_of_mem hyB]
        have hsep := shortJump_far_separated hr hx hyF
        have hk := jumpTruncatedKernel_real_gap_bound hd hs hK hlambda hLambda
          ρ r t hr hsep
        have hf0 : 0 ≤ f y := by
          dsimp [f]
          exact mul_nonneg (abs_nonneg _) ENNReal.toReal_nonneg
        rw [Real.norm_eq_abs, abs_of_nonneg hf0]
        have hprod := mul_le_mul_of_nonneg_left hk (abs_nonneg (u y))
        simpa [f, M, mul_comm] using hprod
      · rw [Set.indicator_of_notMem hyB]
        have hcut : ¬ ‖x - y‖ ≤ ρ := by
          intro hcut
          exact hyB (shortJump_support_inside_double_ball hfit hx hcut)
        simp [f, jumpTruncatedKernel, hcut]
    · rw [Set.indicator_of_notMem hyF]
      have hG0 : 0 ≤ G y := by
        by_cases hyB : y ∈ B
        · simpa only [G, Set.indicator_of_mem hyB] using mul_nonneg hM (abs_nonneg (u y))
        · simp [G, hyB]
      simpa using hG0
  have hmajorant_le (y : Space d) : F.indicator f y ≤ G y := by
    have hnorm : |F.indicator f y| ≤ G y := by
      simpa only [Real.norm_eq_abs] using hmajorant y
    exact (le_abs_self _).trans hnorm
  have hindicatorInt : Integrable (F.indicator f) volume :=
    hG.mono' hFindicator (Filter.Eventually.of_forall hmajorant)
  have htailInt : IntegrableOn f F volume :=
    (integrable_indicator_iff hF).mp hindicatorInt
  have htailLe : (∫ y in F, f y) ≤ M * (∫ y in B, |u y|) := by
    calc
      (∫ y in F, f y) = ∫ y, F.indicator f y := (integral_indicator hF).symm
      _ ≤ ∫ y, G y := integral_mono_ae hindicatorInt hG
        (Filter.Eventually.of_forall hmajorant_le)
      _ = ∫ y in B,
          (Lambda / (r / 2) ^ ((d : ℝ) + 2 * s)) * |u y| := by
        exact integral_indicator hB
      _ = M * (∫ y in B, |u y|) := integral_const_mul _ _
  have hL1 := shortJumpLocalTail_l1_bound hd x₀ hρ u hu
  have hfinal :=
    mul_le_mul_of_nonneg_left hL1 hM
  have hMexp : M = Lambda * (r / 2) ^ (-((d : ℝ) + 2 * s)) := by
    dsimp [M]
    rw [Real.rpow_neg (le_of_lt (half_pos hr))]
    ring
  have hbound : (∫ y in F, f y) ≤
      shortJumpLocalTailConstant d * Lambda *
        (r / 2) ^ (-((d : ℝ) + 2 * s)) *
        ρ ^ ((d : ℝ) / 2) * Real.sqrt (∫ y in B, u y ^ 2) := by
    calc
      (∫ y in F, f y) ≤ M * (∫ y in B, |u y|) := htailLe
      _ ≤ M * (shortJumpLocalTailConstant d * ρ ^ ((d : ℝ) / 2) *
            Real.sqrt (∫ y in B, u y ^ 2)) := hfinal
      _ = _ := by rw [hMexp]; ring
  exact ⟨htailInt, hbound⟩

end MathLeanDirichletHeatKernelBounds.Internal.Variational
