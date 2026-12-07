/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.RadialIntegrals
public import Mathlib.MeasureTheory.Function.LpSeminorm.ChebyshevMarkov

/-! Level sets used in the fractional Sobolev argument. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open MeasureTheory Set
open scoped ENNReal

variable {d : ℕ}

/-- If a ball has at least twice the volume of `A`, its complement in the ball
still has volume at least that of `A`. -/
theorem measure_ball_sdiff_lower_bound (x : Space d) (R : ℝ)
    {A : Set (Space d)} (hA : MeasurableSet A)
    (hAfin : (volume : Measure (Space d)) A < ∞)
    (hball : (volume : Measure (Space d)) A + (volume : Measure (Space d)) A ≤
      (volume : Measure (Space d)) (Metric.ball x R)) :
    (volume : Measure (Space d)) A ≤
      (volume : Measure (Space d)) (Metric.ball x R \ A) := by
  have h : (volume : Measure (Space d)) (Metric.ball x R) =
      (volume : Measure (Space d)) (Metric.ball x R ∩ A) +
      (volume : Measure (Space d)) (Metric.ball x R \ A) :=
    (measure_inter_add_sdiff (Metric.ball x R) hA).symm
  have hle : (volume : Measure (Space d)) A + (volume : Measure (Space d)) A ≤
      (volume : Measure (Space d)) A +
      (volume : Measure (Space d)) (Metric.ball x R \ A) := by
    calc
      _ ≤ (volume : Measure (Space d)) (Metric.ball x R) := hball
      _ = (volume : Measure (Space d)) (Metric.ball x R ∩ A) +
        (volume : Measure (Space d)) (Metric.ball x R \ A) := h
      _ ≤ _ := add_le_add (measure_mono inter_subset_right) le_rfl
  exact (ENNReal.add_le_add_iff_left hAfin.ne).mp hle

/-- A radius whose ball has exactly twice the finite positive volume of `A`. -/
theorem exists_double_volume_ball (hd : 0 < d) {A : Set (Space d)}
    (hApos : 0 < (volume : Measure (Space d)) A)
    (hAfin : (volume : Measure (Space d)) A < ∞) (x : Space d) :
    ∃ R : ℝ, R =
      (2 * (volume : Measure (Space d)).real A /
        (volume : Measure (Space d)).real (Metric.ball (0 : Space d) 1)) ^
        ((d : ℝ)⁻¹) ∧ 0 < R ∧
      (volume : Measure (Space d)) (Metric.ball x R) =
        (volume : Measure (Space d)) A + (volume : Measure (Space d)) A := by
  let m := (volume : Measure (Space d)).real A
  let V := (volume : Measure (Space d)).real (Metric.ball (0 : Space d) 1)
  have hm : 0 < m := ENNReal.toReal_pos hApos.ne' hAfin.ne
  have hV : 0 < V := unit_ball_volume_real_pos hd
  let R := (2 * m / V) ^ ((d : ℝ)⁻¹)
  have hb : 0 < 2 * m / V := by positivity
  have hR : 0 < R := Real.rpow_pos_of_pos hb _
  have hd0 : d ≠ 0 := Nat.ne_of_gt hd
  have hRpow : R ^ d = 2 * m / V := by
    exact Real.rpow_inv_natCast_pow hb.le hd0
  refine ⟨R, rfl, hR, ?_⟩
  apply (ENNReal.toReal_eq_toReal_iff' (ball_volume_pos_finite x hR).2.ne
    (by finiteness : (volume : Measure (Space d)) A +
      (volume : Measure (Space d)) A ≠ ∞)).mp
  rw [← Measure.real_def, ball_volume_real_eq_radius_pow hd x hR]
  change R ^ d * V = _
  rw [hRpow, div_mul_cancel₀ _ hV.ne']
  rw [ENNReal.toReal_add hAfin.ne hAfin.ne]
  simp [m, Measure.real_def]
  ring

/-- On the part of a ball outside `A`, the singular kernel is bounded below by
its value at the radius. The center has zero volume. -/
theorem kernel_lintegral_ge_ball_mass (hd : 0 < d) {s : ℝ} (hs : 0 < s)
    {A : Set (Space d)} (hA : MeasurableSet A) (x : Space d)
    {R : ℝ} (_hR : 0 < R) :
    (volume : Measure (Space d)) (Metric.ball x R \ A) *
        ENNReal.ofReal (R ^ (-(d : ℝ) - 2 * s)) ≤
      ∫⁻ y : Space d in Aᶜ,
        ENNReal.ofReal (‖y - x‖ ^ (-(d : ℝ) - 2 * s)) := by
  let : NeZero d := ⟨Nat.ne_of_gt hd⟩
  let B : Set (Space d) := (Metric.ball x R \ A) \ {x}
  have hB : MeasurableSet B := (measurableSet_ball.diff hA).diff (measurableSet_singleton x)
  have hBm : (volume : Measure (Space d)) B =
      (volume : Measure (Space d)) (Metric.ball x R \ A) := by
    exact measure_sdiff_null (by simp : (volume : Measure (Space d)) {x} = 0)
  have hconst : (∫⁻ _y : Space d in B,
      ENNReal.ofReal (R ^ (-(d : ℝ) - 2 * s))) =
      ENNReal.ofReal (R ^ (-(d : ℝ) - 2 * s)) *
        (volume : Measure (Space d)) B := by simp
  rw [mul_comm, ← hBm, ← hconst]
  calc
    (∫⁻ _y : Space d in B, ENNReal.ofReal (R ^ (-(d : ℝ) - 2 * s))) ≤
        (∫⁻ y : Space d in B,
          ENNReal.ofReal (‖y - x‖ ^ (-(d : ℝ) - 2 * s))) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem hB] with y hy
      have hyR : ‖y - x‖ < R := by
        simpa [B, Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hy.1.1
      have hyx : y ≠ x := by simpa [B] using hy.2
      have hyn : 0 < ‖y - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hyx)
      apply ENNReal.ofReal_le_ofReal
      apply Real.rpow_le_rpow_of_nonpos hyn hyR.le
      have : (0 : ℝ) < d := by exact_mod_cast hd
      linarith
    _ ≤ ∫⁻ y : Space d in Aᶜ,
        ENNReal.ofReal (‖y - x‖ ^ (-(d : ℝ) - 2 * s)) := by
      apply lintegral_mono_set
      intro y hy
      exact hy.1.2

/-- Algebraic normalization of the ball argument. -/
theorem double_volume_kernel_scale (hd : 0 < d) {s m V : ℝ}
    (hm : 0 < m) (hV : 0 < V) :
    m * (((2 * m / V) ^ ((d : ℝ)⁻¹)) ^ (-(d : ℝ) - 2 * s)) =
      (((2 / V) ^ ((d : ℝ)⁻¹)) ^ (-(d : ℝ) - 2 * s)) *
        m ^ (-2 * s / (d : ℝ)) := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hbase : 2 * m / V = (2 / V) * m := by ring
  have hmul : (d : ℝ)⁻¹ * (-(d : ℝ) - 2 * s) =
      -1 - 2 * s / (d : ℝ) := by field_simp
  rw [hbase, Real.mul_rpow (by positivity : 0 ≤ 2 / V) hm.le]
  rw [Real.mul_rpow (by positivity : 0 ≤ (2 / V) ^ ((d : ℝ)⁻¹))
    (by positivity : 0 ≤ m ^ ((d : ℝ)⁻¹))]
  rw [← Real.rpow_mul hm.le, hmul]
  calc
    m * (((2 / V) ^ ((d : ℝ)⁻¹)) ^ (-(d : ℝ) - 2 * s) *
      m ^ (-1 - 2 * s / (d : ℝ))) =
        (((2 / V) ^ ((d : ℝ)⁻¹)) ^ (-(d : ℝ) - 2 * s)) *
          (m ^ (1 : ℝ) * m ^ (-1 - 2 * s / (d : ℝ))) := by
            rw [Real.rpow_one]; ring
    _ = (((2 / V) ^ ((d : ℝ)⁻¹)) ^ (-(d : ℝ) - 2 * s)) *
          m ^ ((1 : ℝ) + (-1 - 2 * s / (d : ℝ))) := by rw [Real.rpow_add hm]
    _ = _ := by congr 1; ring_nf

/-- A positive constant depending only on dimension and fractional order. -/
def complementInteractionConstant (d : ℕ) (s : ℝ) : ℝ :=
  (((2 / (volume : Measure (Space d)).real (Metric.ball (0 : Space d) 1)) ^
    ((d : ℝ)⁻¹)) ^ (-(d : ℝ) - 2 * s))

theorem complementInteractionConstant_pos (hd : 0 < d) (s : ℝ) :
    0 < complementInteractionConstant d s := by
  unfold complementInteractionConstant
  have hV := unit_ball_volume_real_pos hd
  positivity

/-- Uniform lower bound for interaction with the complement of a positive,
finite-volume measurable set. The integral is retained in `ENNReal`. -/
theorem complement_interaction_lower_bound (hd : 0 < d) {s : ℝ} (hs : 0 < s)
    {A : Set (Space d)} (hA : MeasurableSet A)
    (hApos : 0 < (volume : Measure (Space d)) A)
    (hAfin : (volume : Measure (Space d)) A < ∞)
    (x : Space d) :
    ENNReal.ofReal (complementInteractionConstant d s *
      ((volume : Measure (Space d)).real A) ^ (-2 * s / (d : ℝ))) ≤
      ∫⁻ y : Space d in Aᶜ,
        ENNReal.ofReal (‖y - x‖ ^ (-(d : ℝ) - 2 * s)) := by
  obtain ⟨R, hRform, hR, hball⟩ := exists_double_volume_ball hd hApos hAfin x
  let m := (volume : Measure (Space d)).real A
  let V := (volume : Measure (Space d)).real (Metric.ball (0 : Space d) 1)
  have hm : 0 < m := ENNReal.toReal_pos hApos.ne' hAfin.ne
  have hV : 0 < V := unit_ball_volume_real_pos hd
  have hmass := measure_ball_sdiff_lower_bound x R hA hAfin hball.symm.le
  have hkernel := kernel_lintegral_ge_ball_mass hd hs hA x hR
  have hmain : (volume : Measure (Space d)) A *
      ENNReal.ofReal (R ^ (-(d : ℝ) - 2 * s)) ≤
      ∫⁻ y : Space d in Aᶜ,
        ENNReal.ofReal (‖y - x‖ ^ (-(d : ℝ) - 2 * s)) :=
    (by calc
      _ ≤ (volume : Measure (Space d)) (Metric.ball x R \ A) *
          ENNReal.ofReal (R ^ (-(d : ℝ) - 2 * s)) := by gcongr
      _ ≤ _ := hkernel)
  calc
    ENNReal.ofReal (complementInteractionConstant d s * m ^ (-2 * s / (d : ℝ))) =
        ENNReal.ofReal (m * R ^ (-(d : ℝ) - 2 * s)) := by
      rw [hRform]
      exact congrArg ENNReal.ofReal (double_volume_kernel_scale hd hm hV).symm
    _ = (volume : Measure (Space d)) A *
        ENNReal.ofReal (R ^ (-(d : ℝ) - 2 * s)) := by
      rw [ENNReal.ofReal_mul hm.le]
      exact congrArg (· * ENNReal.ofReal (R ^ (-(d : ℝ) - 2 * s)))
        (ENNReal.ofReal_toReal hAfin.ne)
    _ ≤ _ := hmain

/-- The positive superlevel set of a measurable scalar function is measurable. -/
theorem measurableSet_abs_superlevel {v : Space d → ℝ} (hv : Measurable v)
    (t : ℝ) : MeasurableSet {y : Space d | t < |v y|} := by
  exact (continuous_abs.measurable.comp hv) measurableSet_Ioi

/-- Positive superlevel sets of L² functions have finite volume. -/
theorem measure_abs_superlevel_lt_top {v : Space d → ℝ}
    (hv : MemLp v 2 volume) {t : ℝ} (ht : 0 < t) :
    (volume : Measure (Space d)) {y | t < |v y|} < ∞ := by
  have h := hv.meas_ge_lt_top (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    (by norm_num : (2 : ℝ≥0∞) ≠ ∞) (show (Real.toNNReal t) ≠ 0 by
      exact ne_of_gt (Real.toNNReal_pos.mpr ht))
  apply lt_of_le_of_lt _ h
  apply measure_mono
  intro y hy
  change (Real.toNNReal t : ℝ) ≤ ‖v y‖
  rw [Real.coe_toNNReal _ (le_of_lt ht), Real.norm_eq_abs]
  exact hy.le

end MathLeanDirichletHeatKernelBounds.Internal
