/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.StationaryMassTailExcess
public import Mathlib.MeasureTheory.Integral.Average
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.ExpandingBallGrowthLimit
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.RadialIntegrals
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.Tails
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.ExteriorPowerTail
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.CylinderAverages

/-! The stationary interior excess centered at the actual ball mean. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Metric Set
open scoped ENNReal

/-- The actual ball mean centers both the local oscillation and the tail. -/
def stationaryMeanTail {d : ℕ} (s : ℝ) (u : Space d → ℝ) (x₀ : Space d) (r : ℝ) : ℝ :=
  stationaryMassTail s (fun x => u x - (⨍ y in ball x₀ r, u y)) x₀ r

theorem stationaryMeanTail_nonneg {d : ℕ} (s : ℝ) (u : Space d → ℝ)
    (x₀ : Space d) {r : ℝ} (hr : 0 ≤ r) : 0 ≤ stationaryMeanTail s u x₀ r :=
  stationaryMassTail_nonneg s _ x₀ hr

theorem stationary_weightedTail_const_lt_top {d : ℕ} (hd : 0 < d)
    {s : ℝ} (hs : 0 < s) (a : ℝ) :
    weightedTailNorm s (fun _ : Space d => a) < ∞ := by
  apply weightedTailNorm_lt_top_of_pointwise_subcritical_growth hd s 0 |a| hs le_rfl
    (by positivity) (abs_nonneg _) aemeasurable_const
  intro x
  rw [Real.rpow_zero, mul_one]

theorem stationary_weightedTail_sub_const_lt_top {d : ℕ} (hd : 0 < d)
    {s : ℝ} (hs : 0 < s) (u : Space d → ℝ) (hu : AEMeasurable u volume)
    (hW : weightedTailNorm s u < ∞) (a : ℝ) :
    weightedTailNorm s (fun x => u x - a) < ∞ := by
  simp only [sub_eq_add_neg]
  exact (weightedTailNorm_add_le_ae s hu aemeasurable_const).trans_lt
    (ENNReal.add_lt_top.mpr ⟨hW, stationary_weightedTail_const_lt_top hd hs (-a)⟩)

theorem stationaryMassTail_const_le_exists {d : ℕ} (hd : 0 < d) {s : ℝ} (hs : 0 < s) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : ℝ) (x₀ : Space d) (r : ℝ), 0 < r →
      stationaryMassTail s (fun _ => a) x₀ r ≤ C * r ^ d * |a| := by
  obtain ⟨P, hP, hTail⟩ := tail_le_of_exterior_power_exists hd (s := s) (κ := 0) (by positivity)
  let V := (volume : Measure (Space d)).real (ball (0 : Space d) 1)
  refine ⟨V + P, add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg hP, ?_⟩
  intro a x₀ r hr
  have h := hTail (fun _ => a) x₀ r |a| hr (abs_nonneg _) (fun _ _ => by rw [Real.rpow_zero,
    mul_one])
  rw [Real.rpow_zero, mul_one] at h
  have hf := h.trans_lt ENNReal.ofReal_lt_top
  have hReal := (ENNReal.toReal_le_toReal hf.ne ENNReal.ofReal_ne_top).2 h
  rw [ENNReal.toReal_ofReal (mul_nonneg hP.le (abs_nonneg _))] at hReal
  dsimp only [stationaryMassTail]
  rw [integral_const, smul_eq_mul, measureReal_restrict_apply_univ, ball_volume_real_eq_radius_pow
    hd x₀ hr]
  calc
    _ ≤ r ^ d * V * |a| + r ^ d * (P * |a|) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hReal (pow_nonneg hr.le _))
    _ = _ := by dsimp only [V]; ring

/-- The actual mean-centered excess is controlled by the excess about any
fixed constant, including the tail term contributed by changing centers. -/
theorem stationary_mean_tail_le_shift_exists {d : ℕ} (hd : 0 < d) {s : ℝ} (hs : 0 < s) :
    ∃ C : ℝ, 0 < C ∧ ∀ (u : Space d → ℝ), AEMeasurable u volume →
      weightedTailNorm s u < ∞ → ∀ (a : ℝ) (x₀ : Space d) (r : ℝ), 0 < r →
      stationaryMeanTail s u x₀ r ≤ C * stationaryMassTail s (fun x => u x - a) x₀ r := by
  obtain ⟨P, hP, hConst⟩ := stationaryMassTail_const_le_exists hd hs
  let V := (volume : Measure (Space d)).real (ball (0 : Space d) 1)
  have hV : 0 < V := unit_ball_volume_real_pos hd
  refine ⟨1 + P / V, by positivity, ?_⟩
  intro u hu hW a x₀ r hr
  let B := ball x₀ r
  let μ : Measure (Space d) := volume.restrict B
  let m := ⨍ y, u y ∂μ
  let w : Space d → ℝ := fun x => u x - a
  let c := a - m
  let c₀ : Space d → ℝ := fun _ => c
  let L := ∫ x in B, |w x|
  let E := stationaryMassTail s w x₀ r
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr measure_ball_ne_top
  let : NeZero μ := ⟨by
    rw [ne_eq, Measure.restrict_eq_zero]
    exact (measure_ball_pos _ _ hr).ne'⟩
  have hU : Integrable u μ := weightedTailNorm_integrableOn_ball hd s hs hu hW x₀ r hr
  have hMean := abs_average_sub_le_average_abs μ u hU a
  have hVol : μ.real univ = r ^ d * V := by
    change (volume.restrict B : Measure (Space d)).real univ = _
    rw [measureReal_restrict_apply_univ, ball_volume_real_eq_radius_pow hd x₀ hr]
  rw [average_eq μ (fun x => |u x - a|), smul_eq_mul, hVol] at hMean
  have hMean' : |c| ≤ (r ^ d * V)⁻¹ * L := by
    simpa only [c, m, abs_sub_comm a m, L, w] using hMean
  have hScale : r ^ d * |c| ≤ V⁻¹ * L := by
    refine (mul_le_mul_of_nonneg_left hMean' (pow_nonneg hr.le _)).trans_eq ?_
    rw [mul_inv_rev]
    calc
      _ = (r ^ d * (r ^ d)⁻¹) * (V⁻¹ * L) := by ring
      _ = _ := by rw [mul_inv_cancel₀ (pow_pos hr d).ne', one_mul]
  have hEq : (fun x => u x - m) = w + c₀ := by
    ext x
    dsimp only [w, c₀, c, Pi.add_apply]
    ring
  have hw := hu.sub aemeasurable_const (g := fun _ : Space d => a)
  have hwW := stationary_weightedTail_sub_const_lt_top hd hs u hu hW a
  have hAdd := stationaryMassTail_add_le_of_weighted hd hs w c₀ hw aemeasurable_const hwW
    (stationary_weightedTail_const_lt_top hd hs c) x₀ hr
  have hLocal : L ≤ E :=
    le_add_of_nonneg_right (mul_nonneg (pow_nonneg hr.le _) ENNReal.toReal_nonneg)
  change stationaryMassTail s (fun x => u x - m) x₀ r ≤ (1 + P / V) * E
  rw [hEq]
  calc
    _ ≤ E + stationaryMassTail s c₀ x₀ r := hAdd
    _ ≤ E + P * r ^ d * |c| := add_le_add le_rfl (hConst c x₀ r hr)
    _ ≤ E + P * (V⁻¹ * L) := by
      rw [mul_assoc P]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hScale hP.le)
    _ ≤ E + P * (V⁻¹ * E) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hLocal (inv_nonneg.mpr hV.le)) hP.le)
    _ = _ := by ring

/-- The actual means and both tail terms respect adding stationary profiles. -/
theorem stationaryMeanTail_add_le {d : ℕ} (hd : 0 < d) {s : ℝ} (hs : 0 < s)
    (u v : Space d → ℝ) (hu : AEMeasurable u volume) (hv : AEMeasurable v volume)
    (huW : weightedTailNorm s u < ∞) (hvW : weightedTailNorm s v < ∞)
    (x₀ : Space d) {r : ℝ} (hr : 0 < r) :
    stationaryMeanTail s (u + v) x₀ r ≤ stationaryMeanTail s u x₀ r + stationaryMeanTail s v x₀
      r := by
  let μ : Measure (Space d) := volume.restrict (ball x₀ r)
  have huI : Integrable u μ := weightedTailNorm_integrableOn_ball hd s hs hu huW x₀ r hr
  have hvI : Integrable v μ := weightedTailNorm_integrableOn_ball hd s hs hv hvW x₀ r hr
  let a := ⨍ x, u x ∂μ
  let b := ⨍ x, v x ∂μ
  let U : Space d → ℝ := fun x => u x - a
  let W : Space d → ℝ := fun x => v x - b
  have hEq : (fun x => (u + v) x - (⨍ y, (u + v) y ∂μ)) = U + W := by
    rw [average_add huI hvI]
    ext x
    change (u x + v x) - (a + b) = (u x - a) + (v x - b)
    ring
  dsimp only [stationaryMeanTail]
  change stationaryMassTail s (fun x => (u + v) x - (⨍ y, (u + v) y ∂μ)) x₀ r ≤
    stationaryMassTail s U x₀ r + stationaryMassTail s W x₀ r
  rw [hEq]
  exact stationaryMassTail_add_le_of_weighted hd hs U W (hu.sub aemeasurable_const)
    (hv.sub aemeasurable_const) (stationary_weightedTail_sub_const_lt_top hd hs u hu huW a)
    (stationary_weightedTail_sub_const_lt_top hd hs v hv hvW b) x₀ hr

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic
