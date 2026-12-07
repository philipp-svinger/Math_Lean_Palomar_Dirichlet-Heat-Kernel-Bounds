/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.EnergyCutoff
public import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Weighted measure geometry for the actual ball cutoff. -/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace MathLeanDirichletHeatKernelBounds.Internal

variable {d : ℕ}

/-- The cutoff-square weighted volume on the ball of radius `2 * R`. -/
def ballCutoffWeightedMeasure (x₀ : Space d) (R : ℝ) (hR : 0 < R) : Measure (Space d) :=
  ((volume : Measure (Space d)).restrict (Metric.ball x₀ (2 * R))).withDensity
    (fun x => ENNReal.ofReal (ballCutoff x₀ R hR x ^ 2))

private theorem ballCutoff_eq_zero_of_not_mem_ball (x₀ : Space d) (R : ℝ)
    (hR : 0 < R) {x : Space d} (hx : x ∉ Metric.ball x₀ R) :
    ballCutoff x₀ R hR x = 0 := by
  by_contra hne
  have hsupp : x ∈ Function.support (ballCutoff x₀ R hR) := Function.mem_support.mpr hne
  rw [ballCutoff_support x₀ R hR] at hsupp
  have hsmall : dist x x₀ < 3 * R / 4 := by
    simpa only [Metric.mem_ball] using hsupp
  have hlarge : ¬ dist x x₀ < R := by
    simpa only [Metric.mem_ball] using hx
  have hradius : 3 * R / 4 < R := by linarith
  exact hlarge (lt_trans hsmall hradius)

/-- The radius-`2R` and radius-`R` cutoff-square weighted measures are equal. -/
theorem ballCutoff_weightedMeasure_eq_inner (x₀ : Space d) (R : ℝ) (hR : 0 < R) :
    ballCutoffWeightedMeasure x₀ R hR =
      ((volume : Measure (Space d)).restrict (Metric.ball x₀ R)).withDensity
        (fun x => ENNReal.ofReal (ballCutoff x₀ R hR x ^ 2)) := by
  let τ := ballCutoff x₀ R hR
  let w : Space d → ℝ≥0∞ := fun x => ENNReal.ofReal (τ x ^ 2)
  have hzero : ∀ x, x ∉ Metric.ball x₀ R → τ x = 0 :=
    fun x hx => ballCutoff_eq_zero_of_not_mem_ball x₀ R hR hx
  have hindicator : (Metric.ball x₀ (2 * R)).indicator w =
      (Metric.ball x₀ R).indicator w := by
    funext x
    by_cases hx : x ∈ Metric.ball x₀ R
    · have hx2 : x ∈ Metric.ball x₀ (2 * R) :=
        Metric.ball_subset_ball (by linarith [hR]) hx
      simp [hx, hx2]
    · have hw : w x = 0 := by simp [w, hzero x hx]
      by_cases hx2 : x ∈ Metric.ball x₀ (2 * R)
      · simp [hx, hx2, hw]
      · simp [hx, hx2]
  change ((volume : Measure (Space d)).restrict (Metric.ball x₀ (2 * R))).withDensity w = _
  rw [← withDensity_indicator Metric.isOpen_ball.measurableSet w,
    ← withDensity_indicator Metric.isOpen_ball.measurableSet w, hindicator]

/-- The cutoff-square weighted measure is dominated by volume on `B(x₀,R)`. -/
theorem ballCutoff_weightedMeasure_le (x₀ : Space d) (R : ℝ) (hR : 0 < R) :
    ballCutoffWeightedMeasure x₀ R hR ≤
      (volume : Measure (Space d)).restrict (Metric.ball x₀ R) := by
  let τ := ballCutoff x₀ R hR
  let w : Space d → ℝ≥0∞ := fun x => ENNReal.ofReal (τ x ^ 2)
  have hweight : ∀ x, w x ≤ 1 := by
    intro x
    have hτ := ballCutoff_mem_Icc x₀ R hR x
    have hsq : τ x ^ 2 ≤ 1 := by
      calc
        τ x ^ 2 = τ x * τ x := by ring
        _ ≤ τ x * 1 := mul_le_mul_of_nonneg_left hτ.2 hτ.1
        _ = τ x := by ring
        _ ≤ 1 := hτ.2
    calc
      w x = ENNReal.ofReal (τ x ^ 2) := rfl
      _ ≤ ENNReal.ofReal 1 := ENNReal.ofReal_le_ofReal hsq
      _ = 1 := ENNReal.ofReal_one
  change ((volume : Measure (Space d)).restrict (Metric.ball x₀ (2 * R))).withDensity w ≤ _
  calc
    _ = ((volume : Measure (Space d)).restrict (Metric.ball x₀ R)).withDensity w :=
      ballCutoff_weightedMeasure_eq_inner x₀ R hR
    _ ≤ ((volume : Measure (Space d)).restrict (Metric.ball x₀ R)).withDensity
        (fun _ => (1 : ℝ≥0∞)) :=
      withDensity_mono (Filter.Eventually.of_forall hweight)
    _ = (volume : Measure (Space d)).restrict (Metric.ball x₀ R) := withDensity_one

/-- The actual cutoff-weighted measure is finite, by domination by a finite ball measure. -/
theorem ballCutoff_weightedMeasure_finite (x₀ : Space d) (R : ℝ) (hR : 0 < R) :
    IsFiniteMeasure (ballCutoffWeightedMeasure x₀ R hR) := by
  have hball := ball_volume_pos_finite x₀ hR
  have hbase : IsFiniteMeasure
      ((volume : Measure (Space d)).restrict (Metric.ball x₀ R)) :=
    (isFiniteMeasure_restrict).2 hball.2.ne
  let : IsFiniteMeasure ((volume : Measure (Space d)).restrict (Metric.ball x₀ R)) := hbase
  exact isFiniteMeasure_of_le ((volume : Measure (Space d)).restrict (Metric.ball x₀ R))
    (ballCutoff_weightedMeasure_le x₀ R hR)

/-- Restricting the actual weighted measure to the half ball gives ordinary volume there. -/
theorem ballCutoff_weightedCore_restrict_eq (x₀ : Space d) (R : ℝ) (hR : 0 < R) :
    (ballCutoffWeightedMeasure x₀ R hR).restrict (Metric.ball x₀ (R / 2)) =
      (volume : Measure (Space d)).restrict (Metric.ball x₀ (R / 2)) := by
  let τ := ballCutoff x₀ R hR
  let w : Space d → ℝ≥0∞ := fun x => ENNReal.ofReal (τ x ^ 2)
  let core := Metric.ball x₀ (R / 2)
  have hcore : core ⊆ Metric.ball x₀ R :=
    Metric.ball_subset_ball (by linarith [hR])
  have hweight : w =ᵐ[(volume : Measure (Space d)).restrict core] fun _ => (1 : ℝ≥0∞) := by
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
    have hτ : τ x = 1 := ballCutoff_one x₀ R hR (Metric.ball_subset_closedBall hx)
    simp [w, hτ]
  calc
    (ballCutoffWeightedMeasure x₀ R hR).restrict core =
        (((volume : Measure (Space d)).restrict (Metric.ball x₀ R)).withDensity w).restrict
          core := by
          rw [ballCutoff_weightedMeasure_eq_inner x₀ R hR]
    _ = (((volume : Measure (Space d)).restrict (Metric.ball x₀ R)).restrict core).withDensity w :=
      restrict_withDensity Metric.isOpen_ball.measurableSet w
    _ = ((volume : Measure (Space d)).restrict core).withDensity w := by
      rw [Measure.restrict_restrict_of_subset hcore]
    _ = (volume : Measure (Space d)).restrict core := by
      rw [withDensity_congr_ae hweight]
      simpa only [Pi.one_def] using (withDensity_one (μ := (volume : Measure (Space d)).restrict
        core))

/-- Ordinary volume on the core is a submeasure of the cutoff-weighted measure. -/
theorem ballCutoff_weightedCore_le (x₀ : Space d) (R : ℝ) (hR : 0 < R) :
    (volume : Measure (Space d)).restrict (Metric.ball x₀ (R / 2)) ≤
      ballCutoffWeightedMeasure x₀ R hR := by
  rw [← ballCutoff_weightedCore_restrict_eq x₀ R hR]
  exact Measure.restrict_le_self

/-- Positive core mass and the useful lower and upper real-mass bounds. -/
theorem ballCutoff_weightedMeasure_mass_bounds (hd : 0 < d) (x₀ : Space d)
    (R : ℝ) (hR : 0 < R) :
    0 < (volume : Measure (Space d)).real (Metric.ball x₀ (R / 2)) ∧
      (volume : Measure (Space d)).real (Metric.ball x₀ (R / 2)) ≤
        (ballCutoffWeightedMeasure x₀ R hR).real Set.univ ∧
      (ballCutoffWeightedMeasure x₀ R hR).real Set.univ ≤
        (volume : Measure (Space d)).real (Metric.ball x₀ R) := by
  let μ := ballCutoffWeightedMeasure x₀ R hR
  have hμfinite : IsFiniteMeasure μ := ballCutoff_weightedMeasure_finite x₀ R hR
  let : IsFiniteMeasure μ := hμfinite
  have hμtop : μ Set.univ ≠ ∞ := ne_of_lt hμfinite.measure_univ_lt_top
  have hcorepos : 0 < (volume : Measure (Space d)).real (Metric.ball x₀ (R / 2)) := by
    rw [ball_volume_real_eq_radius_pow hd x₀ (div_pos hR (by norm_num : (0 : ℝ) < 2))]
    exact mul_pos (pow_pos (div_pos hR (by norm_num : (0 : ℝ) < 2)) d)
      (unit_ball_volume_real_pos hd)
  have hcorele : (volume : Measure (Space d)).restrict (Metric.ball x₀ (R / 2)) ≤ μ := by
    exact ballCutoff_weightedCore_le x₀ R hR
  have houter := ball_volume_pos_finite x₀ hR
  have houtertop :
      ((volume : Measure (Space d)).restrict (Metric.ball x₀ R)) Set.univ ≠ ∞ := by
    simpa using houter.2.ne
  refine ⟨hcorepos, ?_, ?_⟩
  · calc
      (volume : Measure (Space d)).real (Metric.ball x₀ (R / 2)) =
          ((volume : Measure (Space d)).restrict (Metric.ball x₀ (R / 2))).real Set.univ := by simp
      _ ≤ μ.real Set.univ := by
        rw [Measure.real_def, Measure.real_def]
        exact ENNReal.toReal_mono hμtop (hcorele Set.univ)
  · calc
      μ.real Set.univ = (μ Set.univ).toReal := rfl
      _ ≤ (((volume : Measure (Space d)).restrict (Metric.ball x₀ R)) Set.univ).toReal :=
        ENNReal.toReal_mono houtertop (ballCutoff_weightedMeasure_le x₀ R hR Set.univ)
      _ = (volume : Measure (Space d)).real (Metric.ball x₀ R) := by simp [Measure.real_def]

end MathLeanDirichletHeatKernelBounds.Internal
