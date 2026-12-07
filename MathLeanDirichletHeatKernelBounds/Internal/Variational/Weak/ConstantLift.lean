/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.Exterior
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.RadialIntegrals

/-! The spatial constant one is an admissible interaction lift on every bounded
measurable domain, without global `L²` or `Hs` membership. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ENNReal

variable {d : ℕ}

/-- The weighted tail of the constant one is finite for positive dimension and
positive fractional order. Its far part is controlled by the radial power tail. -/
theorem weightedTailNorm_one_lt_top (hd : 0 < d) {s : ℝ} (hs : 0 < s) :
    weightedTailNorm s (fun _ : Space d => (1 : ℝ)) < ∞ := by
  let p : ℝ := (d : ℝ) + 2 * s
  let B : Set (Space d) := Metric.ball 0 1
  let f : Space d → ℝ≥0∞ := fun x => ENNReal.ofReal (1 / (1 + ‖x‖) ^ p)
  have hp : 0 < p := by
    dsimp [p]
    exact add_pos (Nat.cast_pos.mpr hd) (mul_pos (by norm_num) hs)
  have hfar_exp : -p < -(d : ℝ) := by
    dsimp [p]
    linarith
  have hsplit : (∫⁻ x : Space d, f x) =
      (∫⁻ x in B, f x) + (∫⁻ x in Bᶜ, f x) := by
    rw [← lintegral_union (μ := (volume : Measure (Space d)))
      (f := f) (by simpa only [B] using measurableSet_ball.compl)
      (Set.disjoint_left.mpr (by
        intro x hx hxB
        exact hxB hx))]
    simp [B]
  have hnear : (∫⁻ x in B, f x) ≤ (volume : Measure (Space d)) B := by
    calc
      (∫⁻ x in B, f x) ≤ ∫⁻ x in B, (1 : ℝ≥0∞) := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem (by simpa only [B] using measurableSet_ball)] with x hx
        have hden : 1 ≤ (1 + ‖x‖) ^ p :=
          Real.one_le_rpow (le_add_of_nonneg_right (norm_nonneg x)) hp.le
        have hdenpos : 0 < (1 + ‖x‖) ^ p :=
          Real.rpow_pos_of_pos (by positivity) p
        have hquot : 1 / (1 + ‖x‖) ^ p ≤ 1 := (div_le_one hdenpos).2 hden
        simpa only [f, ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hquot
      _ = (volume : Measure (Space d)) B := by
        simp [B]
  have hradEq : (∫⁻ x in Bᶜ,
      ENNReal.ofReal (‖x‖ ^ (-p))) =
        ENNReal.ofReal ((d : ℝ) *
          (volume : Measure (Space d)).real (Metric.ball 0 1) *
            (1 ^ ((d : ℝ) + (-p)) / (-(d : ℝ) - (-p)))) := by
    simpa only [B, sub_zero] using
      (lintegral_norm_rpow_compl_ball hd hfar_exp (0 : Space d)
        (by norm_num : (0 : ℝ) < 1))
  have hrad : (∫⁻ x in Bᶜ,
      ENNReal.ofReal (‖x‖ ^ (-p))) < ∞ := by
    rw [hradEq]
    exact ENNReal.ofReal_lt_top
  have hfar : (∫⁻ x in Bᶜ, f x) ≤
      ∫⁻ x in Bᶜ, ENNReal.ofReal (‖x‖ ^ (-p)) := by
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (by simpa only [B] using measurableSet_ball.compl)] with x hx
    have hxnorm : 1 ≤ ‖x‖ := by
      have hnot : ¬ ‖x‖ < 1 := by
        simpa only [B, Set.mem_compl_iff, Metric.mem_ball, dist_zero_right] using hx
      exact le_of_not_gt hnot
    have hpow : ‖x‖ ^ p ≤ (1 + ‖x‖) ^ p :=
      Real.rpow_le_rpow (norm_nonneg _) (by linarith) hp.le
    have hdenpos : 0 < (1 + ‖x‖) ^ p :=
      Real.rpow_pos_of_pos (by positivity) p
    have hnormpos : 0 < ‖x‖ ^ p :=
      Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one hxnorm) p
    have hquot : 1 / (1 + ‖x‖) ^ p ≤ 1 / ‖x‖ ^ p :=
      (one_div_le_one_div hdenpos hnormpos).2 hpow
    have hreal : 1 / (1 + ‖x‖) ^ p ≤ ‖x‖ ^ (-p) := by
      calc
        _ ≤ 1 / ‖x‖ ^ p := hquot
        _ = ‖x‖ ^ (-p) := by rw [Real.rpow_neg (norm_nonneg x) p, one_div]
    exact ENNReal.ofReal_le_ofReal hreal
  have htail_eq : weightedTailNorm s (fun _ : Space d => (1 : ℝ)) =
      ∫⁻ x : Space d, f x := by
    simp [weightedTailNorm, f, p]
  rw [htail_eq]
  calc
    (∫⁻ x : Space d, f x) =
        (∫⁻ x in B, f x) + (∫⁻ x in Bᶜ, f x) := hsplit
    _ ≤ (volume : Measure (Space d)) B +
        ∫⁻ x in Bᶜ, ENNReal.ofReal (‖x‖ ^ (-p)) := add_le_add hnear hfar
    _ < ∞ := ENNReal.add_lt_top.mpr ⟨measure_ball_lt_top, hrad⟩

/-- The literal constant function one, made an interaction lift on bounded
measurable `D`. Its full interaction energy is zero, though it need not belong
to global `L²` or `Hs`. -/
def constantInteractionLift (hd : 0 < d) {s : ℝ} (hs : 0 < s)
    (D : Set (Space d)) (_hD : MeasurableSet D)
    (hDbounded : Bornology.IsBounded D) : InteractionLift d s D := by
  classical
  have hDfinite : (volume : Measure (Space d)) D < ∞ := hDbounded.measure_lt_top
  letI : IsFiniteMeasure (volume.restrict D) :=
    isFiniteMeasure_restrict.mpr hDfinite.ne
  refine ⟨fun _ => 1, ?_, weightedTailNorm_one_lt_top hd hs⟩
  refine ⟨?_, ?_, ?_⟩
  · exact aemeasurable_const
  · exact MemLp.of_bound (by fun_prop) 1 (by
      filter_upwards [] with x
      norm_num)
  · simp [fractionalEnergy]

/-- The constant lift has zero interaction energy on `D × univ`. -/
theorem constantInteractionLift_fractionalEnergy_eq_zero (hd : 0 < d)
    {s : ℝ} (hs : 0 < s) (D : Set (Space d)) (hD : MeasurableSet D)
    (hDbounded : Bornology.IsBounded D) :
    fractionalEnergy s D univ
      (constantInteractionLift hd hs D hD hDbounded : Space d → ℝ) = 0 := by
  simp [fractionalEnergy, constantInteractionLift]

/-- Pairing the constant lift against any function gives zero under the actual
half-normalized energy form. -/
theorem constantInteractionLift_energyForm_eq_zero (hd : 0 < d)
    {s : ℝ} (hs : 0 < s) (D : Set (Space d)) (hD : MeasurableSet D)
    (hDbounded : Bornology.IsBounded D) (K : Kernel d) (t : ℝ)
    (w : Space d → ℝ) :
    energyForm K t (constantInteractionLift hd hs D hD hDbounded : Space d → ℝ) w = 0 := by
  change energyForm K t (fun _ : Space d => (1 : ℝ)) w = 0
  simp [energyForm]

end MathLeanDirichletHeatKernelBounds.Internal.Variational
