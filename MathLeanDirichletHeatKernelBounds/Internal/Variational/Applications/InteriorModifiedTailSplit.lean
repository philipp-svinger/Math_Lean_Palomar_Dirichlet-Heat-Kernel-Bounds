/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.Tails
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.RadialIntegrals

/-! Split the modified tail into a small perturbation and bounded exterior data. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications

open Filter MeasureTheory Metric Set
open scoped ENNReal

/-- On the near region the coefficient difference costs a factor `δ^σ`.
The outer part of the cutoff ball uses only its local essential height. -/
theorem modifiedTail_le_ordinary_tail_add_far_height
    {d : ℕ} {s σ b δ H : ℝ}
    (hσ : 0 ≤ σ) (hσs : σ < 2 * s)
    (hb : 0 < b) (hδ : 0 < δ) (hH : 0 ≤ H)
    (x₀ : Space d) (u : SpaceTime d → ℝ) (t : ℝ)
    (hHeight : ∀ᵐ x ∂(volume : Measure (Space d)).restrict (ball 0 1), |u (t, x)| ≤ H) :
    let V := (volume : Measure (Space d)).real (ball 0 1)
    modifiedTail s σ (ball 0 1) b x₀ u t ≤
      ENNReal.ofReal ((δ / b) ^ σ) * tail s b x₀ u t +
        ENNReal.ofReal (b ^ (2 * s - σ) * (δ ^ (-(d : ℝ) - 2 * s + σ) * V * H)) := by
  intro V
  let B : Set (Space d) := ball 0 1
  let S := B \ ball x₀ b
  let A := S ∩ ball x₀ δ
  let U := S \ ball x₀ δ
  let p : ℝ := (d : ℝ) + 2 * s
  let e : ℝ := -(d : ℝ) - 2 * s + σ
  let f (x : Space d) := ENNReal.ofReal (|u (t, x)| * ‖x - x₀‖ ^ e)
  let g (x : Space d) := ENNReal.ofReal (|u (t, x)| / ‖x - x₀‖ ^ p)
  have hB : MeasurableSet B := measurableSet_ball
  have hS : MeasurableSet S := hB.diff measurableSet_ball
  have hA : MeasurableSet A := hS.inter measurableSet_ball
  have hU : MeasurableSet U := hS.diff measurableSet_ball
  have he : e ≤ 0 := by dsimp only [e]; linarith only [hσs, (Nat.cast_nonneg d : 0 ≤ (d : ℝ))]
  have hσδ : 0 ≤ δ ^ σ := by positivity
  have hNear : (∫⁻ y in A, f y) ≤ ENNReal.ofReal (δ ^ σ) *
      (∫⁻ y in (ball x₀ b)ᶜ, g y) := by
    calc
      _ ≤ ∫⁻ y in A, ENNReal.ofReal (δ ^ σ) * g y := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem hA] with y hy
        have hy' : (y ∈ B ∧ y ∉ ball x₀ b) ∧ y ∈ ball x₀ δ := hy
        have hby : b ≤ ‖y - x₀‖ := by
          simpa only [mem_ball, dist_eq_norm, not_lt] using hy'.1.2
        have hyδ : ‖y - x₀‖ < δ := by simpa only [mem_ball, dist_eq_norm] using hy'.2
        have hypos := hb.trans_le hby
        rw [← ENNReal.ofReal_mul hσδ]
        apply ENNReal.ofReal_le_ofReal
        have hPower : ‖y - x₀‖ ^ e = ‖y - x₀‖ ^ σ / ‖y - x₀‖ ^ p := by
          rw [← Real.rpow_sub hypos, show e = σ - p by dsimp only [e, p]; ring]
        rw [hPower, ← mul_div_assoc, ← mul_div_assoc, mul_comm (δ ^ σ)]
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hypos.le hyδ.le hσ) (abs_nonneg _))
          (Real.rpow_nonneg hypos.le _)
      _ = ENNReal.ofReal (δ ^ σ) * (∫⁻ y in A, g y) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ _ := mul_le_mul_of_nonneg_left (lintegral_mono_set (fun _ hy => hy.1.2)) bot_le
  have hFar : (∫⁻ y in U, f y) ≤ ENNReal.ofReal (δ ^ e * V * H) := by
    have hSize : 0 ≤ δ ^ e * H := by positivity
    calc
      _ ≤ ∫⁻ _y in U, ENNReal.ofReal (δ ^ e * H) := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem hU,
          ae_restrict_of_ae_restrict_of_subset (show U ⊆ B from fun _ hy => hy.1.1) hHeight]
          with y hy hHeight'
        have hy' : y ∉ ball x₀ δ := hy.2
        have hDist : δ ≤ ‖y - x₀‖ := by
          simpa only [mem_ball, dist_eq_norm, not_lt] using hy'
        apply ENNReal.ofReal_le_ofReal
        rw [mul_comm (δ ^ e)]
        exact mul_le_mul hHeight' (Real.rpow_le_rpow_of_nonpos hδ hDist he)
          (Real.rpow_nonneg (norm_nonneg _) _) hH
      _ = ENNReal.ofReal (δ ^ e * H) * volume U := by
        rw [lintegral_const, Measure.restrict_apply_univ]
      _ ≤ ENNReal.ofReal (δ ^ e * H) * volume B :=
        mul_le_mul_of_nonneg_left (measure_mono (fun _ hy => hy.1.1)) bot_le
      _ = _ := by
        rw [← ENNReal.ofReal_toReal (measure_ball_lt_top
          (μ := (volume : Measure (Space d))) (x := 0) (r := 1)).ne,
          ← ENNReal.ofReal_mul hSize]
        congr 1
        change δ ^ e * H * V = δ ^ e * V * H
        ring
  have hSplit := lintegral_inter_add_sdiff (μ := (volume : Measure (Space d)))
    (B := ball x₀ δ) f S measurableSet_ball
  have hFactor :
      ENNReal.ofReal (b ^ (2 * s - σ)) * ENNReal.ofReal (δ ^ σ) =
        ENNReal.ofReal ((δ / b) ^ σ) * ENNReal.ofReal (b ^ (2 * s)) := by
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [Real.rpow_sub hb, Real.div_rpow hδ.le hb.le]
    ring
  change ENNReal.ofReal (b ^ (2 * s - σ)) * (∫⁻ y in S, f y) ≤ _
  rw [← hSplit]
  change ENNReal.ofReal (b ^ (2 * s - σ)) *
      ((∫⁻ y in A, f y) + (∫⁻ y in U, f y)) ≤ _
  rw [mul_add]
  apply add_le_add
  · refine (mul_le_mul_of_nonneg_left hNear bot_le).trans_eq ?_
    rw [← mul_assoc, hFactor, mul_assoc]
    rfl
  · refine (mul_le_mul_of_nonneg_left hFar bot_le).trans_eq ?_
    rw [← ENNReal.ofReal_mul (by positivity)]

end MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications
