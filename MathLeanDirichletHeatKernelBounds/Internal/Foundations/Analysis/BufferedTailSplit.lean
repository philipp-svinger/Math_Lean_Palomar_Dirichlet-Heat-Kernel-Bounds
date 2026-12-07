/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.TailTimeL1Split
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Tail estimates obtained by splitting off a spatial buffer. -/

@[expose] public section
noncomputable section
namespace MathLeanDirichletHeatKernelBounds.Internal
open MeasureTheory Metric Set
open scoped ENNReal
variable {d : ℕ}

/-- The buffer between two concentric balls controls distances from every
center in the inner ball to the exterior of the outer ball. -/
theorem norm_sub_ge_buffer_mul_norm
    {a R : ℝ} (ha : 0 ≤ a) (hR : 0 < R) (_haR : a < R)
    {x₀ x y : Space d} (hx : ‖x - x₀‖ ≤ a) (hy : R ≤ ‖y - x₀‖) :
    ((R - a) / R) * ‖y - x₀‖ ≤ ‖y - x‖ := by
  have htriangle : ‖y - x₀‖ ≤ ‖y - x‖ + ‖x - x₀‖ := by
    simpa only [dist_eq_norm] using dist_triangle y x x₀
  have hmul := mul_le_mul_of_nonneg_left hy (div_nonneg ha hR.le)
  have hid : (a / R) * R = a := div_mul_cancel₀ a hR.ne'
  rw [hid] at hmul
  have hcoef : (R - a) / R = 1 - a / R := by field_simp
  rw [hcoef, sub_mul, one_mul]
  linarith only [htriangle, hx, hmul]

/-- Split a tail with a displaced center at a fixed parent ball. The local
term is the true mass inside that parent; the exterior term uses its center.
All quantities remain extended-valued, including infinite mass or tails. -/
theorem tail_le_buffered_center_split_add_ball_mass
    (s r rho a R : ℝ) (hs : 0 < s) (hr : 0 < r) (hrho : 0 < rho)
    (ha : 0 ≤ a) (hR : 0 < R) (haR : a < R) (hrhoR : rho ≤ R)
    (x₀ x : Space d) (hx : ‖x - x₀‖ ≤ a)
    (u : SpaceTime d → ℝ) (t : ℝ) :
    tail s r x u t ≤
      ENNReal.ofReal (r ^ (-(d : ℝ))) *
        (∫⁻ y in ball x₀ R, ENNReal.ofReal |u (t, y)|) +
      ENNReal.ofReal (r ^ (2 * s) * (((R - a) / R) ^ (-((d : ℝ) + 2 * s))) *
        rho ^ (-2 * s)) * tail s rho x₀ u t := by
  let q : ℝ := (d : ℝ) + 2 * s
  let delta : ℝ := (R - a) / R
  let S : Set (Space d) := (ball x r)ᶜ ∩ ball x₀ R
  let F : Space d → ℝ≥0∞ := fun y =>
    ENNReal.ofReal (|u (t, y)| / ‖y - x‖ ^ q)
  let G : Space d → ℝ≥0∞ := fun y =>
    ENNReal.ofReal (|u (t, y)| / ‖y - x₀‖ ^ q)
  have hq : 0 ≤ q := by dsimp only [q]; positivity
  have hdelta : 0 < delta := div_pos (sub_pos.mpr haR) hR
  have hS : MeasurableSet S := measurableSet_ball.compl.inter measurableSet_ball
  have hsplit := lintegral_inter_add_sdiff
    (μ := (volume : Measure (Space d))) (B := ball x₀ R) F
    (ball x r)ᶜ measurableSet_ball
  have hnear : (∫⁻ y in S, F y) ≤ ENNReal.ofReal (r ^ (-q)) *
      (∫⁻ y in ball x₀ R, ENNReal.ofReal |u (t, y)|) := by
    calc
      _ ≤ ENNReal.ofReal (r ^ (-q)) *
          (∫⁻ y in S, ENNReal.ofReal |u (t, y)|) := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem hS] with y hy
        have hdist : r ≤ ‖y - x‖ := by
          exact le_of_not_gt (by simpa only [Set.mem_compl_iff, mem_ball, dist_eq_norm] using hy.1)
        have hdist0 : 0 < ‖y - x‖ := hr.trans_le hdist
        have hpow : ‖y - x‖ ^ (-q) ≤ r ^ (-q) :=
          Real.rpow_le_rpow_of_nonpos hr hdist (neg_nonpos.mpr hq)
        have heq : F y = ENNReal.ofReal (|u (t, y)| * ‖y - x‖ ^ (-q)) := by
          dsimp only [F]
          congr 1
          rw [Real.rpow_neg hdist0.le]
          ring
        rw [heq, mul_comm (ENNReal.ofReal _),
          ← ENNReal.ofReal_mul (abs_nonneg (u (t, y)))]
        exact ENNReal.ofReal_le_ofReal
          (by simpa only [mul_comm] using mul_le_mul_of_nonneg_left hpow (abs_nonneg (u (t, y))))
      _ ≤ _ := mul_le_mul_of_nonneg_left (lintegral_mono_set Set.inter_subset_right) (by simp)
  have hfar : (∫⁻ y in (ball x r)ᶜ \ ball x₀ R, F y) ≤
      ENNReal.ofReal (delta ^ (-q)) * (∫⁻ y in (ball x₀ rho)ᶜ, G y) := by
    have hparent : (ball x r)ᶜ \ ball x₀ R ⊆ (ball x₀ R)ᶜ := fun y hy => hy.2
    calc
      _ ≤ ∫⁻ y in (ball x₀ R)ᶜ, F y := lintegral_mono_set hparent
      _ ≤ ENNReal.ofReal (delta ^ (-q)) * (∫⁻ y in (ball x₀ R)ᶜ, G y) := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem measurableSet_ball.compl] with y hy
        have hyR : R ≤ ‖y - x₀‖ := le_of_not_gt
          (by simpa only [Set.mem_compl_iff, mem_ball, dist_eq_norm] using hy)
        have hy0 : 0 < ‖y - x₀‖ := hR.trans_le hyR
        have hsep : delta * ‖y - x₀‖ ≤ ‖y - x‖ :=
          norm_sub_ge_buffer_mul_norm ha hR haR hx hyR
        have hsep0 : 0 < delta * ‖y - x₀‖ := mul_pos hdelta hy0
        have hyx0 : 0 < ‖y - x‖ := hsep0.trans_le hsep
        have hpow : ‖y - x‖ ^ (-q) ≤ delta ^ (-q) * ‖y - x₀‖ ^ (-q) := by
          calc
            _ ≤ (delta * ‖y - x₀‖) ^ (-q) :=
              Real.rpow_le_rpow_of_nonpos hsep0 hsep (neg_nonpos.mpr hq)
            _ = _ := Real.mul_rpow hdelta.le (norm_nonneg _)
        have hreal : |u (t, y)| / ‖y - x‖ ^ q ≤
            delta ^ (-q) * (|u (t, y)| / ‖y - x₀‖ ^ q) := by
          have hm := mul_le_mul_of_nonneg_left hpow (abs_nonneg (u (t, y)))
          rw [Real.rpow_neg hyx0.le, Real.rpow_neg hy0.le] at hm
          simpa only [div_eq_mul_inv, mul_assoc, mul_left_comm] using hm
        dsimp only [F, G]
        rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hdelta.le _)]
        exact ENNReal.ofReal_le_ofReal hreal
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (lintegral_mono_set (by
          intro y hy hyr
          exact hy (Metric.ball_subset_ball hrhoR hyr))) (by simp)
  have hnearCoeff : r ^ (2 * s) * r ^ (-q) = r ^ (-(d : ℝ)) := by
    rw [← Real.rpow_add hr]
    dsimp only [q]
    congr 1; ring
  have hfarCoeff : r ^ (2 * s) * delta ^ (-q) =
      (r ^ (2 * s) * delta ^ (-q) * rho ^ (-2 * s)) * rho ^ (2 * s) := by
    rw [show -2 * s = -(2 * s) by ring, Real.rpow_neg hrho.le]
    have hn : rho ^ (2 * s) ≠ 0 := (Real.rpow_pos_of_pos hrho _).ne'
    field_simp
  change ENNReal.ofReal (r ^ (2 * s)) * (∫⁻ y in (ball x r)ᶜ, F y) ≤ _
  rw [← hsplit, mul_add]
  calc
    _ ≤ ENNReal.ofReal (r ^ (2 * s)) * (ENNReal.ofReal (r ^ (-q)) *
          (∫⁻ y in ball x₀ R, ENNReal.ofReal |u (t, y)|)) +
        ENNReal.ofReal (r ^ (2 * s)) * (ENNReal.ofReal (delta ^ (-q)) *
          (∫⁻ y in (ball x₀ rho)ᶜ, G y)) := by
      exact add_le_add (mul_le_mul_of_nonneg_left hnear (by simp))
        (mul_le_mul_of_nonneg_left hfar (by simp))
    _ = _ := by
      have hn : ENNReal.ofReal (r ^ (2 * s)) * ENNReal.ofReal (r ^ (-q)) =
          ENNReal.ofReal (r ^ (-(d : ℝ))) := by
        rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _), hnearCoeff]
      have hf : ENNReal.ofReal (r ^ (2 * s)) * ENNReal.ofReal (delta ^ (-q)) =
          ENNReal.ofReal (r ^ (2 * s) * delta ^ (-q) * rho ^ (-2 * s)) *
            ENNReal.ofReal (rho ^ (2 * s)) := by
        rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _),
          ← ENNReal.ofReal_mul (mul_nonneg
            (mul_nonneg (Real.rpow_nonneg hr.le _) (Real.rpow_nonneg hdelta.le _))
            (Real.rpow_nonneg hrho.le _))]
        exact congrArg ENNReal.ofReal hfarCoeff
      rw [← mul_assoc, hn, ← mul_assoc, hf, mul_assoc]
      rfl
end MathLeanDirichletHeatKernelBounds.Internal
