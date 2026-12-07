/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.ShortJumpDaviesWeight
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! The scalar and Hilbert-space estimates used in the short-jump midpoint argument. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

open MeasureTheory Metric Set
open scoped ENNReal InnerProductSpace

private theorem setIntegral_real_mul_le_l2 {d : ℕ} (E : Set (Space d))
    (f g : Lp ℝ 2 (volume : Measure (Space d))) :
    (∫ x in E, f x * g x) ≤
      Real.sqrt (∫ x in E, f x ^ 2) * Real.sqrt (∫ x in E, g x ^ 2) := by
  let μ : Measure (Space d) := volume.restrict E
  have hf : MemLp f 2 μ := (Lp.memLp f).mono_measure Measure.restrict_le_self
  have hg : MemLp g 2 μ := (Lp.memLp g).mono_measure Measure.restrict_le_self
  have hfg : Integrable (fun x => ‖f x‖ * ‖g x‖) μ := hf.norm.integrable_mul hg.norm
  have habs : ∀ x, f x * g x ≤ ‖f x‖ * ‖g x‖ := fun x => by
    rw [Real.norm_eq_abs, Real.norm_eq_abs, ← abs_mul]
    exact le_abs_self _
  calc
    (∫ x, f x * g x ∂μ) ≤ ∫ x, ‖f x‖ * ‖g x‖ ∂μ :=
      integral_mono (hf.integrable_mul hg) hfg habs
    _ ≤ _ := by
      have hf' : MemLp f (ENNReal.ofReal (2 : ℝ)) μ := by
        simpa only [ENNReal.ofReal_ofNat] using hf
      have hg' : MemLp g (ENNReal.ofReal (2 : ℝ)) μ := by
        simpa only [ENNReal.ofReal_ofNat] using hg
      have h := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two hf' hg'
      simpa only [Real.norm_eq_abs, Real.rpow_two, sq_abs, one_div,
        Real.sqrt_eq_rpow] using h

/-- A partition into two regions allows one local L² improvement on each
side of the midpoint pairing. The factors may differ. -/
theorem real_L2_inner_le_of_two_local_bounds {d : ℕ} (E : Set (Space d))
    (hE : MeasurableSet E) (f g : Lp ℝ 2 (volume : Measure (Space d)))
    {A B M N : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hM : 0 ≤ M) (_hN : 0 ≤ N)
    (hfE : Real.sqrt (∫ x in E, f x ^ 2) ≤ A * M)
    (hgE : Real.sqrt (∫ x in E, g x ^ 2) ≤ B * N)
    (hfF : Real.sqrt (∫ x in Eᶜ, f x ^ 2) ≤ B * M)
    (hgF : Real.sqrt (∫ x in Eᶜ, g x ^ 2) ≤ A * N) :
    ⟪f, g⟫_ℝ ≤ 2 * (A * B) * (M * N) := by
  have hfg : Integrable (fun x => f x * g x) (volume : Measure (Space d)) :=
    (Lp.memLp f).integrable_mul (Lp.memLp g)
  have hp : ⟪f, g⟫_ℝ = ∫ x, f x * g x := by
    rw [L2.inner_def]
    apply integral_congr_ae
    exact ae_of_all _ fun x => by
      change ⟪f x, g x⟫_ℝ = f x * g x
      rw [Real.inner_apply, mul_comm]
  rw [hp, ← integral_add_compl hE hfg]
  calc
    _ ≤ (A * M) * (B * N) + (B * M) * (A * N) :=
      add_le_add
        ((setIntegral_real_mul_le_l2 E f g).trans
          (mul_le_mul hfE hgE (Real.sqrt_nonneg _) (mul_nonneg hA hM)))
        ((setIntegral_real_mul_le_l2 Eᶜ f g).trans
          (mul_le_mul hfF hgF (Real.sqrt_nonneg _) (mul_nonneg hB hM)))
    _ = _ := by ring

/-- The two parts of the midpoint partition are separated from opposite
endpoint centers by a fixed fraction of their distance. -/
theorem shortJump_midpoint_partition {d : ℕ} (x y : Space d) {D : ℝ}
    (hD : D = dist x y) (hD0 : 0 < D) :
    ball y (D / 8) ⊆ (ball x (D / 2))ᶜ ∧
    ball x (D / 8) ⊆ ball x (D / 2) := by
  refine ⟨?_, ball_subset_ball (by linarith only [hD0])⟩
  intro z hz hzx
  have hy := mem_ball.mp hz
  have hx := mem_ball.mp hzx
  have h := dist_triangle x z y
  rw [← hD, dist_comm x z] at h
  linarith only [h, hx, hy, hD0]

/-- The product of the two local smoothing scales in the midpoint argument. -/
theorem shortJump_terminal_scale_sq {d : ℕ} {s δ ρ : ℝ}
    (hs : 0 < s) (hδ : 0 < δ) (hρ : 0 < ρ) :
    let L := δ ^ (1 / (2 * s))
    (ρ ^ ((d : ℝ) / 2) * L ^ (-(d : ℝ))) ^ (2 : ℕ) =
      δ ^ (-((d : ℝ) / (2 * s))) *
        shortJumpDaviesRatio ρ s δ ^ ((d : ℝ) / (2 * s)) := by
  intro L
  let p := (d : ℝ) / (2 * s)
  have hp : (2 * s) * p = (d : ℝ) := by
    dsimp only [p]
    field_simp [(mul_pos zero_lt_two hs).ne']
  have hR : (ρ ^ ((d : ℝ) / 2)) ^ (2 : ℕ) = ρ ^ (d : ℝ) := by
    rw [← Real.rpow_mul_natCast hρ.le]
    congr 1
    norm_num
  have hL : L ^ (-(d : ℝ)) = δ ^ (-p) := by
    dsimp only [L]
    rw [← Real.rpow_mul hδ.le]
    congr 1
    dsimp only [p]
    ring
  have hRatio : shortJumpDaviesRatio ρ s δ ^ p = ρ ^ (d : ℝ) / δ ^ p := by
    unfold shortJumpDaviesRatio
    rw [Real.div_rpow (Real.rpow_nonneg hρ.le _) hδ.le, ← Real.rpow_mul hρ.le, hp]
  change (ρ ^ ((d : ℝ) / 2) * L ^ (-(d : ℝ))) ^ (2 : ℕ) =
    δ ^ (-p) * shortJumpDaviesRatio ρ s δ ^ p
  rw [mul_pow, hR, hL, hRatio, Real.rpow_neg hδ.le]
  ring

end MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

end
