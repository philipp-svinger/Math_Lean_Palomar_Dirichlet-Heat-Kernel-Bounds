/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Interface.Definitions
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith

/-! A structural enlargement for all backward increments of magnitude less
than one on an ancient cylinder. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open Metric Set

/-- A uniform enlargement puts the original backward cylinder and its
unit-size backward time shifts inside the region controlled by the
scaled flat boundary estimate. -/
theorem exists_ancient_enlarged_cylinder_for_backward_shifts
    {d : ℕ} {s : ℝ} (hs : 0 < s) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ R : ℝ, 1 ≤ R →
      let Q := Ioo (-((L * R) ^ (2 * s) / 8)) 0 ×ˢ ball (0 : Space d) (L * R / 32)
      ∀ z ∈ cylinder s (univ : Set (Space d)) R,
        z ∈ Q ∧ ∀ τ ∈ Ioo (-1 : ℝ) 0, (z.1 + τ, z.2) ∈ Q := by
  let L : ℝ := max 32 ((16 : ℝ) ^ (2 * s)⁻¹)
  have hL₃₂ : 32 ≤ L := le_max_left _ _
  have hL : 1 ≤ L := (by norm_num : (1 : ℝ) ≤ 32).trans hL₃₂
  have hLpos : 0 < L := zero_lt_one.trans_le hL
  have hs₂ : 0 < 2 * s := mul_pos (by norm_num) hs
  have hLT : 16 ≤ L ^ (2 * s) := by
    have h := Real.rpow_le_rpow (by positivity : 0 ≤ (16 : ℝ) ^ (2 * s)⁻¹)
      (le_max_right (32 : ℝ) ((16 : ℝ) ^ (2 * s)⁻¹)) hs₂.le
    rwa [Real.rpow_inv_rpow (by norm_num) hs₂.ne'] at h
  refine ⟨L, hL, ?_⟩
  intro R hR Q z hz
  have hR₀ : 0 < R := zero_lt_one.trans_le hR
  have hRT : 1 ≤ R ^ (2 * s) := Real.one_le_rpow hR hs₂.le
  have hTime : R ^ (2 * s) + 1 ≤ (L * R) ^ (2 * s) / 8 := by
    rw [Real.mul_rpow hLpos.le hR₀.le]
    have h := mul_le_mul_of_nonneg_right hLT (zero_le_one.trans hRT)
    linarith only [h, hRT]
  have hSpace : R ≤ L * R / 32 := by
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 32)).mpr
    have h := mul_le_mul_of_nonneg_right hL₃₂ hR₀.le
    linarith only [h]
  refine ⟨⟨⟨by linarith only [hTime, hz.1.1], hz.1.2⟩,
    ball_subset_ball hSpace hz.2.2⟩, ?_⟩
  intro τ hτ
  exact ⟨⟨by linarith only [hTime, hz.1.1, hτ.1], add_neg hz.1.2 hτ.2⟩,
    ball_subset_ball hSpace hz.2.2⟩

end MathLeanDirichletHeatKernelBounds.Internal
