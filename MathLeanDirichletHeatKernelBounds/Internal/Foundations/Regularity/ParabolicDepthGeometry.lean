/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Interface.Definitions
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Pair geometry for gluing boundary-depth parabolic estimates. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open Metric Set

/-- Two close points at a given depth scale fit in one interior patch with
a future terminal time that is still strictly negative. -/
theorem exists_parabolic_depth_close_patch
    {d : ℕ} {s τ ρ : ℝ} (hs : 0 < s) (hτ : 0 < τ) (hρ : 0 < ρ) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ ρ / 2 ∧ ∀ R : ℝ, 0 < R →
      ∀ t₁ ∈ Ioo (-1 / 8 : ℝ) 0, ∀ t₂ ∈ Ioo (-1 / 8 : ℝ) 0,
      ∀ x y : Space d, ‖x - y‖ < ε * R → |t₁ - t₂| < (ε * R) ^ (2 * s) →
      ∃ b ∈ Ioo (-1 / 4 : ℝ) 0,
        (t₁, x) ∈ Ioo (b - τ * R ^ (2 * s)) b ×ˢ ball x (ρ * R) ∧
        (t₂, y) ∈ Ioo (b - τ * R ^ (2 * s)) b ×ˢ ball x (ρ * R) := by
  let ε : ℝ := min (ρ / 2) ((τ / 2) ^ (2 * s)⁻¹)
  have he : 0 < ε := lt_min (div_pos hρ (by norm_num))
    (Real.rpow_pos_of_pos (div_pos hτ (by norm_num)) _)
  have heρ : ε ≤ ρ / 2 := min_le_left _ _
  have h2s : 0 < 2 * s := by positivity
  have heτ : ε ^ (2 * s) ≤ τ / 2 := by
    have h := Real.rpow_le_rpow he.le (min_le_right (ρ / 2) ((τ / 2) ^ (2 * s)⁻¹)) h2s.le
    rw [Real.rpow_inv_rpow (by positivity : 0 ≤ τ / 2) h2s.ne'] at h
    exact h
  refine ⟨ε, he, heρ, ?_⟩
  intro R hR t₁ ht₁ t₂ ht₂ x y hXY hT
  have hRT : 0 < R ^ (2 * s) := Real.rpow_pos_of_pos hR _
  let A := τ * R ^ (2 * s)
  have hA : 0 < A := mul_pos hτ hRT
  have hDiff : |t₁ - t₂| < A / 2 := by
    rw [Real.mul_rpow he.le hR.le] at hT
    have h := mul_le_mul_of_nonneg_right heτ hRT.le
    linarith only [hT, h]
  let m := max t₁ t₂
  have hmNeg : m < 0 := max_lt ht₁.2 ht₂.2
  let δ := min ((-m) / 2) (A / 4)
  have hδ : 0 < δ := lt_min (div_pos (neg_pos.mpr hmNeg) (by norm_num))
    (div_pos hA (by norm_num))
  have hδ₁ : δ ≤ (-m) / 2 := min_le_left _ _
  have hδ₂ : δ ≤ A / 4 := min_le_right _ _
  let b := m + δ
  have hbNeg : b < 0 := by dsimp only [b]; linarith only [hδ₁, hmNeg]
  have hb₁ : t₁ < b := (le_max_left _ _).trans_lt (lt_add_of_pos_right _ hδ)
  have hb₂ : t₂ < b := (le_max_right _ _).trans_lt (lt_add_of_pos_right _ hδ)
  have hM₁ : m - t₁ ≤ |t₁ - t₂| := by
    dsimp only [m]
    rcases le_total t₁ t₂ with h | h
    · rw [max_eq_right h]
      simpa only [neg_sub] using neg_le_abs (t₁ - t₂)
    · rw [max_eq_left h, sub_self]
      exact abs_nonneg _
  have hM₂ : m - t₂ ≤ |t₁ - t₂| := by
    dsimp only [m]
    rcases le_total t₁ t₂ with h | h
    · rw [max_eq_right h, sub_self]
      exact abs_nonneg _
    · rw [max_eq_left h]
      exact le_abs_self _
  refine ⟨b, ⟨by linarith only [ht₁.1, hb₁], hbNeg⟩, ?_, ?_⟩
  · exact ⟨⟨by change b - A < t₁; dsimp only [b]; linarith only [hM₁, hDiff, hδ₂, hA], hb₁⟩,
      mem_ball_self (mul_pos hρ hR)⟩
  · refine ⟨⟨by change b - A < t₂; dsimp only [b]; linarith only [hM₂, hDiff, hδ₂, hA], hb₂⟩, ?_⟩
    have hSpace := mul_le_mul_of_nonneg_right heρ hR.le
    rw [mem_ball, dist_eq_norm, norm_sub_rev]
    linarith only [hXY, hSpace, mul_pos hρ hR]

/-- Outside the close-pair regime, the boundary powers of the two points
are controlled by the unnormalized Hölder gaps. -/
theorem parabolic_depth_pair_power_le_of_far
    {s ε δ δ' X T : ℝ} (hs : 0 < s) (hs₁ : s ≤ 1) (hε : 0 < ε)
    (hδ : 0 ≤ δ) (hδ' : 0 ≤ δ') (hX : 0 ≤ X) (hT : 0 ≤ T)
    (hDepth : δ' ≤ δ + X)
    (hFar : ε * δ ≤ X ∨ (ε * δ) ^ (2 * s) ≤ T) :
    δ ^ s + (δ') ^ s ≤ (2 / ε ^ s + 1) * (X ^ s + T ^ (1 / 2 : ℝ)) := by
  have hProd : 0 ≤ ε * δ := mul_nonneg hε.le hδ
  have hPositive : 0 < ε ^ s := Real.rpow_pos_of_pos hε _
  have hXpow : 0 ≤ X ^ s := Real.rpow_nonneg hX _
  have hTpow : 0 ≤ T ^ (1 / 2 : ℝ) := Real.rpow_nonneg hT _
  have hδGap : ε ^ s * δ ^ s ≤ X ^ s + T ^ (1 / 2 : ℝ) := by
    rw [← Real.mul_rpow hε.le hδ]
    rcases hFar with hXfar | hTfar
    · exact (Real.rpow_le_rpow hProd hXfar hs.le).trans (le_add_of_nonneg_right hTpow)
    · have h := Real.rpow_le_rpow (Real.rpow_nonneg hProd _) hTfar
        (by norm_num : (0 : ℝ) ≤ 1 / 2)
      rw [← Real.rpow_mul hProd, show 2 * s * (1 / 2 : ℝ) = s by ring] at h
      exact h.trans (le_add_of_nonneg_left hXpow)
  have hδSmall : δ ^ s ≤ (X ^ s + T ^ (1 / 2 : ℝ)) / ε ^ s :=
    (le_div_iff₀ hPositive).mpr (by rwa [mul_comm])
  have hOther : (δ') ^ s ≤ δ ^ s + X ^ s :=
    (Real.rpow_le_rpow hδ' hDepth hs.le).trans (Real.rpow_add_le_add_rpow hδ hX hs.le hs₁)
  calc
    _ ≤ δ ^ s + (δ ^ s + X ^ s) := add_le_add le_rfl hOther
    _ ≤ (X ^ s + T ^ (1 / 2 : ℝ)) / ε ^ s +
      ((X ^ s + T ^ (1 / 2 : ℝ)) / ε ^ s + (X ^ s + T ^ (1 / 2 : ℝ))) :=
      add_le_add hδSmall (add_le_add hδSmall (le_add_of_nonneg_right hTpow))
    _ = _ := by ring

end MathLeanDirichletHeatKernelBounds.Internal
