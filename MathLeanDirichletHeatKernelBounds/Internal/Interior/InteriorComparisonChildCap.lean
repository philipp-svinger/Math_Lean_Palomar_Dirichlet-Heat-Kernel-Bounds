/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Interior.InteriorFrozenHomogeneousCap

/-! Child cylinders inside the homogeneous comparison's closed-top cap. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open Filter MeasureTheory Metric Set

/-- The time and spatial fractions in the homogeneous cap admit one
structural child ratio. The same ratio bounds both normalized Hölder terms. -/
theorem interior_comparison_child_cap_exists
    {d : ℕ} {s α : ℝ} (hs : 0 < s) (hα : 0 < α) :
    ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 / 128 ∧
      ∀ (t₀ : ℝ) (x₀ : Space d) {R κ : ℝ}, 0 < R → 0 < κ → κ ≤ θ →
        let r := R / 8
        let ρ := κ * R
        let J := backwardInterval s t₀ r
        let I := backwardInterval s t₀ ρ
        let S := Ioc (t₀ - (1 / 2) * (r / 4) ^ (2 * s)) t₀ ×ˢ ball x₀ (r / 8)
        I ⊆ J ∧ ρ ≤ R / 128 ∧ I ×ˢ ball x₀ (R / 128) ⊆ S ∧
        ∀ t ∈ I, (|t - t₀| / r ^ (2 * s)) ^ (α / (2 * s)) ≤ (8 : ℝ) ^ α * κ ^ α := by
  let τ := (1 / 2 : ℝ) ^ (2 * s)⁻¹
  let θ := min (1 / 128 : ℝ) (τ / 32)
  have hτ : 0 < τ := Real.rpow_pos_of_pos (by norm_num) _
  have hθ : 0 < θ := lt_min (by norm_num) (by positivity)
  have hθ₀ : θ ≤ 1 / 128 := min_le_left _ _
  refine ⟨θ, hθ, hθ₀, ?_⟩
  intro t₀ x₀ R κ hR hκ hκθ r ρ J I S
  have hTwoS : 0 < 2 * s := by positivity
  have hr : 0 < r := by dsimp only [r]; positivity
  have hρ : 0 < ρ := by dsimp only [ρ]; positivity
  have hκ₀ : κ ≤ 1 / 128 := hκθ.trans hθ₀
  have hρL : ρ ≤ R / 128 := by
    change κ * R ≤ R / 128
    calc
      _ ≤ (1 / 128 : ℝ) * R := mul_le_mul_of_nonneg_right hκ₀ hR.le
      _ = _ := by ring
  have hρr : ρ ≤ r := hρL.trans (by dsimp only [r]; linarith)
  have hIJ : I ⊆ J := backwardInterval_subset
    (sub_le_sub_left (Real.rpow_le_rpow hρ.le hρr hTwoS.le) _) le_rfl
  have hTemp : ρ ^ (2 * s) ≤ (1 / 2) * (r / 4) ^ (2 * s) := by
    have hκτ : κ ≤ τ / 32 := hκθ.trans (min_le_right _ _)
    have hρτ : ρ ≤ τ * (r / 4) := by
      change κ * R ≤ _
      calc
        _ ≤ (τ / 32) * R := mul_le_mul_of_nonneg_right hκτ hR.le
        _ = _ := by dsimp only [r]; ring
    calc
      _ ≤ (τ * (r / 4)) ^ (2 * s) := Real.rpow_le_rpow hρ.le hρτ hTwoS.le
      _ = _ := by
        rw [Real.mul_rpow hτ.le (by positivity : 0 ≤ r / 4)]
        dsimp only [τ]
        rw [Real.rpow_inv_rpow (by norm_num) hTwoS.ne']
  refine ⟨hIJ, hρL, prod_mono ?_ (ball_subset_ball (by dsimp only [r]; linarith)), ?_⟩
  · intro t ht
    exact ⟨lt_of_le_of_lt (sub_le_sub_left hTemp t₀) ht.1, ht.2.le⟩
  · intro t ht
    have ht₀ : |t - t₀| ≤ ρ ^ (2 * s) := by
      rw [abs_of_neg (sub_neg.mpr ht.2)]
      linarith only [ht.1]
    have hdivide : ρ / r = 8 * κ := by
      dsimp only [ρ, r]
      field_simp [hR.ne']
    calc
      _ ≤ (ρ ^ (2 * s) / r ^ (2 * s)) ^ (α / (2 * s)) :=
        Real.rpow_le_rpow (by positivity)
          (div_le_div_of_nonneg_right ht₀ (by positivity)) (by positivity)
      _ = (ρ / r) ^ α := by
        rw [← Real.div_rpow hρ.le hr.le, ← Real.rpow_mul (by positivity : 0 ≤ ρ / r),
          show 2 * s * (α / (2 * s)) = α by field_simp [hTwoS.ne']]
      _ = _ := by rw [hdivide, Real.mul_rpow (by norm_num) hκ.le]

end MathLeanDirichletHeatKernelBounds.Internal.Interior
