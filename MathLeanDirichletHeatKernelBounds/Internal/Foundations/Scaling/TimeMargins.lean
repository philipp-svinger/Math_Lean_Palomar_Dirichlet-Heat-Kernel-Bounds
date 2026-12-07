/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.Cylinders

/-! Positive-power radius choices for enlarged backward cylinders. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open Set Metric

/-- A radius can meet an arbitrary positive past-time and spatial margin. -/
theorem admissibleRadius_exists (e κ δt δx : ℝ)
    (he : 0 < e) (hκ : 0 < κ) (ht : 0 < δt) (hx : 0 < δx) :
    ∃ R : ℝ, 0 < R ∧ κ * R < δx ∧ (κ * R) ^ e < δt := by
  have hroot : 0 < δt ^ e⁻¹ := Real.rpow_pos_of_pos ht _
  obtain ⟨q, hq0, hq⟩ := exists_between (lt_min hx hroot)
  have hcancel : κ * (q / κ) = q := by field_simp
  refine ⟨q / κ, div_pos hq0 hκ, ?_, ?_⟩
  · rw [hcancel]
    exact hq.trans_le (min_le_left _ _)
  · rw [hcancel]
    have hqr : q < δt ^ e⁻¹ := hq.trans_le (min_le_right _ _)
    have hpow := Real.rpow_lt_rpow hq0.le hqr he
    simpa only [Real.rpow_inv_rpow ht.le he.ne'] using hpow

/-- Every positive `s` admits a radius with room in both space and backward time inside the unit
cylinder. -/
theorem unit_cylinder_radius_exists (s : ℝ) (hs : 0 < s) :
    ∃ R : ℝ, 0 < R ∧ 8 * R < (1 / 2 : ℝ) ∧
      (8 * R) ^ (2 * s) < 1 - (1 / 2 : ℝ) ^ (2 * s) := by
  have hp : 0 < 2 * s := by positivity
  have hhalf : (1 / 2 : ℝ) ^ (2 * s) < 1 :=
    Real.rpow_lt_one (by norm_num) (by norm_num) hp
  exact admissibleRadius_exists (2 * s) 8
    (1 - (1 / 2 : ℝ) ^ (2 * s)) (1 / 2)
    hp (by norm_num) (by linarith) (by norm_num)

/-- The first C8 margin gives the actual inclusion of the enlarged cylinder. -/
theorem eight_radius_cylinder_subset_unit {d : ℕ} (s : ℝ)
    (t₀ : ℝ) (x₀ : Space d) (R : ℝ)
    (hc : (t₀, x₀) ∈ cylinder s Set.univ (1 / 2 : ℝ))
    (hx : 8 * R < (1 / 2 : ℝ))
    (ht : (8 * R) ^ (2 * s) < 1 - (1 / 2 : ℝ) ^ (2 * s)) :
    centeredCylinder s Set.univ t₀ x₀ (8 * R) ⊆
      cylinder s Set.univ 1 := by
  have hct : -(1 / 2 : ℝ) ^ (2 * s) < t₀ := hc.1.1
  have hcx : ‖x₀‖ < (1 / 2 : ℝ) := by
    simpa only [cylinder, mem_prod, mem_inter_iff, mem_univ,
      true_and, mem_ball, dist_zero_right] using hc.2
  rw [← centeredCylinder_zero_eq]
  apply centeredCylinder_subset
  · simp only [zero_sub, Real.one_rpow]
    linarith
  · exact le_of_lt hc.1.2
  · simpa only [sub_zero] using (show ‖x₀‖ + 8 * R ≤ (1 : ℝ) by linarith)

/-- The additional Hardy time margin in C8 can be imposed at one positive scale. -/
theorem hardy_time_radius_exists (s : ℝ) (hs : 0 < s) :
    ∃ R : ℝ, 0 < R ∧ R ^ (2 * s) <
      (3 / 4 : ℝ) ^ (2 * s) - (1 / 2 : ℝ) ^ (2 * s) := by
  have hp : 0 < 2 * s := by positivity
  have hd : (1 / 2 : ℝ) ^ (2 * s) < (3 / 4 : ℝ) ^ (2 * s) :=
    Real.rpow_lt_rpow (by norm_num) (by norm_num) hp
  obtain ⟨R, hR, _, hRt⟩ := admissibleRadius_exists (2 * s) 1
    ((3 / 4 : ℝ) ^ (2 * s) - (1 / 2 : ℝ) ^ (2 * s)) 1
    hp (by norm_num) (by linarith) (by norm_num)
  exact ⟨R, hR, by simpa using hRt⟩

end MathLeanDirichletHeatKernelBounds.Internal
