/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Basic

/-! Open backward intervals and centered cylinders. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open Set Metric

variable {d : ℕ}

/-- Open backward time interval at time `t₀`. -/
def backwardInterval (s t₀ R : ℝ) : Set ℝ :=
  Ioo (t₀ - R ^ (2 * s)) t₀

/-- The centered open cylinder with spatial domain `D`. -/
def centeredCylinder (s : ℝ) (D : Set (Space d))
    (t₀ : ℝ) (x₀ : Space d) (R : ℝ) : Set (SpaceTime d) :=
  backwardInterval s t₀ R ×ˢ (D ∩ ball x₀ R)

theorem backwardInterval_subset {s t₁ t₀ r R : ℝ}
    (hleft : t₀ - R ^ (2 * s) ≤ t₁ - r ^ (2 * s))
    (hright : t₁ ≤ t₀) :
    backwardInterval s t₁ r ⊆ backwardInterval s t₀ R := by
  intro t ht
  exact ⟨lt_of_le_of_lt hleft ht.1, lt_of_lt_of_le ht.2 hright⟩

theorem ball_subset_of_center_distance {x₁ x₀ : Space d} {r R : ℝ}
    (hspace : ‖x₁ - x₀‖ + r ≤ R) :
    ball x₁ r ⊆ ball x₀ R := by
  intro x hx
  rw [mem_ball] at hx ⊢
  have htri : dist x x₀ ≤ dist x x₁ + dist x₁ x₀ := dist_triangle _ _ _
  rw [dist_eq_norm, dist_eq_norm] at htri
  rw [dist_eq_norm] at hx ⊢
  have hn : ‖x₁ - x₀‖ = dist x₁ x₀ := (dist_eq_norm _ _).symm
  rw [← hn] at htri
  linarith

/-- Inclusion requires the actual lower and upper time endpoint inequalities. -/
theorem centeredCylinder_subset {s t₁ t₀ r R : ℝ}
    {D : Set (Space d)} {x₁ x₀ : Space d}
    (hleft : t₀ - R ^ (2 * s) ≤ t₁ - r ^ (2 * s))
    (hright : t₁ ≤ t₀)
    (hspace : ‖x₁ - x₀‖ + r ≤ R) :
    centeredCylinder s D t₁ x₁ r ⊆ centeredCylinder s D t₀ x₀ R := by
  rintro ⟨t, x⟩ h
  exact ⟨backwardInterval_subset hleft hright h.1,
    ⟨h.2.1, ball_subset_of_center_distance hspace h.2.2⟩⟩

theorem centeredCylinder_mono {s t₀ r R : ℝ}
    {D : Set (Space d)} {x₀ : Space d}
    (hs : 0 < s) (hr : 0 < r) (h : r ≤ R) :
    centeredCylinder s D t₀ x₀ r ⊆ centeredCylinder s D t₀ x₀ R := by
  apply centeredCylinder_subset
  · have hp := radius_two_mul_s_mono hs hr h
    linarith
  · exact le_refl _
  · simpa using h

theorem centeredCylinder_zero_eq (s : ℝ) (D : Set (Space d)) (R : ℝ) :
    centeredCylinder s D 0 0 R = cylinder s D R := by
  simp [centeredCylinder, backwardInterval, cylinder]

end MathLeanDirichletHeatKernelBounds.Internal
