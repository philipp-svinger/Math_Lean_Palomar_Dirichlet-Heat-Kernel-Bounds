/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.BoundaryDistance

/-! Reusable mathematical consequences and concrete adapters. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.BoundaryDistance

open Set Metric
open MathLeanDirichletHeatKernelBounds.Internal

variable {d : ℕ} {Ω : Set (Space d)} {x x₀ y : Space d} {R θ : ℝ}

/-- An interior center either has a nearby boundary point or lies in an interior ball of radius
`16R`. -/
theorem freezing_geometry (hopen : IsOpen Ω) (hne : Ωᶜ.Nonempty)
    (hx₀ : x₀ ∈ Ω) (hR : 0 < R) :
    0 < boundaryDistance Ω x₀ ∧
    ((∃ z ∈ frontier Ω ∩ ball x₀ (16 * R),
      ∀ y ∈ ball x₀ (8 * R), boundaryDistance Ω y < 24 * R) ∨
    (ball x₀ (16 * R) ⊆ Ω ∧
      (∀ y ∈ ball x₀ R,
        (15 / 16 : ℝ) * boundaryDistance Ω x₀ < boundaryDistance Ω y) ∧
      (∀ y ∈ ball x₀ (8 * R),
        boundaryDistance Ω y < (3 / 2 : ℝ) * boundaryDistance Ω x₀))) := by
  refine ⟨boundaryDistance_pos hopen hne hx₀, ?_⟩
  rcases boundaryDistance_freezing_cases hR hne with hnear | hinside
  · obtain ⟨z, hz, hdcenter, _⟩ := hnear
    exact Or.inl (boundaryDistance_boundary_case hx₀ hne hdcenter)
  · exact Or.inr ⟨hinside.1, hinside.2,
      fun y hy => boundaryDistance_interior_case_upper hR hne hinside.1 hy⟩

end MathLeanDirichletHeatKernelBounds.Internal.BoundaryDistance
