/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.DomainDensity
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.RadialIntegrals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A boundary corkscrew produces the quantitative interior mass for the
literal barrier projections in the shrinking cylinders. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open MeasureTheory Metric Set

/-- Below one structural radius, every boundary-centered ball contains a
measurable set of the full volume order and uniform depth proportional to
the radius. -/
theorem boundary_projection_mass_exists
    {d : ℕ} (hd : 0 < d) {α : ℝ} {Ω : Set (Space d)}
    (hΩ : IsC1AlphaDomain α Ω) (h₀ : (0 : Space d) ∈ frontier Ω) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ r₀ ≤ 1 / 2 ∧ ∃ θ a : ℝ, 0 < θ ∧ 0 < a ∧
      ∀ r : ℝ, 0 < r → r ≤ r₀ →
        ∃ A : Set (Space d), MeasurableSet A ∧ A ⊆ Ω ∩ ball (0 : Space d) r ∧
          a * r ^ (d : ℝ) ≤ (volume : Measure (Space d)).real A ∧
          ∀ x ∈ A, θ * r ≤ boundaryDistance Ω x := by
  obtain ⟨c⟩ := IsC1AlphaDomain.exists_graphChart hΩ 0 h₀
  obtain ⟨K, hK⟩ := c.graph_lipschitz
  let r₀ : ℝ := min c.radius (1 / 2)
  let θ : ℝ := 1 / (32 * (2 + (K : ℝ)))
  let V := (volume : Measure (Space d)).real (ball 0 1)
  have hθ : 0 < θ := by dsimp only [θ]; positivity
  have hV : 0 < V := unit_ball_volume_real_pos hd
  have hFront := h₀
  rw [hΩ.1.frontier_eq] at hFront
  have hCompl : Ωᶜ.Nonempty := ⟨0, hFront.2⟩
  refine ⟨r₀, lt_min c.radius_pos (by norm_num), min_le_right _ _, θ, V * θ ^ d,
    hθ, mul_pos hV (pow_pos hθ _), ?_⟩
  intro r hr hR
  let x : Space d := 0 + (r / 8) • c.normal
  let ρ := r / (16 * (2 + (K : ℝ)))
  have hρ : 0 < ρ := by dsimp only [ρ]; positivity
  have hCork : ball x ρ ⊆ Ω ∩ ball (0 : Space d) r :=
    (c.interior_corkscrew K hK r hr (hR.trans (min_le_left _ _))).2
  have hθr : θ * r = ρ / 2 := by
    dsimp only [θ, ρ]
    have hK₀ : 0 < 2 + (K : ℝ) := by positivity
    field_simp
    norm_num
  let A := ball x (θ * r)
  have hAr : A ⊆ ball x ρ :=
    ball_subset_ball (by rw [hθr]; linarith only [hρ])
  have hVol : (volume : Measure (Space d)).real A = (V * θ ^ d) * r ^ (d : ℝ) := by
    dsimp only [A]
    rw [ball_volume_real_eq_radius_pow hd x (mul_pos hθ hr),
      mul_pow, Real.rpow_natCast]
    change θ ^ d * r ^ d * V = (V * θ ^ d) * r ^ d
    ring
  refine ⟨A, isOpen_ball.measurableSet, hAr.trans hCork, hVol.ge, ?_⟩
  intro y hy
  change θ * r ≤ infDist y Ωᶜ
  apply (le_infDist hCompl).mpr
  intro z hz
  have hFar : ρ ≤ dist z x := by
    by_contra! hNear
    exact hz (hCork (mem_ball.mpr hNear)).1
  have hNear : dist y x < θ * r := hy
  have hTri := dist_triangle z y x
  rw [dist_comm z y] at hTri
  linarith only [hθr, hFar, hNear, hTri]

end MathLeanDirichletHeatKernelBounds.Internal
