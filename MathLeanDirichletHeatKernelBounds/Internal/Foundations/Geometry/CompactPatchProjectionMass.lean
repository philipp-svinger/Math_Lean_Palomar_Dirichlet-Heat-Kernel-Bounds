/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.BoundaryProjectionMass
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.ParabolicChangeOfVariables

/-! Quantitative interior mass in the dilations of a compact boundary patch. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open MeasureTheory Metric Set

/-- All normalized balls of radius at most one on a compact boundary patch
contain a set of uniform volume order whose physical image lies at depth
comparable to the effective physical radius. -/
theorem compact_patch_projection_mass_exists
    {d : ℕ} (hd : 0 < d) {α : ℝ} {Ω E : Set (Space d)}
    (hΩ : IsC1AlphaDomain α Ω) (hα : 0 < α) (hE : IsCompact E)
    (hFront : E ⊆ frontier Ω) :
    ∃ a₀ θ b : ℝ, 0 < a₀ ∧ a₀ ≤ 1 / 4 ∧ 0 < θ ∧ 0 < b ∧
      ∀ c ∈ E, ∀ a r : ℝ, 0 < a → a ≤ a₀ → 0 < r → r ≤ 1 →
        ∃ A : Set (Space d), MeasurableSet A ∧ A ⊆ ball 0 r ∧
          b * r ^ (d : ℝ) ≤ (volume : Measure (Space d)).real A ∧
          ∀ x ∈ A, c + a • x ∈ Ω ∧ θ * (a * r) ≤ boundaryDistance Ω (c + a • x) := by
  obtain ⟨atlas⟩ := compactBoundary_uniformCharts hΩ hα hE hFront
  obtain ⟨δ, hδ, hCork⟩ := atlas.uniform_frontier_corkscrew hΩ.1 hFront
  let a₀ := min δ (1 / 4)
  let θ : ℝ := 1 / (64 * (2 + (atlas.lipschitz : ℝ)))
  let V := (volume : Measure (Space d)).real (ball 0 1)
  have hθ : 0 < θ := by dsimp [θ]; positivity
  refine ⟨a₀, θ, V * θ ^ d, lt_min hδ (by norm_num), min_le_right _ _, hθ,
    mul_pos (unit_ball_volume_real_pos hd) (pow_pos hθ _), ?_⟩
  intro c hc a r ha ha₀ hr hr₁
  let R := a * r
  have hR : 0 < R := mul_pos ha hr
  have hRδ : R ≤ δ := (mul_le_of_le_one_right ha.le hr₁).trans
    (ha₀.trans (min_le_left _ _))
  obtain ⟨ν, _, hρ, hGeom⟩ := hCork c hc R hR hRδ
  let F := spatialAffine c a ha (LinearIsometryEquiv.refl ℝ (Space d))
  let x₁ : Space d := (r / 8) • ν
  let ρ := R / (32 * (2 + (atlas.lipschitz : ℝ)))
  let A := ball x₁ (θ * r)
  have hF (x : Space d) : F x = c + a • x := rfl
  have hFzero : F 0 = c := by rw [hF, smul_zero, add_zero]
  have hFone : F x₁ = c + (R / 8) • ν := by
    change c + a • ((r / 8) • ν) = c + (R / 8) • ν
    rw [smul_smul, show a * (r / 8) = R / 8 from by dsimp [R]; ring]
  have hDist (x y : Space d) : dist (F x) (F y) = a * dist x y :=
    spatialAffine_dist c a ha _ x y
  have hScale : a * (θ * r) = ρ / 2 := by
    have hDen : 0 < 2 + (atlas.lipschitz : ℝ) := by positivity
    dsimp only [θ, ρ, R]
    field_simp
    ring
  have hAin {x : Space d} (hx : x ∈ A) : F x ∈ ball (F x₁) ρ := by
    rw [mem_ball, hDist]
    have hn := mul_lt_mul_of_pos_left (mem_ball.mp hx) ha
    rw [hScale] at hn
    exact hn.trans (half_lt_self hρ)
  have hCompl : Ωᶜ.Nonempty := by
    have hcF := hFront hc
    rw [hΩ.1.frontier_eq] at hcF
    exact ⟨c, hcF.2⟩
  have hPull {x : Space d} (hx : x ∈ A) : F x ∈ Ω ∩ ball c R := by
    apply hGeom
    rw [← hFone]
    exact hAin hx
  have hVol : (volume : Measure (Space d)).real A = (V * θ ^ d) * r ^ (d : ℝ) := by
    dsimp only [A]
    rw [ball_volume_real_eq_radius_pow hd x₁ (mul_pos hθ hr), mul_pow, Real.rpow_natCast]
    change θ ^ d * r ^ d * V = (V * θ ^ d) * r ^ d
    ring
  refine ⟨A, isOpen_ball.measurableSet, ?_, hVol.ge, ?_⟩
  · intro x hx
    have h := mem_ball.mp (hPull hx).2
    rw [← hFzero, hDist] at h
    exact mem_ball.mpr (lt_of_mul_lt_mul_left h ha.le)
  · intro x hx
    change F x ∈ Ω ∧ θ * R ≤ boundaryDistance Ω (F x)
    refine ⟨(hPull hx).1, (le_infDist hCompl).mpr ?_⟩
    intro z hz
    have hFar : ρ ≤ dist z (F x₁) := by
      by_contra! hn
      apply hz
      apply (hGeom ?_).1
      rw [← hFone]
      exact mem_ball.mpr hn
    have hNear := mul_lt_mul_of_pos_left (mem_ball.mp hx) ha
    rw [hScale, ← hDist] at hNear
    have hTri := dist_triangle z (F x) (F x₁)
    rw [dist_comm z (F x)] at hTri
    have hθR : θ * R = ρ / 2 := by rw [← hScale]; dsimp [R]; ring
    linarith only [hθR, hFar, hNear, hTri]

end MathLeanDirichletHeatKernelBounds.Internal

end
