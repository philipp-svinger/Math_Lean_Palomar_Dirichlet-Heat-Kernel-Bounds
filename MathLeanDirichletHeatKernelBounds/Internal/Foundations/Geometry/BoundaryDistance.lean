/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.Cylinders
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Distance to the exterior of an open Euclidean domain. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open Set Metric

variable {d : ℕ} {Ω D : Set (Space d)} {x y x₀ z : Space d} {R θ : ℝ}

@[simp] theorem boundaryDistance_univ (x : Space d) :
    boundaryDistance (univ : Set (Space d)) x = 0 := by
  simp [boundaryDistance, infDist_empty]

theorem boundaryDistance_nonneg (Ω : Set (Space d)) (x : Space d) :
    0 ≤ boundaryDistance Ω x := infDist_nonneg

theorem boundaryDistance_pos (hopen : IsOpen Ω) (hne : Ωᶜ.Nonempty) (hx : x ∈ Ω) :
    0 < boundaryDistance Ω x := by
  exact (hopen.isClosed_compl.notMem_iff_infDist_pos hne).mp (by simpa using hx)

theorem boundaryDistance_le_add_dist (Ω : Set (Space d)) (x y : Space d) :
    boundaryDistance Ω x ≤ boundaryDistance Ω y + dist x y :=
  infDist_le_infDist_add_dist

theorem boundaryDistance_lipschitz (Ω : Set (Space d)) (x y : Space d) :
    |boundaryDistance Ω x - boundaryDistance Ω y| ≤ dist x y := by
  apply abs_sub_le_iff.mpr
  constructor
  · have h := boundaryDistance_le_add_dist Ω x y
    linarith
  · have h := boundaryDistance_le_add_dist Ω y x
    rw [dist_comm] at h
    linarith

theorem boundaryDistance_zero_of_compl (hx : x ∈ Ωᶜ) :
    boundaryDistance Ω x = 0 := infDist_zero_of_mem hx

theorem boundaryDistance_zero_of_frontier (hx : x ∈ frontier Ω) :
    boundaryDistance Ω x = 0 := by
  exact infDist_zero_of_mem_closure ((frontier_eq_closure_inter_closure (s := Ω) ▸ hx).2)

theorem ball_boundaryDistance_subset (_hx : x ∈ Ω) (_hopen : IsOpen Ω)
    (_hne : Ωᶜ.Nonempty) : ball x (boundaryDistance Ω x) ⊆ Ω := by
  simpa [boundaryDistance] using (ball_infDist_subset_compl (x := x) (s := Ωᶜ))

theorem exists_nearest_frontier (hx : x ∈ Ω) (hne : Ωᶜ.Nonempty) :
    ∃ z ∈ frontier Ω, boundaryDistance Ω x = dist x z := by
  simpa [boundaryDistance] using
    (exists_mem_frontier_infDist_compl_eq_dist hx (nonempty_compl.mp hne))

/-- For an open domain the minimizing frontier point belongs to the closed exterior. -/
theorem exists_nearest_compl_frontier (hopen : IsOpen Ω) (hx : x ∈ Ω)
    (hne : Ωᶜ.Nonempty) :
    ∃ z ∈ frontier Ω ∩ Ωᶜ, boundaryDistance Ω x = dist x z := by
  obtain ⟨z, hz, hd⟩ := exists_nearest_frontier hx hne
  refine ⟨z, ⟨hz, ?_⟩, hd⟩
  have hfront := hz
  rw [hopen.frontier_eq] at hfront
  exact hfront.2

theorem boundaryDistance_mono (h : D ⊆ Ω) (hne : Ωᶜ.Nonempty) (x : Space d) :
    boundaryDistance D x ≤ boundaryDistance Ω x := by
  exact infDist_le_infDist_of_subset (Set.compl_subset_compl.mpr h) hne

theorem boundaryDistance_interior_lower (hopen : IsOpen Ω) (hne : Ωᶜ.Nonempty)
    (hx : x ∈ Ω) (_hθ₀ : 0 ≤ θ) (_hθ₁ : θ < 1)
    (hy : y ∈ ball x (θ * boundaryDistance Ω x)) :
    (1 - θ) * boundaryDistance Ω x < boundaryDistance Ω y := by
  have hp := boundaryDistance_pos hopen hne hx
  have hd : dist x y < θ * boundaryDistance Ω x := by simpa [dist_comm] using hy
  have ht := boundaryDistance_le_add_dist Ω x y
  nlinarith

theorem boundaryDistance_interior_upper (_hopen : IsOpen Ω) (_hne : Ωᶜ.Nonempty)
    (_hx : x ∈ Ω) (_hθ₀ : 0 ≤ θ)
    (hy : y ∈ ball x (θ * boundaryDistance Ω x)) :
    boundaryDistance Ω y < (1 + θ) * boundaryDistance Ω x := by
  have hd : dist y x < θ * boundaryDistance Ω x := by simpa [dist_comm] using hy
  have ht := boundaryDistance_le_add_dist Ω y x
  nlinarith

theorem boundaryDistance_near_boundary (hz : z ∈ frontier Ω) (_hR : 0 < R)
    (hy : y ∈ ball z R) : boundaryDistance Ω y < R := by
  have ht := boundaryDistance_le_add_dist Ω y z
  rw [boundaryDistance_zero_of_frontier hz] at ht
  have hd : dist y z < R := hy
  linarith

theorem boundaryDistance_near_compl (hz : z ∈ Ωᶜ) (_hR : 0 < R)
    (hy : y ∈ ball z R) : boundaryDistance Ω y < R := by
  have ht := boundaryDistance_le_add_dist Ω y z
  rw [boundaryDistance_zero_of_compl hz] at ht
  have hd : dist y z < R := hy
  linarith

/-- A complement point in the ball of radius `16R` bounds the boundary distance by `24R`
throughout the ball of radius `8R`. -/
theorem boundaryDistance_nearby_case (_hR : 0 < R)
    (hz : z ∈ ball x₀ (16 * R) ∩ Ωᶜ) (hy : y ∈ ball x₀ (8 * R)) :
    boundaryDistance Ω y < 24 * R := by
  have htri : dist y z ≤ dist y x₀ + dist x₀ z := dist_triangle _ _ _
  have hy' : dist y x₀ < 8 * R := hy
  have hz' : dist x₀ z < 16 * R := by simpa only [mem_ball, dist_comm] using hz.1
  have ht := boundaryDistance_le_add_dist Ω y z
  rw [boundaryDistance_zero_of_compl hz.2] at ht
  linarith

/-- In the nearby-exterior case, the center distance is strictly below `16R`. -/
theorem boundaryDistance_nearby_center (hz : z ∈ ball x₀ (16 * R) ∩ Ωᶜ) :
    boundaryDistance Ω x₀ < 16 * R := by
  have ht : boundaryDistance Ω x₀ ≤ dist x₀ z := infDist_le_dist_of_mem hz.2
  have hz' : dist x₀ z < 16 * R := by simpa only [mem_ball, dist_comm] using hz.1
  linarith

/-- From a nearby exterior point, an interior center has a nearby minimizing boundary point. -/
theorem boundaryDistance_boundary_case (hx₀ : x₀ ∈ Ω) (hne : Ωᶜ.Nonempty)
    (hdcenter : boundaryDistance Ω x₀ < 16 * R) :
    ∃ z ∈ frontier Ω ∩ ball x₀ (16 * R),
      ∀ y ∈ ball x₀ (8 * R), boundaryDistance Ω y < 24 * R := by
  obtain ⟨z, hz, hdist⟩ := exists_nearest_frontier hx₀ hne
  refine ⟨z, ⟨hz, ?_⟩, ?_⟩
  · rw [mem_ball, dist_comm, ← hdist]
    exact hdcenter
  · intro y hy
    have ht := boundaryDistance_le_add_dist Ω y x₀
    have hy' : dist y x₀ < 8 * R := hy
    linarith

/-- If the sixteen-radius ball is interior, distance on the small ball retains `15/16`. -/
theorem boundaryDistance_interior_case (_hR : 0 < R) (hne : Ωᶜ.Nonempty)
    (hball : ball x₀ (16 * R) ⊆ Ω) (hy : y ∈ ball x₀ R) :
    (15 / 16 : ℝ) * boundaryDistance Ω x₀ < boundaryDistance Ω y := by
  have hcenter : 16 * R ≤ boundaryDistance Ω x₀ := by
    apply (le_infDist hne).mpr
    intro z hz
    have hn : z ∉ ball x₀ (16 * R) := fun hzball => hz (hball hzball)
    simpa only [mem_ball, not_lt, dist_comm] using hn
  have hy' : dist y x₀ < R := hy
  have ht := boundaryDistance_le_add_dist Ω x₀ y
  rw [dist_comm] at ht
  nlinarith

/-- On the larger ball in the interior case, distance is at most `3/2` of center distance. -/
theorem boundaryDistance_interior_case_upper (_hR : 0 < R) (hne : Ωᶜ.Nonempty)
    (hball : ball x₀ (16 * R) ⊆ Ω) (hy : y ∈ ball x₀ (8 * R)) :
    boundaryDistance Ω y < (3 / 2 : ℝ) * boundaryDistance Ω x₀ := by
  have hcenter : 16 * R ≤ boundaryDistance Ω x₀ := by
    apply (le_infDist hne).mpr
    intro z hz
    have hn : z ∉ ball x₀ (16 * R) := fun hzball => hz (hball hzball)
    simpa only [mem_ball, not_lt, dist_comm] using hn
  have hy' : dist y x₀ < 8 * R := hy
  have ht := boundaryDistance_le_add_dist Ω y x₀
  nlinarith

/-- A bounded domain in positive dimension has exterior points. -/
theorem boundedDomain_compl_nonempty (hd : 0 < d) (hΩ : Bornology.IsBounded Ω) :
    Ωᶜ.Nonempty := by
  let : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  by_contra h
  have hΩuniv : Ω = univ := (Set.compl_empty_iff).mp (Set.not_nonempty_iff_eq_empty.mp h)
  exact NormedSpace.unbounded_univ ℝ (Space d) (hΩuniv ▸ hΩ)

/-- A bounded domain has compact frontier in finite-dimensional Euclidean space. -/
theorem boundedDomain_frontier_compact (hΩ : Bornology.IsBounded Ω) :
    IsCompact (frontier Ω) := by
  exact hΩ.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure

/-- The chart-free geometric dichotomy used in the freezing estimate. -/
theorem boundaryDistance_freezing_cases (hR : 0 < R) (hne : Ωᶜ.Nonempty) :
    (∃ z ∈ ball x₀ (16 * R) ∩ Ωᶜ,
      boundaryDistance Ω x₀ < 16 * R ∧
      ∀ y ∈ ball x₀ (8 * R), boundaryDistance Ω y < 24 * R) ∨
    (ball x₀ (16 * R) ⊆ Ω ∧
      ∀ y ∈ ball x₀ R,
        (15 / 16 : ℝ) * boundaryDistance Ω x₀ < boundaryDistance Ω y) := by
  classical
  by_cases hball : ball x₀ (16 * R) ⊆ Ω
  · exact Or.inr ⟨hball, fun y hy => boundaryDistance_interior_case hR hne hball hy⟩
  · obtain ⟨z, hz, hn⟩ := Set.not_subset.mp hball
    exact Or.inl ⟨z, ⟨hz, hn⟩, boundaryDistance_nearby_center ⟨hz, hn⟩,
      fun y hy => boundaryDistance_nearby_case hR ⟨hz, hn⟩ hy⟩

end MathLeanDirichletHeatKernelBounds.Internal
