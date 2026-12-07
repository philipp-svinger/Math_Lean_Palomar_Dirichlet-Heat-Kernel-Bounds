/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.HopfNormalizedNearBoundary
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.BoundaryDistance
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.HopfPhysicalChartData
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.HopfFiniteAuxiliaryCaps

/-! A fixed finite family of normalized Hopf charts in an open buffer. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

open Metric Set DomainClosing
open MathLeanDirichletHeatKernelBounds.Internal.Elliptic

/-- A bounded `C^{1,α}` domain admits one fixed finite family of normalized
Hopf charts whose physical two-radius buffers lie in any prescribed open buffer of
its closure. The scale, charts, and closing domains are chosen before the
kernel or any moving barrier radius. The affine maps retain their exact
distance and boundary-depth scaling. -/
theorem hopf_fixed_normalized_charts_exists
    {d : ℕ} (hd : 0 < d) {α : ℝ} (hα : 0 < α) (hα₁ : α ≤ 1)
    (Ω Ωbuf : Set (Space d)) (hΩ : IsC1AlphaDomain α Ω)
    (hΩbounded : Bornology.IsBounded Ω)
    (hΩbuf : IsOpen Ωbuf) (hΩΩbuf : closure Ω ⊆ Ωbuf) :
    ∃ b₀ : ℝ, ∃ hb₀ : 0 < b₀, b₀ ≤ 1 ∧
      ∃ F : Set (Space d), F.Finite ∧ F ⊆ frontier Ω ∧
        (∀ z ∈ frontier Ω, ∃ i : F, z ∈ ball i.val (b₀ / 8)) ∧
        ∃ O : (i : F) → Space d ≃ₗᵢ[ℝ] Space d,
        ∃ Dhat : F → Set (Space d),
          let S (i : F) := spatialAffine i.val b₀ hb₀ (O i)
          let Ωhat (i : F) := S i ⁻¹' Ω
          (∀ i : F, ball i.val (2 * b₀) ⊆ Ωbuf) ∧
          (∀ i, S i 0 = i.val) ∧
          (∀ i, IsC1AlphaDomain α (Ωhat i) ∧
            (0 : Space d) ∈ frontier (Ωhat i)) ∧
          (∀ i, IsC1AlphaDomain α (Dhat i) ∧
            Ωhat i ∩ ball 0 1 ⊆ Dhat i ∧ Dhat i ⊆ Ωhat i ∩ ball 0 2) ∧
          (∀ i z, z ∈ frontier Ω → z ∈ ball i.val (b₀ / 8) →
            (S i).symm z ∈ frontier (Ωhat i) ∩ ball 0 (1 / 8)) ∧
          (∀ i x y, dist (S i x) (S i y) = b₀ * dist x y) ∧
          (∀ i x, boundaryDistance Ω (S i x) =
            b₀ * boundaryDistance (Ωhat i) x) ∧
          (∀ i x z, x ∈ Ω → z ∈ frontier Ω →
            boundaryDistance Ω x = dist x z →
            (S i).symm x ∈ Ωhat i ∧
              (S i).symm z ∈ frontier (Ωhat i) ∧
              boundaryDistance Ω x =
                b₀ * boundaryDistance (Ωhat i) ((S i).symm x) ∧
              boundaryDistance (Ωhat i) ((S i).symm x) =
                dist ((S i).symm x) ((S i).symm z)) := by
  classical
  have hE : IsCompact (frontier Ω) := boundedDomain_frontier_compact hΩbounded
  obtain ⟨bCap, hbCap, hCaps⟩ :=
    DomainClosing.hopf_finite_auxiliary_caps_exists hd hα hα₁ hΩ hE
      (show frontier Ω ⊆ frontier Ω from fun _ hx => hx)
  obtain ⟨δ, hδ, hδbuf⟩ :=
    hΩbounded.isCompact_closure.exists_thickening_subset_open hΩbuf hΩΩbuf
  let b₀ := min bCap (min (δ / 2) 1)
  have hb₀ : 0 < b₀ := by
    dsimp only [b₀]
    exact lt_min hbCap (lt_min (half_pos hδ) (by norm_num))
  have hb₀Cap : b₀ ≤ bCap := by
    dsimp only [b₀]
    exact min_le_left _ _
  have hb₀δ : 2 * b₀ ≤ δ := by
    have h : b₀ ≤ δ / 2 := (min_le_right _ _).trans (min_le_left _ _)
    linarith only [h]
  have hb₀one : b₀ ≤ 1 := by
    dsimp only [b₀]
    exact (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨F, hF, hFE, hCover, hCharts⟩ := hCaps b₀ hb₀ hb₀Cap
  choose Oraw hΩhatRaw hOriginRaw hZhatRaw Draw hDraw hInRaw hOutRaw using hCharts
  let O : (i : F) → Space d ≃ₗᵢ[ℝ] Space d := fun i => Oraw i.val i.property
  let Dhat : F → Set (Space d) := fun i => Draw i.val i.property
  let S (i : F) := spatialAffine i.val b₀ hb₀ (O i)
  let Ωhat (i : F) := S i ⁻¹' Ω
  refine ⟨b₀, hb₀, hb₀one, F, hF, hFE, ?_, O, Dhat, ?_⟩
  · intro z hz
    obtain ⟨y, hyF, hzy⟩ := hCover z hz
    exact ⟨⟨y, hyF⟩, hzy⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i x hx
      exact hδbuf (ball_subset_thickening (frontier_subset_closure (hFE i.property)) δ
        ((ball_subset_ball hb₀δ) hx))
    · intro i
      simp only [spatialAffine_apply, map_zero, smul_zero, add_zero]
    · intro i
      exact ⟨hΩhatRaw i.val i.property, hOriginRaw i.val i.property⟩
    · intro i
      exact ⟨hDraw i.val i.property, hInRaw i.val i.property, hOutRaw i.val i.property⟩
    · intro i z hzFront hzNear
      exact hZhatRaw i.val i.property z ⟨hzFront, hzNear⟩
    · intro i x y
      exact spatialAffine_dist i.val b₀ hb₀ (O i) x y
    · intro i x
      have h := boundaryDistance_spatialAffine_image i.val b₀ hb₀ (O i)
        (Ωhat i) x
      change boundaryDistance (S i '' Ωhat i) (S i x) = _ at h
      rw [Set.image_preimage_eq Ω (S i).surjective] at h
      exact h
    · intro i x z hx hz hDist
      exact hopf_affine_nearest_frontier_data Ω i.val x z hb₀ (O i) hx hz hDist

end MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

end
