/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.C1AlphaAffinePullback
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.CompactPatchConnectedClosing
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.DomainClosing

/-! After normalization at a sufficiently small physical boundary scale,
the auxiliary cap and the ambient domain have the required geometry. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.DomainClosing

open Metric Set

/-- The two defining inclusions force the depth identity in the half ball.
The auxiliary set may have any number of components. -/
theorem auxiliary_cap_boundaryDistance_eq
    {d : ℕ} {α : ℝ} {Ω D : Set (Space d)} (hΩ : IsC1AlphaDomain α Ω)
    (h₀ : (0 : Space d) ∈ frontier Ω) (hIn : Ω ∩ ball 0 1 ⊆ D) (hOut : D ⊆ Ω) :
    ∀ x ∈ ball (0 : Space d) (1 / 2), boundaryDistance Ω x = boundaryDistance D x := by
  have hAgree : Ω ∩ ball 0 1 = D ∩ ball 0 1 :=
    subset_antisymm (fun _ hx => ⟨hIn hx, hx.2⟩) (inter_subset_inter_left _ hOut)
  intro x hx
  exact IsC1AlphaDomain.boundaryDistance_eq_of_local_agreement hΩ D 0 x 1 h₀ hAgree
    (by norm_num) (mem_ball.mp hx)

/-- The fixed small cap has the right geometry in the very same affine
coordinates as the scaled parabolic equation. -/
theorem compact_patch_affine_auxiliary_cap_exists
    {d : ℕ} (hd : 0 < d) {α : ℝ} {Ω E : Set (Space d)}
    (hα : 0 < α) (hα₁ : α ≤ 1) (hΩ : IsC1AlphaDomain α Ω)
    (hE : IsCompact E) (hEfront : E ⊆ frontier Ω) :
    ∃ R₀ : ℝ, 0 < R₀ ∧
      ∀ x₀ ∈ E, ∀ R : ℝ, ∀ hR : 0 < R, R ≤ R₀ →
      ∃ O : Space d ≃ₗᵢ[ℝ] Space d,
        let Ω₀ := spatialAffine x₀ R hR O ⁻¹' Ω
        IsC1AlphaDomain α Ω₀ ∧ (0 : Space d) ∈ frontier Ω₀ ∧
        ∃ D : Set (Space d), IsC1AlphaDomain α D ∧
          Ω₀ ∩ ball 0 1 ⊆ D ∧ D ⊆ Ω₀ ∩ ball 0 2 ∧
          ∀ x ∈ ball (0 : Space d) (1 / 2), boundaryDistance Ω₀ x = boundaryDistance D x := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  obtain ⟨R₀, hR₀, hCaps⟩ := compact_patch_connected_normalized_closing_cap hΩ hα hα₁ hE hEfront
  refine ⟨R₀, hR₀, ?_⟩
  intro x₀ hx₀ R hR hRR
  obtain ⟨O, D, hD, hIn, hOut, hDist⟩ := hCaps x₀ hx₀ R hR hRR
  let F := spatialAffine x₀ R hR O.symm
  have hZero : (0 : Space (d + 1)) ∈ frontier (F ⁻¹' Ω) := by
    rw [← F.preimage_frontier]
    change F 0 ∈ frontier Ω
    simpa only [F, spatialAffine_apply, map_zero, smul_zero, add_zero] using hEfront hx₀
  exact ⟨O.symm, hΩ.preimage_spatialAffine hα.le x₀ R hR O.symm, hZero,
    D, hD, hIn, hOut, hDist⟩

end MathLeanDirichletHeatKernelBounds.Internal.DomainClosing
