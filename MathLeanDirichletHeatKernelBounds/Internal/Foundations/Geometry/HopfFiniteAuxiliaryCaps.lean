/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.AffineAuxiliaryCap

/-! A finite choice of fixed normalized domains for the moving Hopf cap. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.DomainClosing

open Metric Set

/-- A compact boundary patch can use finitely many fixed auxiliary caps
at a common scale. Each point is within one eighth of the scale from a
chosen center. The domain and auxiliary cap can therefore be fixed before
a center for the freezing comparison and the elliptic kernel are chosen. -/
theorem hopf_finite_auxiliary_caps_exists
    {d : ℕ} (hd : 0 < d) {α : ℝ} {Ω E : Set (Space d)}
    (hα : 0 < α) (hα₁ : α ≤ 1) (hΩ : IsC1AlphaDomain α Ω)
    (hE : IsCompact E) (hEF : E ⊆ frontier Ω) :
    ∃ b₀ : ℝ, 0 < b₀ ∧ ∀ b : ℝ, ∀ hb : 0 < b, b ≤ b₀ →
      ∃ F : Set (Space d), F.Finite ∧ F ⊆ E ∧
        (∀ z ∈ E, ∃ y ∈ F, z ∈ ball y (b / 8)) ∧
        ∀ y ∈ F, ∃ O : Space d ≃ₗᵢ[ℝ] Space d,
          let S := spatialAffine y b hb O
          let Ω₀ := S ⁻¹' Ω
          IsC1AlphaDomain α Ω₀ ∧ (0 : Space d) ∈ frontier Ω₀ ∧
          (∀ z ∈ frontier Ω ∩ ball y (b / 8),
            S.symm z ∈ frontier Ω₀ ∩ ball (0 : Space d) (1 / 8)) ∧
          ∃ D : Set (Space d), IsC1AlphaDomain α D ∧
            Ω₀ ∩ ball 0 1 ⊆ D ∧ D ⊆ Ω₀ ∩ ball 0 2 := by
  obtain ⟨b₀, hb₀, hCaps⟩ :=
    compact_patch_affine_auxiliary_cap_exists hd hα hα₁ hΩ hE hEF
  refine ⟨b₀, hb₀, ?_⟩
  intro b hb hb₀'
  have hCover : E ⊆ ⋃ y ∈ E, ball y (b / 8) := by
    intro z hz
    exact mem_iUnion.mpr ⟨z, mem_iUnion.mpr ⟨hz, mem_ball_self (by positivity)⟩⟩
  obtain ⟨F, hFE, hF, hUnion⟩ := hE.elim_finite_subcover_image
    (fun _ _ => isOpen_ball) hCover
  refine ⟨F, hF, hFE, ?_, ?_⟩
  · intro z hz
    obtain ⟨y, hyUnion⟩ := mem_iUnion.mp (hUnion hz)
    obtain ⟨hy, hzBall⟩ := mem_iUnion.mp hyUnion
    exact ⟨y, hy, hzBall⟩
  · intro y hy
    obtain ⟨O, hPull, hOrigin, D, hD, hIn, hOut, _⟩ := hCaps y (hFE hy) b hb hb₀'
    refine ⟨O, hPull, hOrigin, ?_, D, hD, hIn, hOut⟩
    let S := spatialAffine y b hb O
    intro z hz
    change S.symm z ∈ frontier (S ⁻¹' Ω) ∩ ball (0 : Space d) (1 / 8)
    constructor
    · rw [← S.preimage_frontier]
      simpa only [mem_preimage, S.apply_symm_apply] using hz.1
    · have hBall : S ⁻¹' ball y (b / 8) = ball (0 : Space d) (1 / 8) := by
        rw [show b / 8 = b * (1 / 8 : ℝ) by ring]
        simpa only [spatialAffine_apply, map_zero, smul_zero, add_zero] using
          spatialAffine_preimage_ball y b hb O (0 : Space d) (1 / 8)
      rw [← hBall]
      simpa only [mem_preimage, S.apply_symm_apply] using hz.2

end MathLeanDirichletHeatKernelBounds.Internal.DomainClosing

end
