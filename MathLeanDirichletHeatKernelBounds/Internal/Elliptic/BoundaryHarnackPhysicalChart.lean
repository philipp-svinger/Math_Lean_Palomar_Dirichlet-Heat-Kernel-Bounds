/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.BoundaryHarnackPhysicalCover
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.AffineAuxiliaryCap
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.ParabolicChangeOfVariables
import Mathlib.Tactic.Linarith

/-! Boundary charts for the cutoff and the inner quotient estimates. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Metric Set DomainClosing

/-- One physical parent radius works throughout the closed half cylinder.
At each boundary point the chart at half that radius also supplies the
bounded auxiliary domain for the frozen barrier. -/
theorem boundary_harnack_physical_charts_exists
    {d : ℕ} {s α : ℝ} (hd : 0 < d) (hs : 0 < s) (hα : 0 < α) (hα₁ : α ≤ 1)
    (Ω : Set (Space d)) (hΩ : IsC1AlphaDomain α Ω) :
    ∃ (R : ℝ) (hR : 0 < R), R ≤ 1 ∧
      let b := R * (1 / 2)
      let hb : 0 < b := mul_pos hR (by norm_num)
      ∀ z ∈ closure (cylinder s Ω (1 / 2)), z.2 ∈ frontier Ω →
        ∃ (t₀ : ℝ) (O : Space d ≃ₗᵢ[ℝ] Space d) (W : Set (SpaceTime d))
          (D : Set (Space d)),
        let Ω₁ := spatialAffine z.2 b hb O ⁻¹' Ω
        IsOpen W ∧ z ∈ W ∧
          cylinder s Ω (1 / 2) ∩ W ⊆ centeredCylinder s Ω t₀ z.2 (b * (1 / 8)) ∧
          centeredCylinder s (univ : Set (Space d)) t₀ z.2 R ⊆ cylinder s univ (5 / 8) ∧
          backwardInterval s t₀ R ⊆ backwardInterval s 0 (7 / 8) ∧
          ball z.2 R ⊆ ball 0 1 ∧
          IsC1AlphaDomain α Ω₁ ∧ (0 : Space d) ∈ frontier Ω₁ ∧
          IsC1AlphaDomain α D ∧ Ω₁ ∩ ball 0 1 ⊆ D ∧ D ⊆ Ω₁ ∩ ball 0 2 := by
  have hs₂ : 0 < 2 * s := by positivity
  let E := frontier Ω ∩ closedBall (0 : Space d) (1 / 2)
  have hE : IsCompact E := (isCompact_closedBall _ _).of_isClosed_subset
    (isClosed_frontier.inter isClosed_closedBall) inter_subset_right
  obtain ⟨R₁, hR₁, hCaps⟩ := compact_patch_affine_auxiliary_cap_exists
    hd hα hα₁ hΩ hE (inter_subset_left : E ⊆ frontier Ω)
  obtain ⟨R₂, hR₂, hFit⟩ := boundary_harnack_fitted_physical_cover_exists
    (a := 1 / 16) (η := 1 / 2) (θ := 5 / 8) hs (by norm_num) (by norm_num) (by norm_num) Ω
  let R := min 1 (min R₁ R₂)
  have hR : 0 < R := lt_min one_pos (lt_min hR₁ hR₂)
  have hRR₁ : R ≤ R₁ := (min_le_right _ _).trans (min_le_left _ _)
  have hRR₂ : R ≤ R₂ := (min_le_right _ _).trans (min_le_right _ _)
  let b := R * (1 / 2)
  have hb : 0 < b := mul_pos hR (by norm_num)
  have hbR : b ≤ R := by dsimp only [b]; linarith only [hR]
  refine ⟨R, hR, min_le_left _ _, ?_⟩
  dsimp only
  intro z hz hFront
  have hzB : z.2 ∈ closedBall (0 : Space d) (1 / 2) := by
    have h := closure_minimal (s := cylinder s Ω (1 / 2))
      (Set.prod_mono (subset_univ _) (inter_subset_right.trans ball_subset_closedBall))
      (isClosed_univ.prod (isClosed_closedBall : IsClosed (closedBall (0 : Space d) (1 / 2))))
    exact (h hz).2
  obtain ⟨O, hΩ₁, h₀, D, hD, hIn, hOut, _⟩ :=
    hCaps z.2 ⟨hFront, hzB⟩ b hb (hbR.trans hRR₁)
  obtain ⟨t₀, W, hW, hzW, hParent, hLocal⟩ := hFit R hR hRR₂ z hz
  have hTimes : backwardInterval s t₀ R ⊆ backwardInterval s 0 (7 / 8) := by
    intro t ht
    have hMem : (t, z.2) ∈ centeredCylinder s (univ : Set (Space d)) t₀ z.2 R :=
      ⟨ht, mem_univ z.2, mem_ball_self hR⟩
    have h : t ∈ backwardInterval s 0 (5 / 8) := by
      simpa only [backwardInterval, zero_sub] using (hParent hMem).1
    exact (backwardInterval_subset (sub_le_sub_left
      (Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 5 / 8) (by norm_num) hs₂.le) 0) le_rfl) h
  have hSpace : ball z.2 R ⊆ ball 0 1 := by
    let t := t₀ - R ^ (2 * s) / 2
    have hPower : 0 < R ^ (2 * s) := Real.rpow_pos_of_pos hR _
    have ht : t ∈ backwardInterval s t₀ R := by
      change t₀ - R ^ (2 * s) < t ∧ t < t₀
      dsimp only [t]
      constructor <;> linarith only [hPower]
    intro x hx
    have hMem : (t, x) ∈ centeredCylinder s (univ : Set (Space d)) t₀ z.2 R :=
      ⟨ht, mem_univ x, hx⟩
    exact ball_subset_ball (by norm_num : (5 / 8 : ℝ) ≤ 1) (hParent hMem).2.2
  have hRadius : R * (1 / 16) = b * (1 / 8) := by dsimp only [b]; ring
  rw [hRadius] at hLocal
  exact ⟨t₀, O, W, D, hW, hzW, hLocal, hParent, hTimes, hSpace, hΩ₁, h₀, hD, hIn, hOut⟩

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic

end
