/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.BoundaryHarnackAffineDenominator
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.ClosedCylinderHolderAffine
import Mathlib.Tactic.Linarith

/-! Transport through the two scales of the physical quotient chart. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Metric Set
open scoped ENNReal

/-- The normalized cutoff scale followed by the physical parent map is
the physical half-scale map, for both the domain and spacetime data. -/
theorem boundary_harnack_half_scale_affine_comp
    {d : ℕ} (s t₀ : ℝ) (x₀ : Space d) {R : ℝ} (hR : 0 < R)
    (O : Space d ≃ₗᵢ[ℝ] Space d) (Ω : Set (Space d)) :
    let b := R * (1 / 2)
    let hb : 0 < b := mul_pos hR (by norm_num)
    let O₀ := LinearIsometryEquiv.refl ℝ (Space d)
    let X₀ := spatialAffine x₀ R hR O
    let X₁ := spatialAffine (0 : Space d) (1 / 2) (by norm_num) O₀
    let X := spatialAffine x₀ b hb O
    let P₀ := spacetimeAffine t₀ x₀ R s hR O
    let P₁ := spacetimeAffine 0 (0 : Space d) (1 / 2) s (by norm_num) O₀
    let P := spacetimeAffine t₀ x₀ b s hb O
    X₁ ⁻¹' (X₀ ⁻¹' Ω) = X ⁻¹' Ω ∧ ∀ w, P₀ (P₁ w) = P w := by
  intro b hb O₀ X₀ X₁ X P₀ P₁ P
  have hComp (w : SpaceTime d) : P₀ (P₁ w) = P w := by
    simpa only [P₀, P₁, P, b, O₀, timeAffine_apply, spatialAffine_apply, mul_zero, map_zero,
      smul_zero, add_zero, LinearIsometryEquiv.refl_trans] using
      spacetimeAffine_comp 0 t₀ 0 x₀ (1 / 2) R s (by norm_num) hR O₀ O w
  refine ⟨?_, hComp⟩
  ext x
  change X₀ (X₁ x) ∈ Ω ↔ X x ∈ Ω
  rw [show X₀ (X₁ x) = X x from congrArg Prod.snd (hComp (0, x))]

/-- A physical parent contained in the enlarged cylinder fits the
denominator quarter at the half scale, also in the ambient unit cylinder. -/
theorem boundary_harnack_quarter_of_half_fits
    {d : ℕ} {s R : ℝ} (hs : 0 < s) (hR : 0 < R) (Ω : Set (Space d))
    (t₀ : ℝ) (x₀ : Space d)
    (hParent : centeredCylinder s (univ : Set (Space d)) t₀ x₀ R ⊆
      cylinder s univ (5 / 8)) :
    let E := centeredCylinder s Ω t₀ x₀ ((R * (1 / 2)) * (1 / 4))
    E ⊆ cylinder s Ω (5 / 8) ∧ E ⊆ cylinder s univ 1 := by
  intro E
  have hs₂ : 0 < 2 * s := by positivity
  have hb : 0 < R * (1 / 2) := mul_pos hR (by norm_num)
  have hbr : R * (1 / 2) * (1 / 4) ≤ R := by linarith only [hR]
  have hDom : E ⊆ cylinder s Ω (5 / 8) := by
    refine (centeredCylinder_mono hs (mul_pos hb (by norm_num)) hbr).trans ?_
    intro w hw
    have hW : w ∈ centeredCylinder s (univ : Set (Space d)) t₀ x₀ R :=
      ⟨hw.1, mem_univ _, hw.2.2⟩
    have hw' := hParent hW
    exact ⟨hw'.1, hw.2.1, hw'.2.2⟩
  have hEnlarged : cylinder s Ω (5 / 8) ⊆ cylinder s univ 1 := by
    refine Set.prod_mono (Ioo_subset_Ioo_left ?_) ?_
    · simpa only [Real.one_rpow] using neg_le_neg (Real.rpow_le_one
        (by norm_num : (0 : ℝ) ≤ 5 / 8) (by norm_num) hs₂.le)
    · exact inter_subset_inter (subset_univ Ω) (ball_subset_ball (by norm_num))
  exact ⟨hDom, hDom.trans hEnlarged⟩

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic

end
