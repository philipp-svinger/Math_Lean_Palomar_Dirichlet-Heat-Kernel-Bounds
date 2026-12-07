/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.ConnectedNormalizedClosingCap
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.RotatedCapMembership

/-! The original boundary atlas constructs connected normalized auxiliary
caps uniformly across a compact patch. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.DomainClosing

open Metric Set
open scoped NNReal

/-- At each sufficiently small patch scale, the normalized domain has the
actual connected rounded comparison cap. The normal rotation is drawn
from the same chart as the derivative and membership bounds. -/
theorem compact_patch_connected_normalized_closing_cap
    {d : ℕ} {α : ℝ} {Ω E : Set (Space (d + 1))}
    (hΩ : IsC1AlphaDomain α Ω) (hα : 0 < α) (hα₁ : α ≤ 1)
    (hE : IsCompact E) (hEfront : E ⊆ frontier Ω) :
    ∃ R₀ : ℝ, 0 < R₀ ∧
      ∀ x ∈ E, ∀ R : ℝ, 0 < R → R ≤ R₀ →
        ∃ O : Space (d + 1) ≃ₗᵢ[ℝ] Space (d + 1),
          let Ω₀ : Set (Space (d + 1)) := (fun q => x + R • O.symm q) ⁻¹' Ω
          ∃ D : Set (Space (d + 1)), IsC1AlphaDomain α D ∧
            Ω₀ ∩ ball 0 1 ⊆ D ∧ D ⊆ Ω₀ ∩ ball 0 2 ∧
            (∀ q ∈ ball (0 : Space (d + 1)) (1 / 2),
              boundaryDistance Ω₀ q = boundaryDistance D q) := by
  obtain ⟨a, R₁, hR₁, hScale⟩ := compact_patch_orthogonal_cap_input hΩ hα hE hEfront
  let R₀ := min R₁ (a.radius / 8)
  refine ⟨R₀, lt_min hR₁ (div_pos a.radius_pos (by norm_num)), ?_⟩
  intro x hx R hR hRSmall
  obtain ⟨z, _, y₀, _, hLip, hDiff, hf₀, hHolder, hMem⟩ :=
    hScale x hx R hR (hRSmall.trans (min_le_left _ _))
  let c := (a.data z).chart
  let O := closingNormalRotation c.normal
  let F := tangentNormalIsometry c.normal c.normal_unit
  let P : Space (d + 1) →L[ℝ] TangentPlane c.normal :=
    (WithLp.fstL 2 ℝ (TangentPlane c.normal) ℝ).comp
      ((F.symm : Space (d + 1) →L[ℝ] WithLp 2 (TangentPlane c.normal × ℝ)).comp
        (O.symm : Space (d + 1) →L[ℝ] Space (d + 1)))
  have hP : ‖P‖ ≤ 1 := by
    apply P.opNorm_le_bound (by norm_num)
    intro q
    have h := WithLp.norm_fst_le (TangentPlane c.normal) (F.symm (O.symm q))
    change ‖P q‖ ≤ ‖F.symm (O.symm q)‖ at h
    simpa only [F.symm.norm_map, O.symm.norm_map, one_mul] using h
  let f : TangentPlane c.normal → ℝ := fun u =>
    R⁻¹ * (c.graph (y₀ + R • u) - c.graph y₀)
  let g : Space (d + 1) → ℝ := f ∘ P
  let C : ℝ≥0 := ((a.holder : ℝ) * R ^ α).toNNReal
  have hCcast : (C : ℝ) = (a.holder : ℝ) * R ^ α :=
    Real.coe_toNNReal _ (mul_nonneg a.holder.coe_nonneg (Real.rpow_nonneg hR.le _))
  have hF (u : TangentPlane c.normal) (hu : u ∈ ball 0 4)
      (v : TangentPlane c.normal) (hv : v ∈ ball 0 4) :
      ‖fderiv ℝ f u - fderiv ℝ f v‖ ≤ (C : ℝ) * dist u v ^ α := by
    simpa only [hCcast] using hHolder u hu v hv
  obtain ⟨hgLip, hgDiff, hgHolder⟩ := closing_linear_lift_cap_input c.normal P hP f
    (C : ℝ) C.coe_nonneg hα.le hLip hDiff hF
  have hg₀ : g 0 = 0 := by simp [g, f]
  have h4R : 4 * R ≤ a.radius := by
    have h := hRSmall.trans (min_le_right _ _)
    linarith only [h, a.radius_pos]
  let Ω₀ : Set (Space (d + 1)) := (fun q => x + R • O.symm q) ⁻¹' Ω
  have hSide : ∀ q ∈ ball (0 : Space (d + 1)) 4, q ∈ Ω₀ ↔ g q < q 0 :=
    closing_orthogonal_recentered_mem_iff c.normal c.normal_unit
      x Ω R a.radius hR h4R f hMem
  let e : Space (d + 1) := PiLp.single 2 (0 : Fin (d + 1)) (1 : ℝ)
  have hPe : P e = 0 := by
    have hO : O.symm e = c.normal := O.symm_apply_eq.mpr
      (closingNormalRotation_normal c.normal c.normal_unit).symm
    have hF₀ : F (WithLp.toLp 2 ((0 : TangentPlane c.normal), (1 : ℝ))) = c.normal := by
      dsimp only [F]
      rw [tangentNormalIsometry_apply c.normal c.normal_unit]
      simp [tangentNormalMap_apply]
    change (F.symm (O.symm e)).fst = 0
    have h := congrArg (fun q : Space (d + 1) => (F.symm q).fst) (hO.trans hF₀.symm)
    simpa only [F.symm_apply_apply, WithLp.toLp_fst] using h
  have hVertical (y : Space (d + 1)) (t : ℝ) : g (y + t • e) = g y := by
    change f (P (y + t • e)) = f (P y)
    rw [map_add, map_smul, hPe, smul_zero, add_zero]
  exact ⟨O, exists_connected_normalized_closing_cap hα hα₁ Ω₀ g C
    hg₀ hgLip hgDiff hgHolder hVertical hSide⟩

end MathLeanDirichletHeatKernelBounds.Internal.DomainClosing
