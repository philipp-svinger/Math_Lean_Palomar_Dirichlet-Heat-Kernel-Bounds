/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.RotatedCapMembership

/-! Small-slope boundary charts expressed in the original spatial coordinates. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.DomainClosing

open Metric Set
open scoped InnerProductSpace

/-- On a compact boundary patch, every sufficiently small positive dilation
has a normalized small-slope graph in the original ambient space. -/
theorem compact_patch_uniform_small_slope_dilation
    {d : ℕ} {α : ℝ} {Ω K : Set (Space d)}
    (hΩ : IsC1AlphaDomain α Ω) (hα : 0 < α)
    (hK : IsCompact K) (hKfront : K ⊆ frontier Ω) :
    ∃ R₀ : ℝ, 0 < R₀ ∧ R₀ ≤ 1 ∧
      ∀ x ∈ K, ∀ R : ℝ, 0 < R → R ≤ R₀ →
        let H := (fun q : Space d => x + R • q) ⁻¹' Ω
        IsOpen H ∧ (0 : Space d) ∈ frontier H ∧
          ∃ ν : Space d, ‖ν‖ = 1 ∧ ∃ g : Space d → ℝ,
            g 0 = 0 ∧ LipschitzOnWith (1 / 32) g (ball 0 1) ∧
            ∀ q ∈ ball (0 : Space d) 1, q ∈ H ↔ g q < inner ℝ q ν := by
  obtain ⟨a, R₁, hR₁, hScale⟩ := compact_patch_orthogonal_cap_input hΩ hα hK hKfront
  let R₀ := min R₁ (min 1 a.radius)
  refine ⟨R₀, lt_min hR₁ (lt_min zero_lt_one a.radius_pos),
    (min_le_right _ _).trans (min_le_left _ _), ?_⟩
  intro x hx R hR hR₀ H
  obtain ⟨z, _, y₀, _, hLip, _, _, _, hMem⟩ :=
    hScale x hx R hR (hR₀.trans (min_le_left _ _))
  let c := (a.data z).chart
  let e := tangentNormalIsometry c.normal c.normal_unit
  let P (q : Space d) : TangentPlane c.normal := (e.symm q).fst
  let f (u : TangentPlane c.normal) : ℝ := R⁻¹ * (c.graph (y₀ + R • u) - c.graph y₀)
  let S : Space d ≃ₜ Space d :=
    (Homeomorph.smulOfNeZero R hR.ne').trans (Homeomorph.addLeft x)
  have hH : IsOpen H := S.isOpen_preimage.mpr hΩ.1
  have hZero : (0 : Space d) ∈ frontier H := by
    change (0 : Space d) ∈ frontier (S ⁻¹' Ω)
    rw [← S.preimage_frontier]
    simpa [S] using hKfront hx
  have hP (q : Space d) (hq : q ∈ ball (0 : Space d) 1) :
      P q ∈ ball (0 : TangentPlane c.normal) 4 := by
    have hNorm : ‖P q‖ ≤ ‖q‖ := by
      simpa only [P, e.symm.norm_map] using
        WithLp.norm_fst_le (TangentPlane c.normal) (e.symm q)
    exact mem_ball_zero_iff.mpr
      ((hNorm.trans_lt (mem_ball_zero_iff.mp hq)).trans (by norm_num))
  refine ⟨hH, hZero, c.normal, c.normal_unit, f ∘ P, ?_, ?_, ?_⟩
  · simp only [Function.comp_apply, P, map_zero]
    change f 0 = 0
    simp [f]
  · apply LipschitzOnWith.of_dist_le_mul
    intro q hq q' hq'
    have hd : dist (P q) (P q') ≤ dist q q' := by
      simpa only [P, e.symm.dist_map] using WithLp.dist_fst_le (e.symm q) (e.symm q')
    exact (hLip.dist_le_mul (P q) (hP q hq) (P q') (hP q' hq')).trans
      (mul_le_mul_of_nonneg_left hd (by positivity))
  · intro q hq
    let p := WithLp.ofLp (e.symm q)
    have he : e (WithLp.toLp 2 p) = q := by simp [p]
    have hCoord : tangentNormalMap c.normal p = q :=
      (tangentNormalIsometry_apply c.normal c.normal_unit p).symm.trans he
    have hHeight : inner ℝ q c.normal = p.2 := by
      rw [← hCoord, tangentNormalMap_inner_normal c.normal c.normal_unit]
    have hBall : x + R • tangentNormalMap c.normal p ∈ ball x a.radius := by
      rw [hCoord, mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hR.le]
      exact (mul_lt_of_lt_one_right hR (mem_ball_zero_iff.mp hq)).trans_le
        (hR₀.trans ((min_le_right _ _).trans (min_le_right _ _)))
    change x + R • q ∈ Ω ↔ f p.1 < inner ℝ q c.normal
    rw [hHeight, ← hCoord]
    exact hMem p.1 p.2 hBall

end MathLeanDirichletHeatKernelBounds.Internal.DomainClosing
