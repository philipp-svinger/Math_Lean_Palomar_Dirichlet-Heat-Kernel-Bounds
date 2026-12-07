/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.DomainClosing
import Mathlib.Analysis.Convex.PathConnected

/-! The connected comparison cap for a normalized graph with constant
values along the normal coordinate. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.DomainClosing

open Metric Set
open scoped NNReal

private theorem roundedHalfBall_pos_smul_mem (d : ℕ) {x : Space (d + 1)}
    (hx : x ∈ roundedHalfBall d) {a : ℝ} (ha : 0 < a) (ha₁ : a ≤ 1) :
    a • x ∈ roundedHalfBall d := by
  let r := ‖x‖ ^ 2
  let k : ℝ := (5 / 4) ^ 2
  have hr₂ : ‖a • x‖ ^ 2 = a ^ 2 * r := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ha, mul_pow]
  have hPos : roundedPositivePart (r - k) < x 0 := sub_neg.mp hx
  let u := a ^ 2 * r - k
  let v := r - k
  have hUV : u ≤ a * v := by
    dsimp only [u, v]
    nlinarith only [mul_nonneg (sub_nonneg.mpr ha₁)
      (show 0 ≤ a * r + k by dsimp only [r, k]; positivity)]
  have hW : roundedPositivePart u ≤ a * roundedPositivePart v := by
    by_cases h : u ≤ 0
    · rw [roundedPositivePart_zero h]
      exact mul_nonneg ha.le (roundedPositivePart_nonneg _)
    · have hu : 0 < u := lt_of_not_ge h
      have hav := hu.trans_le hUV
      have hv : 0 < v := pos_of_mul_pos_right hav ha.le
      have huv := hUV.trans (mul_le_of_le_one_left hv.le ha₁)
      have hTransition := Real.smoothTransition.monotone
        (mul_le_mul_of_nonneg_left huv (by norm_num : (0 : ℝ) ≤ 4))
      unfold roundedPositivePart
      rw [← mul_assoc]
      exact mul_le_mul hUV hTransition (Real.smoothTransition.nonneg _) hav.le
  change roundedPositivePart (‖a • x‖ ^ 2 - k) - (a • x) 0 < 0
  rw [hr₂, PiLp.smul_apply, smul_eq_mul, sub_neg]
  exact hW.trans_lt (mul_lt_mul_of_pos_left hPos ha)

private theorem roundedHalfBall_joinedIn_half (d : ℕ) {x : Space (d + 1)}
    (hx : x ∈ roundedHalfBall d) : JoinedIn (roundedHalfBall d) x ((1 / 2 : ℝ) • x) := by
  let f := fun t : unitInterval => (1 - (t : ℝ) / 2) • x
  have hf : Continuous f := by dsimp only [f]; fun_prop
  refine ⟨⟨⟨f, hf⟩, ?_, ?_⟩, ?_⟩
  · change (1 - (0 : ℝ) / 2) • x = x
    norm_num
  · change (1 - (1 : ℝ) / 2) • x = _
    norm_num
  · intro t
    exact roundedHalfBall_pos_smul_mem d hx (by linarith only [t.property.2])
      (by linarith only [t.property.1])

/-- A rounded half-ball is path connected. Radial contraction enters
the inner flat half-ball, where convexity joins the contracted points. -/
theorem roundedHalfBall_isPathConnected (d : ℕ) : IsPathConnected (roundedHalfBall d) := by
  let S := roundedHalfSpace d ∩ ball (0 : Space (d + 1)) (5 / 4)
  let e : Space (d + 1) := PiLp.single 2 (0 : Fin (d + 1)) (1 / 2 : ℝ)
  have he : e ∈ S := by
    constructor
    · change 0 < e 0
      norm_num [e]
    · exact mem_ball_zero_iff.mpr (by norm_num [e, PiLp.norm_single])
  have hS : IsPathConnected S :=
    ((convex_halfSpace_gt (PiLp.proj 2 (fun _ : Fin (d + 1) => ℝ) 0).isLinear 0).inter
      (convex_ball _ _)).isPathConnected ⟨e, he⟩
  have hSub : S ⊆ roundedHalfBall d := by
    intro x hx
    exact ((Set.ext_iff.mp (roundedHalfBall_flat d)) x |>.mpr hx).1
  have hHalf (x : Space (d + 1)) (hx : x ∈ roundedHalfBall d) : (1 / 2 : ℝ) • x ∈ S := by
    have hPos : 0 < x 0 := (roundedHalfBall_subset_halfSpace d) hx
    have hNorm : ‖x‖ < 15 / 8 := mem_ball_zero_iff.mp (roundedHalfBall_subset_ball d hx)
    constructor
    · change 0 < ((1 / 2 : ℝ) • x) 0
      rw [PiLp.smul_apply, smul_eq_mul]
      positivity
    · apply mem_ball_zero_iff.mpr
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : 0 ≤ (1 / 2 : ℝ))]
      linarith only [hNorm]
  refine ⟨e, hSub he, ?_⟩
  intro x hx
  have h := (hS.joinedIn e he _ (hHalf x hx)).mono hSub
  exact h.trans (roundedHalfBall_joinedIn_half d hx).symm

/-- The exact graph shear has a continuous inverse on the rounded
half-ball. Its image is the normalized closing cap. -/
theorem closingGraphShear_cap_isConnected {d : ℕ}
    (g : Space (d + 1) → ℝ) (hg₀ : g 0 = 0)
    (hg : LipschitzOnWith (1 / 32) g (ball 0 4))
    (hVertical : ∀ x : Space (d + 1), ∀ a : ℝ,
      g (x + a • PiLp.single 2 (0 : Fin (d + 1)) 1) = g x) :
    IsConnected (localClosingCap (closingGraphShear g)) := by
  let e : Space (d + 1) := PiLp.single 2 (0 : Fin (d + 1)) (1 : ℝ)
  let F := closingGraphShear g
  let G (x : Space (d + 1)) := x + g x • e
  have he : ‖e‖ = 1 := by simp [e, PiLp.norm_single]
  have hgF (x : Space (d + 1)) : g (F x) = g x := by
    change g (x - g x • e) = g x
    simpa only [neg_smul, sub_eq_add_neg] using hVertical x (-g x)
  have hFG (x : Space (d + 1)) : F (G x) = x := by
    change x + g x • e - g (x + g x • e) • e = x
    rw [hVertical, add_sub_cancel_right]
  have hGF (x : Space (d + 1)) : G (F x) = x := by
    change x - g x • e + g (F x) • e = x
    rw [hgF, sub_add_cancel]
  have hBall : roundedHalfBall d ⊆ ball (0 : Space (d + 1)) 4 :=
    (roundedHalfBall_subset_ball d).trans (ball_subset_ball (by norm_num))
  have hGc : ContinuousOn G (roundedHalfBall d) :=
    continuous_id.continuousOn.add ((hg.continuousOn.mono hBall).smul continuousOn_const)
  have hImage : G '' roundedHalfBall d = localClosingCap F := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hGnorm : ‖G x‖ ≤ ‖x‖ + |g x| := by
        have h := norm_add_le x (g x • e)
        rw [norm_smul, he, mul_one, Real.norm_eq_abs] at h
        exact h
      have hSmall : |g x| ≤ (1 / 32 : ℝ) * ‖x‖ := by
        have h := hg.dist_le_mul x (hBall hx) 0 (mem_ball_self (by norm_num))
        simp only [hg₀, dist_zero_right, Real.norm_eq_abs] at h
        norm_num at h
        exact h
      have hNorm : ‖x‖ < 15 / 8 := mem_ball_zero_iff.mp (roundedHalfBall_subset_ball d hx)
      refine ⟨mem_ball_zero_iff.mpr (by linarith only [hGnorm, hSmall, hNorm]), ?_⟩
      change F (G x) ∈ roundedHalfBall d
      rwa [hFG]
    · intro hy
      exact ⟨F y, hy.2, hGF y⟩
  exact hImage ▸ ((roundedHalfBall_isPathConnected d).image' hGc).isConnected

/-- Close one normalized small-slope graph using its actual rounded cap.
The cap has the connected regularity predicate and literal distance
agreement in the half ball. -/
theorem exists_connected_normalized_closing_cap {d : ℕ}
    {α : ℝ} (hα : 0 < α) (hα₁ : α ≤ 1)
    (Ω : Set (Space (d + 1))) (g : Space (d + 1) → ℝ) (C : ℝ≥0)
    (hg₀ : g 0 = 0) (hg : LipschitzOnWith (1 / 32) g (ball 0 4))
    (hgC : ContDiffOn ℝ 1 g (ball 0 4))
    (hgH : ∀ x ∈ ball (0 : Space (d + 1)) 4, ∀ y ∈ ball (0 : Space (d + 1)) 4,
        ‖fderiv ℝ g x - fderiv ℝ g y‖ ≤ (C : ℝ) * dist x y ^ α)
    (hVertical : ∀ x : Space (d + 1), ∀ a : ℝ,
      g (x + a • PiLp.single 2 (0 : Fin (d + 1)) 1) = g x)
    (hSide : ∀ x ∈ ball (0 : Space (d + 1)) 4, x ∈ Ω ↔ g x < x 0) :
    ∃ D : Set (Space (d + 1)), IsC1AlphaDomain α D ∧
      Ω ∩ ball 0 1 ⊆ D ∧ D ⊆ Ω ∩ ball 0 2 ∧
      (∀ x ∈ ball (0 : Space (d + 1)) (1 / 2),
        boundaryDistance Ω x = boundaryDistance D x) := by
  obtain ⟨A, B, hHolder⟩ := closingGraphShear_cap_holder d
  obtain ⟨hOpen, _, _, hIn, hOut, _, _, hDist⟩ := closingGraphShear_cap_geometry Ω g hg₀ hg hSide
  obtain ⟨hDefC, hRegular⟩ := closingGraphShear_cap_regular g hg₀ hg hgC
  let F := closingGraphShear g
  let D := localClosingCap F
  let ρ := roundedHalfBallDefining d ∘ F
  let L : ℝ := (A : ℝ) + (B : ℝ) * (C : ℝ)
  have hAtlas := closing_regular_defining_buffered_atlas (R := 1) (K := L) hα (by positivity)
    D 0 ρ (by simpa only [mul_one] using closingGraphShear_cap_outer_bound g hg₀ hg)
    (by simpa only [mul_one] using hDefC)
    (by simpa only [mul_one] using hHolder α hα hα₁ g C hg₀ hg hgC hgH)
    hRegular (by intro x hx; exact ⟨fun h => h.2, fun h => ⟨by simpa using hx, h⟩⟩)
  refine ⟨D, ⟨hOpen, closingGraphShear_cap_isConnected g hg₀ hg hVertical, ?_⟩, hIn, hOut, hDist⟩
  intro x hx
  obtain ⟨hCρ, hρx, hρGrad, hρHolder, hρSide⟩ := hAtlas x hx
  exact ⟨1 / 16, by norm_num, ρ, by simpa only [mul_one] using hCρ, hρx, hρGrad,
    ⟨L.toNNReal, by simpa only [mul_one] using hρHolder⟩,
    by simpa only [mul_one] using hρSide⟩

end MathLeanDirichletHeatKernelBounds.Internal.DomainClosing
