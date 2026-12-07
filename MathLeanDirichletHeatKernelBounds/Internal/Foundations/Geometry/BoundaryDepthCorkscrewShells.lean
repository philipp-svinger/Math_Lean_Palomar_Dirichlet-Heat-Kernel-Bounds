/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Interface.Definitions
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.BoundaryDistance
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.DomainDensity
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.RotatedCapMembership
import Mathlib.Tactic.Linarith

/-! Disjoint interior depth balls at consecutive geometric scales about
a nearest frontier point. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open Metric Set DomainClosing

/-- A bounded C¹,α domain has one interior corkscrew constant and radius
for its whole frontier. -/
theorem bounded_c1Alpha_uniform_interior_corkscrew
    {d : ℕ} {α : ℝ} {Ω : Set (Space d)} (hΩ : IsC1AlphaDomain α Ω)
    (hα : 0 < α) (hBound : Bornology.IsBounded Ω) :
    ∃ κ ρ : ℝ, 0 < κ ∧ κ ≤ 1 ∧ 0 < ρ ∧
      ∀ z ∈ frontier Ω, ∀ R : ℝ, 0 < R → R ≤ ρ →
        ∃ c : Space d, ball c (κ * R) ⊆ Ω ∩ ball z R := by
  have hCompact : IsCompact (frontier Ω) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_frontier
      (hBound.closure.subset frontier_subset_closure)
  obtain ⟨a, _, _, _⟩ := compact_patch_orthogonal_cap_input hΩ hα hCompact Subset.rfl
  obtain ⟨ρ, hρ, hCork⟩ := a.uniform_frontier_corkscrew hΩ.1 Subset.rfl
  let κ : ℝ := (32 * (2 + (a.lipschitz : ℝ)))⁻¹
  have hDen : (1 : ℝ) ≤ 32 * (2 + (a.lipschitz : ℝ)) := by
    linarith only [a.lipschitz.coe_nonneg]
  refine ⟨κ, ρ, inv_pos.mpr (zero_lt_one.trans_le hDen), inv_le_one_of_one_le₀ hDen, hρ, ?_⟩
  intro z hz R hR hRρ
  obtain ⟨ν, -, -, hb⟩ := hCork z hz R hR hRρ
  refine ⟨z + (R / 8) • ν, ?_⟩
  simpa only [κ, inv_mul_eq_div] using hb

/-- The half-radius corkscrew balls at successive geometric scales are
disjoint and each retains a definite depth and distance from the base
point. The first ball already lies outside the small depth ball. -/
theorem exists_disjoint_boundary_depth_corkscrew_shells
    {d : ℕ} {Ω : Set (Space d)} {κ ρ : ℝ}
    (hΩ : IsOpen Ω) (hExt : Ωᶜ.Nonempty) (hκ : 0 < κ) (hκ₁ : κ ≤ 1)
    (hCork : ∀ z ∈ frontier Ω, ∀ R : ℝ, 0 < R → R ≤ ρ →
      ∃ c : Space d, ball c (κ * R) ⊆ Ω ∩ ball z R)
    {x : Space d} (hx : x ∈ Ω) (N : ℕ)
    (hScale : (16 / κ) ^ N * boundaryDistance Ω x ≤ ρ) :
    let r := boundaryDistance Ω x
    let R (i : Fin N) := (16 / κ) ^ (i.val + 1) * r
    ∃ centers : Fin N → Space d,
      Pairwise (fun i j => Disjoint (ball (centers i) (κ * R i / 2))
        (ball (centers j) (κ * R j / 2))) ∧
      ∀ i : Fin N, ∀ y ∈ ball (centers i) (κ * R i / 2),
        y ∈ Ω ∧ κ * R i / 2 ≤ boundaryDistance Ω y ∧
          r / 6 < dist y x ∧ κ * R i / 4 ≤ dist y x ∧ dist y x ≤ 2 * R i := by
  intro r R
  let a : ℝ := 16 / κ
  have ha : 1 ≤ a := (le_div_iff₀ hκ).2 (by linarith only [hκ₁])
  have hr : 0 < r := boundaryDistance_pos hΩ hExt hx
  have hR (i : Fin N) : 0 < R i := mul_pos (pow_pos (zero_lt_one.trans_le ha) _) hr
  have hRρ (i : Fin N) : R i ≤ ρ :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ha (Nat.succ_le_of_lt i.isLt))
      hr.le).trans hScale
  have haκ : κ * a = 16 := by dsimp only [a]; field_simp
  have hLower (i : Fin N) : 16 * r ≤ κ * R i := by
    have hn : 1 ≤ a ^ i.val := one_le_pow₀ ha
    change 16 * r ≤ κ * (a ^ (i.val + 1) * r)
    rw [pow_succ]
    calc
      _ ≤ 16 * r * a ^ i.val := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hn (by positivity : 0 ≤ 16 * r)
      _ = _ := by linear_combination -(r * a ^ i.val) * haκ
  obtain ⟨z, hz, hzDist⟩ := exists_nearest_frontier hx hExt
  choose c hc using fun i : Fin N => hCork z hz (R i) (hR i) (hRρ i)
  have hPoints (i : Fin N) (y : Space d) (hy : y ∈ ball (c i) (κ * R i / 2)) :
      y ∈ Ω ∧ κ * R i / 2 ≤ boundaryDistance Ω y ∧
        r / 6 < dist y x ∧ κ * R i / 4 ≤ dist y x ∧ dist y x ≤ 2 * R i := by
    have hRad : 0 < κ * R i := mul_pos hκ (hR i)
    have hInside : y ∈ Ω ∩ ball z (R i) :=
      hc i (ball_subset_ball (by linarith only [hRad]) hy)
    have hDepth : κ * R i / 2 ≤ boundaryDistance Ω y := by
      apply (le_infDist hExt).mpr
      intro v hv
      by_contra! hClose
      have hDist : dist v y < κ * R i / 2 := by rwa [dist_comm]
      have hDistC := mem_ball.mp hy
      apply hv
      apply (hc i ?_).1
      exact mem_ball.mpr ((dist_triangle v y (c i)).trans_lt (by linarith only [hDist, hDistC]))
    have hStep : boundaryDistance Ω y ≤ r + dist y x := boundaryDistance_le_add_dist Ω y x
    have hTri := dist_triangle y z x
    have hzX : dist z x = r := by rw [dist_comm]; exact hzDist.symm
    have hyZ := mem_ball.mp hInside.2
    have hrR : r ≤ R i := by
      have hK := mul_le_mul_of_nonneg_right hκ₁ (hR i).le
      linarith only [hK, hLower i, hr]
    rw [hzX] at hTri
    exact ⟨hInside.1, hDepth, by linarith only [hStep, hLower i, hDepth, hr],
      by linarith only [hStep, hLower i, hDepth, hr], by linarith only [hTri, hyZ, hrR]⟩
  refine ⟨c, ?_, hPoints⟩
  have hDisjoint {i j : Fin N} (hij : i < j) :
      Disjoint (ball (c i) (κ * R i / 2)) (ball (c j) (κ * R j / 2)) := by
    apply Set.disjoint_left.mpr
    intro y hiy hjy
    have hMono : a * R i ≤ R j := by
      change a * (a ^ (i.val + 1) * r) ≤ a ^ (j.val + 1) * r
      rw [← mul_assoc, ← pow_succ']
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ha (Nat.succ_le_succ hij)) hr.le
    have hLarge := mul_le_mul_of_nonneg_left hMono hκ.le
    rw [← mul_assoc, haκ] at hLarge
    have hiBound := (hPoints i y hiy).2.2.2.2
    have hjBound := (hPoints j y hjy).2.2.2.1
    linarith only [hLarge, hiBound, hjBound, hR i]
  intro i j hij
  rcases lt_or_gt_of_ne hij with h | h
  · exact hDisjoint h
  · exact (hDisjoint h).symm

end MathLeanDirichletHeatKernelBounds.Internal
