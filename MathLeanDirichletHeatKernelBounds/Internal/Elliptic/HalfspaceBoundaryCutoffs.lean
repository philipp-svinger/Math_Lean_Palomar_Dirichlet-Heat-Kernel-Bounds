/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Basic
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Smooth cutoffs for a comparison in the flat half-ball. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Metric Set
open scoped ContDiff

/-- A radial cutoff vanishes near the evaluation region and covers the
artificial lateral boundary of the comparison ball. -/
theorem exists_smooth_halfspace_lateral_cutoff (d : ℕ) :
    ∃ ζ : Space d → ℝ, ContDiff ℝ ∞ ζ ∧ HasCompactSupport ζ ∧
      (∀ x, 0 ≤ ζ x ∧ ζ x ≤ 1) ∧
      (∀ x ∈ closedBall (0 : Space d) (1 / 8), ζ x = 0) ∧
      (∀ x ∈ closedBall (0 : Space d) (3 / 4), x ∉ ball (0 : Space d) (1 / 4) → ζ x = 1) := by
  let a : ContDiffBump (0 : Space d) := ⟨3 / 4, 1, by norm_num, by norm_num⟩
  let b : ContDiffBump (0 : Space d) := ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩
  let ζ (x : Space d) : ℝ := a x * (1 - b x)
  have hζ : ContDiff ℝ ∞ ζ := a.contDiff.mul (contDiff_const.sub b.contDiff)
  have hcomp : HasCompactSupport ζ := a.hasCompactSupport.mul_right (f' := fun x => 1 - b x)
  refine ⟨ζ, hζ, hcomp, ?_, ?_, ?_⟩
  · intro x
    have ha₀ : 0 ≤ a x := a.nonneg
    have ha₁ : a x ≤ 1 := a.le_one
    have hb₀ : 0 ≤ b x := b.nonneg
    have hb₁ : b x ≤ 1 := b.le_one
    exact ⟨mul_nonneg ha₀ (sub_nonneg.mpr hb₁),
      (mul_le_of_le_one_right ha₀ (by linarith)).trans ha₁⟩
  · intro x hx
    dsimp only [ζ]
    rw [b.one_of_mem_closedBall hx, sub_self, mul_zero]
  · intro x hxa hxb
    have hb₀ : b x = 0 := by
      by_contra hb₀
      have hbS : x ∈ Function.support b := hb₀
      rw [b.support_eq] at hbS
      exact hxb hbS
    dsimp only [ζ]
    rw [a.one_of_mem_closedBall hxa, hb₀, sub_zero, mul_one]

/-- A fixed-size bump centered in the positive half-space is separated from
the test ball and from the flat boundary. -/
theorem exists_smooth_halfspace_positive_bump {d : ℕ} (ν : Space d) (hν : ‖ν‖ = 1) :
    ∃ η : Space d → ℝ, ContDiff ℝ ∞ η ∧ HasCompactSupport η ∧
      (∀ x, 0 ≤ η x ∧ η x ≤ 1) ∧
      (∀ x ∈ ball ((1 / 2 : ℝ) • ν) (1 / 16), η x = 1) ∧
      (∀ x ∈ ball (0 : Space d) (1 / 4), η x = 0) ∧
      (∀ x, η x ≠ 0 → (1 / 4 : ℝ) ≤ inner ℝ x ν) := by
  let c : Space d := (1 / 2 : ℝ) • ν
  let b : ContDiffBump c := ⟨1 / 16, 3 / 32, by norm_num, by norm_num⟩
  have hc : ‖c‖ = 1 / 2 := by simp [c, norm_smul, hν]
  have hSupport : Function.support b ⊆ ball c (1 / 8) := by
    rw [b.support_eq]
    exact ball_subset_ball (by norm_num [b])
  refine ⟨b, b.contDiff, b.hasCompactSupport, fun _ => ⟨b.nonneg, b.le_one⟩,
    (fun _ hx => b.one_of_mem_closedBall (ball_subset_closedBall hx)), ?_, ?_⟩
  · intro x hx
    by_contra hne
    have hxnorm : ‖x‖ < 1 / 4 := by simpa only [mem_ball, dist_zero_right] using hx
    have hxc : dist x c < 1 / 8 := (hSupport hne : x ∈ ball c (1 / 8))
    have h := dist_triangle c x (0 : Space d)
    rw [dist_zero_right, dist_zero_right, hc, dist_comm c x] at h
    linarith only [h, hxnorm, hxc]
  · intro x hne
    have hxc : ‖x - c‖ < 1 / 8 := by
      simpa only [mem_ball, dist_eq_norm] using (hSupport hne : x ∈ ball c (1 / 8))
    have hproj : |inner ℝ (x - c) ν| ≤ ‖x - c‖ := by
      simpa only [hν, mul_one] using abs_real_inner_le_norm (x - c) ν
    have hci : inner ℝ c ν = 1 / 2 := by
      simp [c, real_inner_smul_left, hν]
    rw [inner_sub_left, hci] at hproj
    linarith only [(neg_le_abs (inner ℝ x ν - 1 / 2)).trans hproj, hxc]

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic
