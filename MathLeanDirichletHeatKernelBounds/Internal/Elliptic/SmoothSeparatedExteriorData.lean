/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! A controlled nonzero datum for the separated elliptic exterior problem. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Metric Set

/-- In every positive dimension, choose a smooth compactly supported radial
exterior datum between zero and one in the annulus `4 < ‖x‖ < 5`.
It equals one on a fixed-radius ball inside that annulus. -/
theorem exists_smooth_separated_exterior_data {d : ℕ} (hd : 0 < d) :
    ∃ (q : Space d) (g : Space d → ℝ), ‖q‖ = 9 / 2 ∧
      ContDiff ℝ (↑(⊤ : ℕ∞)) g ∧ HasCompactSupport g ∧
      tsupport g ⊆ {x | 4 < ‖x‖ ∧ ‖x‖ < 5} ∧
      (∀ x y, ‖x‖ = ‖y‖ → g x = g y) ∧
      (∀ x, 0 ≤ g x ∧ g x ≤ 1) ∧ (∀ x ∈ closedBall q (1 / 4), g x = 1) ∧ g ≠ 0 := by
  let q : Space d := PiLp.single 2 ⟨0, hd⟩ (9 / 2)
  have hq : ‖q‖ = 9 / 2 := by
    dsimp only [q]
    rw [PiLp.norm_single, Real.norm_eq_abs, abs_of_nonneg (by norm_num)]
  let b : ContDiffBump (81 / 4 : ℝ) := ⟨5 / 2, 3, by norm_num, by norm_num⟩
  let g : Space d → ℝ := fun x => b (‖x‖ ^ 2)
  have hg : ContDiff ℝ (↑(⊤ : ℕ∞)) g := b.contDiff.comp (contDiff_norm_sq ℝ)
  have hPre : tsupport g ⊆ (fun x : Space d => ‖x‖ ^ 2) ⁻¹' closedBall (81 / 4 : ℝ) 3 := by
    rw [← b.tsupport_eq]
    exact tsupport_comp_subset_preimage (b : ℝ → ℝ) (continuous_norm.pow 2)
  have hSupport : tsupport g ⊆ {x : Space d | 4 < ‖x‖ ∧ ‖x‖ < 5} := by
    intro x hx
    have hdist : |‖x‖ ^ 2 - 81 / 4| ≤ 3 := by
      simpa only [mem_preimage, mem_closedBall, Real.dist_eq] using hPre hx
    obtain ⟨hl, hu⟩ := abs_le.mp hdist
    constructor
    · by_contra! h
      have hpow := pow_le_pow_left₀ (norm_nonneg x) h 2
      linarith only [hl, hpow]
    · by_contra! h
      have hpow := pow_le_pow_left₀ (by norm_num : 0 ≤ (5 : ℝ)) h 2
      linarith only [hu, hpow]
  have hgCompact : HasCompactSupport g := by
    apply (isCompact_closedBall (0 : Space d) 5).of_isClosed_subset (isClosed_tsupport g)
    intro x hx
    exact mem_closedBall.mpr (by rw [dist_zero_right]; exact (hSupport hx).2.le)
  have hplateau (x : Space d) (hx : x ∈ closedBall q (1 / 4)) : g x = 1 := by
    have hdist : dist x q ≤ 1 / 4 := mem_closedBall.mp hx
    have hlo : 17 / 4 ≤ ‖x‖ := by
      have h := dist_triangle q x (0 : Space d)
      rw [dist_zero_right, dist_zero_right, hq, dist_comm q x] at h
      linarith only [h, hdist]
    have hhi : ‖x‖ ≤ 19 / 4 := by
      have h := dist_triangle x q (0 : Space d)
      rw [dist_zero_right, dist_zero_right, hq] at h
      linarith only [h, hdist]
    have hl := pow_le_pow_left₀ (by norm_num : 0 ≤ (17 / 4 : ℝ)) hlo 2
    have hu := pow_le_pow_left₀ (norm_nonneg x) hhi 2
    apply b.one_of_mem_closedBall
    rw [mem_closedBall, Real.dist_eq, abs_le]
    change -(5 / 2 : ℝ) ≤ ‖x‖ ^ 2 - 81 / 4 ∧ ‖x‖ ^ 2 - 81 / 4 ≤ 5 / 2
    exact ⟨by linarith only [hl], by linarith only [hu]⟩
  refine ⟨q, g, hq, hg, hgCompact, hSupport, fun x y h => by simp only [g, h],
    fun x => ⟨b.nonneg, b.le_one⟩, hplateau, ?_⟩
  intro hz
  have hqOne := hplateau q (mem_closedBall_self (by norm_num))
  have hqZero := congrFun hz q
  exact zero_ne_one (hqZero.symm.trans hqOne)

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic
