/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Interface.Definitions
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-! Euclidean balls are `C^{1,α}` domains. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open Set Metric
open scoped NNReal ENNReal Topology

/-- A Euclidean ball is a `C^{1,α}` domain in the local defining-function
formulation used by the interface. -/
theorem isC1AlphaDomain_ball {d : ℕ} (_hd : 0 < d)
    (α : ℝ) (hα : 0 < α) (hα1 : α ≤ 1)
    (center : Space d) (radius : ℝ) (hradius : 0 < radius) :
    IsC1AlphaDomain α (Metric.ball center radius) := by
  let ρ : Space d → ℝ := fun y ↦ ‖y - center‖ ^ 2 - radius ^ 2
  have hρ : ContDiff ℝ 1 ρ := by
    dsimp [ρ]
    exact ((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)).sub
      contDiff_const
  have hρOn (x : Space d) : ContDiffOn ℝ 1 ρ (ball x 1) :=
    hρ.contDiffOn.mono (subset_univ _)
  have hderiv (x : Space d) :
      fderiv ℝ ρ x = (2 : ℝ) • innerSL ℝ (x - center) := by
    dsimp [ρ]
    rw [fderiv_sub_const]
    have hshift : HasFDerivAt (fun y : Space d ↦ y - center)
        (ContinuousLinearMap.id ℝ (Space d)) x := hasFDerivAt_sub_const center
    simpa [two_smul, two_nsmul] using hshift.norm_sq.fderiv
  have hderivLipschitz : LipschitzOnWith (2 : ℝ≥0)
      (fun x : Space d ↦ fderiv ℝ ρ x) univ := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x _hx y _hy
    rw [hderiv x, hderiv y, dist_eq_norm]
    apply le_of_eq
    calc
      ‖(2 : ℝ) • innerSL ℝ (x - center) -
          (2 : ℝ) • innerSL ℝ (y - center)‖
          = 2 * ‖x - y‖ := by
            rw [← smul_sub, ← map_sub]
            simp only [norm_smul, Real.norm_eq_abs,
              abs_of_pos (by norm_num : (0 : ℝ) < 2), innerSL_apply_norm]
            rw [show (x - center) - (y - center) = x - y by abel]
      _ = (2 : ℝ≥0) * dist x y := by simp [dist_eq_norm]
  have hderivHolderOne : HolderOnWith (2 : ℝ≥0) 1
      (fun x : Space d ↦ fderiv ℝ ρ x) univ := hderivLipschitz.holderOnWith
  have hαNN : α.toNNReal ≤ (1 : ℝ≥0) := by
    apply NNReal.coe_le_coe.mp
    simpa only [Real.coe_toNNReal α hα.le, NNReal.coe_one] using hα1
  have hsign (y : Space d) : y ∈ ball center radius ↔ ρ y < 0 := by
    rw [Metric.mem_ball, dist_eq_norm]
    change ‖y - center‖ < radius ↔ ‖y - center‖ ^ 2 - radius ^ 2 < 0
    rw [sub_lt_zero]
    exact (sq_lt_sq₀ (norm_nonneg _) hradius.le).symm
  refine ⟨isOpen_ball, Metric.isConnected_ball hradius, ?_⟩
  intro x hx
  have hxSphere : x ∈ sphere center radius := frontier_ball_subset_sphere hx
  have hxnorm : ‖x - center‖ = radius := by
    have hdist : dist x center = radius := Metric.mem_sphere.mp hxSphere
    simpa only [dist_eq_norm] using hdist
  have hρx : ρ x = 0 := by
    dsimp [ρ]
    rw [hxnorm]
    ring
  have hderivNonzero : fderiv ℝ ρ x ≠ 0 := by
    intro hz
    have hval := congrArg (fun L : Space d →L[ℝ] ℝ ↦ L (x - center)) hz
    rw [hderiv x] at hval
    have hval' : (2 : ℝ) * ‖x - center‖ ^ 2 = 0 := by
      change (2 : ℝ) * inner ℝ (x - center) (x - center) = 0 at hval
      rw [real_inner_self_eq_norm_sq] at hval
      exact hval
    rw [hxnorm] at hval'
    nlinarith [hradius]
  have hdiam : ∀ y ∈ ball x 1, ∀ z ∈ ball x 1, edist y z ≤ (2 : ℝ≥0) := by
    intro y hy z hz
    rw [edist_le_coe]
    have hy' : nnDist y x < (1 : ℝ≥0) :=
      (dist_lt_coe).mp (Metric.mem_ball.mp hy)
    have hz' : nnDist z x < (1 : ℝ≥0) :=
      (dist_lt_coe).mp (Metric.mem_ball.mp hz)
    calc
      nnDist y z ≤ nnDist y x + nnDist x z := nnDist_triangle y x z
      _ = nnDist y x + nnDist z x := by rw [nnDist_comm x z]
      _ ≤ 1 + 1 := add_le_add hy'.le hz'.le
      _ = 2 := by norm_num
  have hderivHolderα : HolderOnWith
      ((2 : ℝ≥0) * (2 : ℝ≥0) ^ ((1 : ℝ≥0) - α.toNNReal : ℝ))
      α.toNNReal (fun y : Space d ↦ fderiv ℝ ρ y) (ball x 1) := by
    have hlocal := hderivHolderOne.mono (subset_univ (ball x 1))
    exact hlocal.of_le hdiam hαNN
  refine ⟨1, by norm_num, ρ, hρOn x, hρx, hderivNonzero,
    ⟨_, hderivHolderα⟩, ?_⟩
  intro y _hy
  exact hsign y

end MathLeanDirichletHeatKernelBounds.Internal

end
