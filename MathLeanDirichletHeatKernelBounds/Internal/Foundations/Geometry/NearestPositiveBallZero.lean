/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Interface.Definitions
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! A nearby positive point has a genuine nearest zero and a positive tangent
ball, using only continuity on the original closed interior ball. -/

@[expose] public section
noncomputable section
namespace MathLeanDirichletHeatKernelBounds.Internal
open Metric Set

/-- Local compactness constructs the nearest zero; no global closedness of the
raw zero set or limiting free-boundary assertion is needed. -/
theorem exists_nearest_zero_positive_ball
    {d : ℕ} (_hd : 0 < d) (u : Space d → ℝ)
    (hu : ContinuousOn u (closedBall (0 : Space d) 1))
    (hnonneg : ∀ x, 0 ≤ u x) (hzero : u 0 = 0)
    (x : Space d) (hx : x ∈ ball 0 (1 / 8 : ℝ)) (hxpos : 0 < u x) :
    ∃ y : Space d, u y = 0 ∧ 0 < dist x y ∧ dist x y ≤ ‖x‖ ∧
      ‖y‖ ≤ 2 * ‖x‖ ∧ ball x (dist x y) ⊆ ball 0 (1 / 4 : ℝ) ∧
      (∀ q ∈ ball x (dist x y), 0 < u q) ∧
      y ∈ frontier {q | 0 < u q} ∧
      ∀ q ∈ closedBall (0 : Space d) (1 / 4 : ℝ), u q = 0 →
        dist x y ≤ dist x q := by
  let U : Set (Space d) := closedBall 0 (1 / 4 : ℝ)
  let Z : Set (Space d) := U ∩ {q | u q = 0}
  have hUc : IsCompact U := isCompact_closedBall _ _
  let : CompactSpace U := (isCompact_iff_compactSpace (s := U)).mp hUc
  have hUsub : U ⊆ closedBall (0 : Space d) 1 :=
    closedBall_subset_closedBall (by norm_num)
  have huc : Continuous (U.domRestrict u) := (hu.mono hUsub).domRestrict
  have hZsub : IsClosed {q : U | u q = 0} := isClosed_singleton.preimage huc
  have hZeq : Z = (Subtype.val : U → Space d) '' {q : U | u q = 0} := by
    ext q
    constructor
    · rintro ⟨hq, hqzero⟩
      exact ⟨⟨q, hq⟩, hqzero, rfl⟩
    · rintro ⟨q, hqzero, rfl⟩
      exact ⟨q.property, hqzero⟩
  have hZc : IsCompact Z := by
    rw [hZeq]
    exact hZsub.isCompact.image continuous_subtypeVal
  have hzeroZ : (0 : Space d) ∈ Z := by
    refine ⟨?_, hzero⟩
    change (0 : Space d) ∈ closedBall 0 (1 / 4 : ℝ)
    simp
  obtain ⟨y, hyZ, hnearest⟩ := hZc.exists_infDist_eq_dist ⟨0, hzeroZ⟩ x
  have hyzero : u y = 0 := hyZ.2
  have hdist : 0 < dist x y := by
    apply dist_pos.mpr
    intro hxy
    have heq := congrArg u hxy
    linarith
  have hsmall : dist x y ≤ ‖x‖ := by
    rw [← hnearest]
    simpa only [dist_zero_right] using (infDist_le_dist_of_mem hzeroZ : infDist x Z ≤ dist x 0)
  have hxnorm : ‖x‖ < (1 / 8 : ℝ) := by simpa only [mem_ball, dist_zero_right] using hx
  have hynorm : ‖y‖ ≤ 2 * ‖x‖ := by
    have htri := dist_triangle y x (0 : Space d)
    rw [dist_zero_right, dist_zero_right, dist_comm y x] at htri
    linarith
  have hball : ball x (dist x y) ⊆ ball 0 (1 / 4 : ℝ) := by
    intro q hq
    have hqx : dist q x < dist x y := hq
    have htri := dist_triangle q x (0 : Space d)
    apply mem_ball.mpr
    rw [dist_zero_right] at htri ⊢
    rw [dist_zero_right] at htri
    linarith
  have hmin (q : Space d) (hq : q ∈ closedBall 0 (1 / 4 : ℝ)) (hqzero : u q = 0) :
      dist x y ≤ dist x q := by
    rw [← hnearest]
    exact infDist_le_dist_of_mem (show q ∈ Z from ⟨hq, hqzero⟩)
  have hpositive : ∀ q ∈ ball x (dist x y), 0 < u q := by
    intro q hq
    have hqzero : u q ≠ 0 := by
      intro hz
      have hm := hmin q (ball_subset_closedBall (hball hq)) hz
      have hqx : dist q x < dist x y := hq
      rw [dist_comm q x] at hqx
      linarith
    exact lt_of_le_of_ne (hnonneg q) hqzero.symm
  have hyclosure : y ∈ closure (ball x (dist x y)) := by
    rw [closure_ball x hdist.ne']
    exact mem_closedBall.mpr (by rw [dist_comm])
  have hyfrontier : y ∈ frontier {q | 0 < u q} := by
    refine ⟨closure_mono (fun q hq => hpositive q hq) hyclosure, ?_⟩
    intro hint
    have hp : y ∈ {q | 0 < u q} := interior_subset hint
    change 0 < u y at hp
    linarith
  exact ⟨y, hyzero, hdist, hsmall, hynorm, hball, hpositive, hyfrontier, hmin⟩

end MathLeanDirichletHeatKernelBounds.Internal
