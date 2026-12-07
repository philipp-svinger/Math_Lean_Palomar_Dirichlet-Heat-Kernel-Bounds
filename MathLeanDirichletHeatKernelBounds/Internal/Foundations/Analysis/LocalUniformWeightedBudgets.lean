/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.Tails
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.Topology.MetricSpace.UniformConvergence
import Mathlib.Tactic.Ring

/-! Eventual local L² and global weighted-tail budgets from actual convergence. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

/-- A continuous locally uniform limit and strong weighted convergence produce
finite eventual budgets. The tail budget is chosen before the ball radius.
No finite local norm is required for the discarded initial terms. -/
theorem exists_eventual_local_l2_and_weighted_tail_budgets
    {d : ℕ} (s : ℝ) (u : ℕ → Space d → ℝ) (v : Space d → ℝ)
    (hu : ∀ n, AEMeasurable (u n) (volume : Measure (Space d)))
    (hv : Continuous v) (hvtail : weightedTailNorm s v < ⊤)
    (hlocal : TendstoLocallyUniformly u v atTop)
    (hweighted : Tendsto (fun n => weightedTailNorm s (fun x => u n x - v x))
      atTop (𝓝 0)) :
    ∃ T : ℝ≥0∞, T < ⊤ ∧ ∀ R : ℝ, ∃ L : ℝ≥0∞, L < ⊤ ∧
      ∀ᶠ n : ℕ in atTop,
        eLpNorm (u n) 2 ((volume : Measure (Space d)).restrict (ball 0 R)) ≤ L ∧
          weightedTailNorm s (u n) ≤ T := by
  let T : ℝ≥0∞ := 1 + weightedTailNorm s v
  have hT : T < ⊤ := ENNReal.add_lt_top.mpr ⟨by simp, hvtail⟩
  have htail : ∀ᶠ n : ℕ in atTop, weightedTailNorm s (u n) ≤ T := by
    filter_upwards [hweighted.eventually (gt_mem_nhds (by simp : (0 : ℝ≥0∞) < 1))]
      with n hn
    have h := weightedTailNorm_add_le_ae s ((hu n).sub hv.aemeasurable) hv.aemeasurable
    have heq : (fun x => (u n x - v x) + v x) = u n := by
      funext x
      exact sub_add_cancel _ _
    change weightedTailNorm s (fun x => (u n x - v x) + v x) ≤
      weightedTailNorm s (fun x => u n x - v x) + weightedTailNorm s v at h
    rw [heq] at h
    exact h.trans (add_le_add hn.le le_rfl)
  refine ⟨T, hT, ?_⟩
  intro R
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Space d) R).exists_bound_of_continuousOn
    hv.continuousOn
  let A : ℝ := max C 0 + 1
  let L : ℝ≥0∞ := eLpNorm (fun _ : Space d => A) 2
    ((volume : Measure (Space d)).restrict (ball 0 R))
  let : IsFiniteMeasure ((volume : Measure (Space d)).restrict (ball 0 R)) :=
    isFiniteMeasure_restrict.mpr measure_ball_ne_top
  have hL : L < ⊤ := by
    exact (memLp_const A).eLpNorm_lt_top
  refine ⟨L, hL, ?_⟩
  have hcompact : TendstoUniformlyOn u v atTop (closedBall (0 : Space d) R) :=
    (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact
      (isCompact_closedBall (0 : Space d) R)).mp hlocal.tendstoLocallyUniformlyOn
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hcompact 1 zero_lt_one, htail]
    with n hn htn
  refine ⟨?_, htn⟩
  apply eLpNorm_mono_ae_real ((hu n).restrict.aestronglyMeasurable)
  filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with x hx
  have hxc : x ∈ closedBall (0 : Space d) R := ball_subset_closedBall hx
  have hdiff : |u n x - v x| < 1 := by
    simpa only [Real.dist_eq, abs_sub_comm] using hn x hxc
  have hvbound : |v x| ≤ C := by simpa only [Real.norm_eq_abs] using hC x hxc
  calc
    ‖u n x‖ = |v x + (u n x - v x)| := by
      rw [Real.norm_eq_abs]
      congr 1
      ring
    _ ≤ |v x| + |u n x - v x| := abs_add_le _ _
    _ ≤ C + 1 := add_le_add hvbound hdiff.le
    _ ≤ A := add_le_add (le_max_left C 0) le_rfl

end MathLeanDirichletHeatKernelBounds.Internal
