/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.WeightedTailTightnessConvergence
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
import Mathlib.Analysis.Normed.Group.Bounded

/-! From local uniform convergence and actual far-tail tightness to convergence
in the literal weighted-tail norm. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

namespace MathLeanDirichletHeatKernelBounds.Internal

/-- A continuous locally uniform limit and uniformly vanishing exterior tails
produce strong weighted convergence. Eventual local bounds and almost-everywhere
pointwise convergence are proved here, rather than supplied as extra premises.
The terms of the sequence need only be almost-everywhere measurable. -/
theorem weightedTailNorm_tendsto_zero_of_locally_uniform_tendsto_of_vanishing_tails
    {d : ℕ} (s : ℝ) (hs : 0 ≤ s)
    (u : ℕ → Space d → ℝ) (v : Space d → ℝ)
    (hu : ∀ n, AEMeasurable (u n) (volume : Measure (Space d)))
    (hv : Continuous v)
    (hconv : TendstoLocallyUniformly u v atTop)
    (htail : ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧
      ∀ᶠ n : ℕ in atTop,
        weightedTailNorm s ((ball (0 : Space d) R)ᶜ.indicator (u n)) ≤
          ENNReal.ofReal ε) :
    Tendsto (fun n => weightedTailNorm s (fun x => u n x - v x)) atTop (𝓝 0) := by
  apply weightedTailNorm_tendsto_zero_of_ae_tendsto_of_eventual_local_bound_of_vanishing_tails
    s hs u v hu hv.aemeasurable
  · exact ae_of_all _ (fun x =>
      (hconv.tendstoLocallyUniformlyOn (s := univ)).tendsto_at (mem_univ x))
  · intro R _hR
    obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Space d) R).exists_bound_of_continuousOn
      hv.continuousOn
    refine ⟨max C 0 + 1, by positivity, ?_⟩
    have huc : TendstoUniformlyOn u v atTop (closedBall (0 : Space d) R) :=
      (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact
        (isCompact_closedBall (0 : Space d) R)).mp hconv.tendstoLocallyUniformlyOn
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp huc 1 zero_lt_one] with n hn
    filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with x hx
    have hxc : x ∈ closedBall (0 : Space d) R := ball_subset_closedBall hx
    calc
      |u n x| = |v x + (u n x - v x)| := congrArg abs (by ring)
      _ ≤ |v x| + |u n x - v x| := abs_add_le _ _
      _ ≤ C + 1 := add_le_add
        (by simpa only [Real.norm_eq_abs] using hC x hxc)
        (by simpa only [Real.dist_eq, abs_sub_comm] using (hn x hxc).le)
      _ ≤ max C 0 + 1 := add_le_add (le_max_left _ _) le_rfl
  · exact htail

end MathLeanDirichletHeatKernelBounds.Internal
