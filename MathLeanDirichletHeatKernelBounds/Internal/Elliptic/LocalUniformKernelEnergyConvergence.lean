/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.WeightedEventualBudgetEnergyConvergence
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.LocalUniformWeightedBudgets
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.BallC1AlphaDomain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Kernel pairing convergence on buffered balls from local uniform convergence,
strong weighted convergence and eventual regional energy bounds. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

/-- A single kernel subsequence works on every buffered ball. The local L² and
tail budgets are derived from convergence; only eventual regional energy on
larger balls remains an explicit assumption on the function sequence. -/
theorem exists_ellipticKernel_locally_uniform_energy_subsequence
    {d : ℕ} {s lower upper : ℝ}
    (hd : 0 < d) (hs : 0 < s) (hs1 : s < 1)
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (Kn : ℕ → Space d → Space d → ℝ≥0∞)
    (hK : ∀ n, IsEllipticKernel s lower upper (fun _ : ℝ => Kn n))
    (htrans : ∀ n, ∀ x y a : Space d, Kn n (x + a) (y + a) = Kn n x y) :
    ∃ (σ : ℕ → ℕ) (Kinf : Space d → Space d → ℝ≥0∞),
      StrictMono σ ∧ IsEllipticKernel s lower upper (fun _ : ℝ => Kinf) ∧
      (∀ x y a : Space d, Kinf (x + a) (y + a) = Kinf x y) ∧
      ∀ (un : ℕ → Space d → ℝ) (u : Space d → ℝ),
        (∀ n, AEMeasurable (un n) volume) → Continuous u →
        weightedTailNorm s u < ⊤ →
        TendstoLocallyUniformly un u atTop →
        Tendsto (fun n => weightedTailNorm s (fun x => un n x - u x)) atTop (𝓝 0) →
        (∀ R : ℝ, 0 < R → ∃ B : ℝ≥0∞, B < ⊤ ∧
          ∀ᶠ n : ℕ in atTop, fractionalEnergy s (ball 0 R) (ball 0 R) (un n) ≤ B) →
        ∀ R : ℝ, 0 < R →
          MemLocalEnergy s (ball 0 R) (ball 0 (2 * R)) u ∧
          ∀ w : Space d → ℝ, MemHs s w →
            (∀ᵐ x ∂(volume : Measure (Space d)).restrict (ball 0 R)ᶜ, w x = 0) →
            Tendsto (fun n => energyForm (fun _ : ℝ => Kn (σ n)) 0 (un (σ n)) w)
              atTop (𝓝 (energyForm (fun _ : ℝ => Kinf) 0 u w)) := by
  obtain ⟨σ, Kinf, hσ, hKinf, htransInf, hpair⟩ :=
    exists_ellipticKernel_weighted_eventual_budget_energy_subsequence
      hd hs hs1 hlower hupper Kn hK htrans
  refine ⟨σ, Kinf, hσ, hKinf, htransInf, ?_⟩
  intro un u hmeasn hcontinuous htail hlocal hweighted hregional R hR
  obtain ⟨T, hT, hlocalBudget⟩ :=
    exists_eventual_local_l2_and_weighted_tail_budgets s un u hmeasn
      hcontinuous htail hlocal hweighted
  obtain ⟨L, hL, hLT⟩ := hlocalBudget R
  obtain ⟨B, hB, hE⟩ := hregional (2 * R) (by linarith)
  have hsmall : ball (0 : Space d) R ⊆ ball 0 (2 * R) :=
    ball_subset_ball (by linarith)
  have hclosure : closure (ball (0 : Space d) R) ⊆ ball 0 (2 * R) := by
    apply (closure_minimal ball_subset_closedBall isClosed_closedBall).trans
    exact closedBall_subset_ball (by linarith)
  have hsep : ∀ x ∈ ball (0 : Space d) R,
      ∀ y ∈ (ball (0 : Space d) (2 * R))ᶜ, R ≤ ‖x - y‖ := by
    intro x hx y hy
    have hxnorm : ‖x‖ < R := by simpa only [mem_ball, dist_zero_right] using hx
    have hynorm : 2 * R ≤ ‖y‖ := by
      simpa only [mem_compl_iff, mem_ball, dist_zero_right, not_lt] using hy
    have hnorm := norm_sub_norm_le y x
    rw [norm_sub_rev] at hnorm
    linarith
  have hbudget : ∀ᶠ n : ℕ in atTop,
      fractionalEnergy s (ball 0 R) (ball 0 (2 * R)) (un n) ≤ B ∧
        eLpNorm (un n) 2 ((volume : Measure (Space d)).restrict (ball 0 R)) ≤ L ∧
        weightedTailNorm s (un n) ≤ T := by
    filter_upwards [hE, hLT] with n hn hln
    exact ⟨(fractionalEnergy_mono s (un n) hsmall Subset.rfl).trans hn, hln⟩
  obtain ⟨hlimit, _, htests⟩ := hpair (1 / 2) (ball 0 R) (ball 0 (2 * R))
    (isC1AlphaDomain_ball hd (1 / 2) (by norm_num) (by norm_num) 0 R hR)
    (by norm_num) isBounded_ball isOpen_ball.measurableSet hclosure R hR hsep
    un u hmeasn hcontinuous.aemeasurable hweighted B L T hB hL hT hbudget
  exact ⟨hlimit, htests⟩

end MathLeanDirichletHeatKernelBounds.Internal
