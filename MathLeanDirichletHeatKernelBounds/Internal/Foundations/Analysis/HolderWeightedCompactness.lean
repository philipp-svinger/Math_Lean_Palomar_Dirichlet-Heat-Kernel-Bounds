/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.EventualLocalHolderCompactness
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.LocallyUniformWeightedTailConvergence
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.BoundedTruncationWeightedTailConvergence
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.LocalEnergyFatou
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.Tails
import Mathlib.Analysis.Normed.Group.Bounded

/-! Actual function subsequence extraction from eventual local Hölder bounds
and vanishing exterior tails. These analytic bounds are still inputs. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

namespace MathLeanDirichletHeatKernelBounds.Internal

/-- A single subsequence converges locally uniformly and in the weighted-tail
norm. The continuous limit's finite weighted norm is produced. No global
continuity or global growth estimate is imposed on the prelimit functions. -/
theorem exists_weighted_locally_uniform_subsequence_of_eventual_holder_bounds
    {d : ℕ} {s β : ℝ} (hs : 0 ≤ s) (hβ : 0 < β)
    (u : ℕ → Space d → ℝ)
    (hu : ∀ n, AEMeasurable (u n) (volume : Measure (Space d)))
    (hbound : ∀ R : ℝ, 0 < R → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop,
      (∀ x ∈ closedBall (0 : Space d) R, |u n x| ≤ C) ∧
      (∀ x ∈ closedBall (0 : Space d) R,
        ∀ y ∈ closedBall (0 : Space d) R,
          |u n x - u n y| ≤ C * ‖x - y‖ ^ β))
    (htail : ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧
      ∀ᶠ n : ℕ in atTop,
        weightedTailNorm s ((ball (0 : Space d) R)ᶜ.indicator (u n)) ≤
          ENNReal.ofReal ε) :
    ∃ v : Space d → ℝ, Continuous v ∧ weightedTailNorm s v < ⊤ ∧
      ∃ σ : ℕ → ℕ, StrictMono σ ∧
        TendstoLocallyUniformly (fun n => u (σ n)) v atTop ∧
        (∀ K : Set (Space d), IsCompact K →
          TendstoUniformlyOn (fun n => u (σ n)) v atTop K) ∧
        Tendsto (fun n => weightedTailNorm s (fun x => u (σ n) x - v x))
          atTop (𝓝 0) := by
  classical
  obtain ⟨v, hv, σ, hσ, hloc, hcompact⟩ :=
    exists_locally_uniformly_convergent_subsequence_of_eventual_local_holder_bounds hβ u hbound
  have htailσ : ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧
      ∀ᶠ n : ℕ in atTop,
        weightedTailNorm s ((ball (0 : Space d) R)ᶜ.indicator (u (σ n))) ≤
          ENNReal.ofReal ε := by
    intro ε hε
    obtain ⟨R, hR, h⟩ := htail ε hε
    exact ⟨R, hR, hσ.tendsto_atTop.eventually h⟩
  have hweighted := weightedTailNorm_tendsto_zero_of_locally_uniform_tendsto_of_vanishing_tails
    s hs (fun n => u (σ n)) v (fun n => hu (σ n)) hv hloc htailσ
  obtain ⟨R, _hR, hfar⟩ := htailσ 1 zero_lt_one
  let B : Set (Space d) := ball 0 R
  have hB : MeasurableSet B := isOpen_ball.measurableSet
  have hpoint (x : Space d) : Tendsto (fun n => u (σ n) x) atTop (𝓝 (v x)) :=
    (hloc.tendstoLocallyUniformlyOn (s := univ)).tendsto_at (mem_univ x)
  have hfarConv : ∀ᵐ x ∂(volume : Measure (Space d)),
      Tendsto (fun n => Bᶜ.indicator (u (σ n)) x) atTop (𝓝 (Bᶜ.indicator v x)) := by
    apply ae_of_all
    intro x
    by_cases hx : x ∈ Bᶜ
    · simpa only [indicator_of_mem hx] using hpoint x
    · simp only [indicator_of_notMem hx]
      exact tendsto_const_nhds
  have hfatou := weightedTailNorm_liminf_le_of_ae s
    (fun n => Bᶜ.indicator (u (σ n))) (Bᶜ.indicator v)
    (fun n => (aemeasurable_indicator_iff hB.compl).2 ((hu (σ n)).restrict)) hfarConv
  have hliminf : liminf (fun n => weightedTailNorm s (Bᶜ.indicator (u (σ n)))) atTop ≤
      ENNReal.ofReal 1 := by
    refine liminf_le_of_le (by isBoundedDefault) ?_
    intro b hb
    obtain ⟨n, hn⟩ := (hb.and hfar).exists
    exact hn.1.trans hn.2
  have hfarFinite : weightedTailNorm s (Bᶜ.indicator v) < ⊤ :=
    (hfatou.trans hliminf).trans_lt ENNReal.ofReal_lt_top
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Space d) R).exists_bound_of_continuousOn
    hv.continuousOn
  have hlocalBound : ∀ n : ℕ, ∀ᵐ x ∂((volume : Measure (Space d)).restrict B),
      |v x| ≤ max C 0 := by
    intro n
    filter_upwards [ae_restrict_mem hB] with x hx
    have hcx : |v x| ≤ C := by
      simpa only [Real.norm_eq_abs] using hC x (ball_subset_closedBall hx)
    exact hcx.trans (le_max_left _ _)
  have hnear := (bounded_truncation_weightedTailNorm_tendsto s hs (0 : Space d) R
    (max C 0) (le_max_right _ _) (fun _ : ℕ => v) v hv.aemeasurable hlocalBound
    (ae_of_all _ fun _ => tendsto_const_nhds)).2.1
  have hsum := weightedTailNorm_add_le_ae s
    ((aemeasurable_indicator_iff hB).2 hv.aemeasurable.restrict)
    ((aemeasurable_indicator_iff hB.compl).2 hv.aemeasurable.restrict)
  have hdecomp : (fun x => B.indicator v x + Bᶜ.indicator v x) = v := by
    funext x
    by_cases hx : x ∈ B <;> simp [hx]
  rw [hdecomp] at hsum
  exact ⟨v, hv, hsum.trans_lt (ENNReal.add_lt_top.mpr ⟨hnear, hfarFinite⟩),
    σ, hσ, hloc, hcompact, hweighted⟩

end MathLeanDirichletHeatKernelBounds.Internal
