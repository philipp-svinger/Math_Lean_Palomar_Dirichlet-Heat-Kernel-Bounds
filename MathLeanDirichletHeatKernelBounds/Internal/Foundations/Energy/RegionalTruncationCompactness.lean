/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.EnergyCompactness
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.BoundedTruncationWeightedTailConvergence
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable

/-! Subsequence extraction for bounded, strictly interior ball truncations.

The regional Rellich theorem is applied before truncation. Its L² subsequence
has a further almost-everywhere convergent subsequence on the closed ball.
Only then do we truncate to the open ball and apply bounded weighted-tail
convergence. In particular, no global Sobolev membership of an indicator
truncation is asserted or used.
-/

@[expose] public section

open Filter MeasureTheory Metric
open scoped ENNReal Topology

namespace MathLeanDirichletHeatKernelBounds.Internal

attribute [local instance] Measure.Subtype.measureSpace

/-- Actual AE and weighted-tail compactness of uniformly bounded ball
truncations, from uniform regional L² and fractional-energy bounds on a
strictly larger ball. The original functions need no global L² hypothesis. -/
theorem regional_bounded_truncation_exists_ae_weightedTailNorm_subsequence
    {d : ℕ} {s : ℝ} (hd : 0 < d) (hs : 0 < s) (hs1 : s < 1)
    (x₀ : Space d) (R : ℝ) (hR : 0 < R)
    (r : ℝ) (hr : 0 < r) (hrR : r < 2 * R)
    (vn : ℕ → Space d → ℝ)
    (hvn : ∀ n, MemLocalEnergy s (ball x₀ (2 * R))
      (ball x₀ (2 * R)) (vn n))
    (B E : ℝ) (hB : ∀ n, ‖(hvn n).2.1.toLp (vn n)‖ ≤ B)
    (hE : ∀ n, (fractionalEnergy s (ball x₀ (2 * R))
      (ball x₀ (2 * R)) (vn n)).toReal ≤ E)
    (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ n, ∀ᵐ x ∂((volume : Measure (Space d)).restrict (ball x₀ r)),
      |vn n x| ≤ C) :
    ∃ v : Space d → ℝ,
      AEMeasurable v (volume : Measure (Space d)) ∧
      (∀ᵐ x ∂((volume : Measure (Space d)).restrict (ball x₀ r)ᶜ), v x = 0) ∧
      weightedTailNorm s v < ⊤ ∧
      ∃ σ : ℕ → ℕ, StrictMono σ ∧
        (∀ᵐ x ∂(volume : Measure (Space d)),
          Tendsto (fun n => (ball x₀ r).indicator (vn (σ n)) x)
            atTop (𝓝 (v x))) ∧
        Tendsto (fun n => weightedTailNorm s
          (fun x => (ball x₀ r).indicator (vn (σ n)) x - v x))
          atTop (𝓝 0) := by
  classical
  have hball : MeasurableSet (ball x₀ r) := isOpen_ball.measurableSet
  have hclosed : MeasurableSet (closedBall x₀ r) := isClosed_closedBall.measurableSet
  have hsmall : ball x₀ r ⊆ ball x₀ (2 * R) := by
    intro x hx
    exact mem_ball.mpr ((mem_ball.mp hx).trans hrR)
  have htruncMeas (n : ℕ) :
      AEMeasurable ((ball x₀ r).indicator (vn n))
        (volume : Measure (Space d)) := by
    apply (aemeasurable_indicator_iff hball).2
    exact (hvn n).1.mono_measure (Measure.restrict_mono_set volume hsmall)
  obtain ⟨z, τ, hτ, hL2, hrep⟩ := regional_exists_L2_subsequence_strict
    hd hs hs1 x₀ R hR r hr hrR vn hvn B E hB hE
  obtain ⟨κ, hκ, hae⟩ :=
    (tendstoInMeasure_of_tendsto_Lp hL2).exists_seq_tendsto_ae
  let σ : ℕ → ℕ := τ ∘ κ
  have hσ : StrictMono σ := hτ.comp hκ
  -- This is an ordinary extension of the actual L² representative, not a
  -- new semantic definition. Its measurability is proved below from limits.
  let w : Space d → ℝ := fun x =>
    if hx : x ∈ closedBall x₀ r then z ⟨x, hx⟩ else 0
  let v : Space d → ℝ := (ball x₀ r).indicator w
  have hrepAll : ∀ᵐ y : closedBall x₀ r ∂volume, ∀ n,
      (regionalOriginalL2 x₀ R r hrR (vn (τ n)) (hvn (τ n)) :
        closedBall x₀ r → ℝ) y = vn (τ n) y :=
    ae_all_iff.mpr hrep
  have hsubtype : ∀ᵐ y : closedBall x₀ r ∂volume,
      Tendsto (fun n => vn (σ n) y) atTop (𝓝 (z y)) := by
    filter_upwards [hae, hrepAll] with y hy hyr
    have heq : (fun n => vn (σ n) y) =
        (fun n => (regionalOriginalL2 x₀ R r hrR
          (vn (τ (κ n))) (hvn (τ (κ n))) : closedBall x₀ r → ℝ) y) := by
      funext n
      exact (hyr (κ n)).symm
    rw [heq]
    exact hy
  have hclosedConv :
      ∀ᵐ x ∂((volume : Measure (Space d)).restrict (closedBall x₀ r)),
        Tendsto (fun n => vn (σ n) x) atTop (𝓝 (w x)) := by
    apply (ae_restrict_iff_subtype hclosed).2
    filter_upwards [hsubtype] with y hy
    simpa only [w, dite_eq_left y.property] using hy
  have hballConv :
      ∀ᵐ x ∂((volume : Measure (Space d)).restrict (ball x₀ r)),
        Tendsto (fun n => vn (σ n) x) atTop (𝓝 (v x)) := by
    have hlocal :
        ∀ᵐ x ∂((volume : Measure (Space d)).restrict (ball x₀ r)),
          Tendsto (fun n => vn (σ n) x) atTop (𝓝 (w x)) :=
      hclosedConv.filter_mono
        (ae_mono (Measure.restrict_mono_set volume ball_subset_closedBall))
    filter_upwards [hlocal, ae_restrict_mem hball] with x hx hxr
    simpa only [v, Set.indicator_of_mem hxr] using hx
  have hglobalConv : ∀ᵐ x ∂(volume : Measure (Space d)),
      Tendsto (fun n => (ball x₀ r).indicator (vn (σ n)) x)
        atTop (𝓝 (v x)) := by
    have hambient := (ae_restrict_iff' hball).mp hballConv
    filter_upwards [hambient] with x hx
    by_cases hxr : x ∈ ball x₀ r
    · simpa only [Set.indicator_of_mem hxr] using hx hxr
    · simpa only [v, Set.indicator_of_notMem hxr] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
  have hvMeas : AEMeasurable v (volume : Measure (Space d)) :=
    aemeasurable_of_tendsto_metrizable_ae atTop
      (fun n => htruncMeas (σ n)) hglobalConv
  have hindicator : (ball x₀ r).indicator v = v := by
    funext x
    by_cases hx : x ∈ ball x₀ r
    · exact Set.indicator_of_mem hx v
    · simp only [Set.indicator_of_notMem hx, v]
  have htail := bounded_truncation_weightedTailNorm_tendsto s hs.le x₀ r C hC
    (fun n => vn (σ n)) v hvMeas (fun n => hbound (σ n)) hballConv
  have hvFinite : weightedTailNorm s v < ⊤ := by
    simpa only [hindicator] using htail.2.1
  have hvZero :
      ∀ᵐ x ∂((volume : Measure (Space d)).restrict (ball x₀ r)ᶜ), v x = 0 := by
    filter_upwards [ae_restrict_mem hball.compl] with x hx
    exact Set.indicator_of_notMem hx w
  refine ⟨v, hvMeas, hvZero, hvFinite, σ, hσ, hglobalConv, ?_⟩
  simpa only [hindicator] using htail.2.2.2

end MathLeanDirichletHeatKernelBounds.Internal
