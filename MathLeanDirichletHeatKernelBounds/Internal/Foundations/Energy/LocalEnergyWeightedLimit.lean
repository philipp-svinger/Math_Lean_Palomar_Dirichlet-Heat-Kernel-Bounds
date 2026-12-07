/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.LocalEnergyFatou
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.WeightedTailAESubsequence

/-! Local-energy bounds of a strong weighted-tail limit are produced by an
actual almost-everywhere subsequence and Fatou's lemma. -/

@[expose] public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace MathLeanDirichletHeatKernelBounds.Internal

/-- Uniform finite interaction, local-L² and weighted-tail bounds pass to a
strong weighted-tail limit. The almost-everywhere subsequence is constructed
inside the proof; no limit local-energy membership is assumed. -/
theorem memLocalEnergy_of_weightedTailNorm_tendsto_of_uniform_budgets
    {d : ℕ} (s : ℝ) (D U : Set (Space d))
    (un : ℕ → Space d → ℝ) (u : Space d → ℝ)
    (hun : ∀ n, AEMeasurable (un n) volume) (hu : AEMeasurable u volume)
    (hconv : Tendsto (fun n => weightedTailNorm s (fun x => un n x - u x))
      atTop (𝓝 0))
    (B L T : ℝ≥0∞)
    (henergy : ∀ n, fractionalEnergy s D U (un n) ≤ B)
    (hL2 : ∀ n, eLpNorm (un n) 2 ((volume : Measure (Space d)).restrict D) ≤ L)
    (htail : ∀ n, weightedTailNorm s (un n) ≤ T)
    (hB : B < ⊤) (hL : L < ⊤) (hT : T < ⊤) :
    MemLocalEnergy s D U u ∧ fractionalEnergy s D U u ≤ B ∧
      eLpNorm u 2 ((volume : Measure (Space d)).restrict D) ≤ L ∧
      weightedTailNorm s u ≤ T ∧ weightedTailNorm s u < ⊤ := by
  obtain ⟨σ, _, hae⟩ :=
    exists_strictMono_tendsto_ae_of_weightedTailNorm_tendsto_zero s un u hun hu hconv
  exact memLocalEnergy_of_ae_tendsto_of_uniform_budgets s D U
    (fun n => un (σ n)) u (fun n => hun (σ n)) hu hae B L T
    (fun n => henergy (σ n)) (fun n => hL2 (σ n)) (fun n => htail (σ n)) hB hL hT

end MathLeanDirichletHeatKernelBounds.Internal
