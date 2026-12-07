/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.WeakL2OrderBounds
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Hilbert.WeakCompactness
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.Tactic.NormNum

/-! Weak sequential compactness for uniformly order-bounded real `L²` sequences. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace MathLeanDirichletHeatKernelBounds.Internal

local instance instFactOneLETwo : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance instFactTwoNeTop : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩

/-- An order-bounded sequence in real `L²` has a weakly convergent subsequence whose limit
retains the same almost-everywhere scalar bounds.

The norm budget used for Hilbert weak compactness is derived from the actual `L²` constant
function with value `upper`. -/
theorem boundedL2_weak_subsequence
    {α : Type*} [MeasurableSpace α] [MeasurableSpace.CountablyGenerated α]
    (μ : Measure α) [IsFiniteMeasure μ]
    (lower upper : ℝ) (hlower : 0 ≤ lower) (hlowerupper : lower ≤ upper)
    (u : ℕ → Lp ℝ 2 μ)
    (hpoint : ∀ n, ∀ᵐ x ∂μ, lower ≤ u n x ∧ u n x ≤ upper) :
    ∃ v : Lp ℝ 2 μ, ∃ σ : ℕ → ℕ, StrictMono σ ∧
      (∀ᵐ x ∂μ, lower ≤ v x ∧ v x ≤ upper) ∧
      ∀ ℓ : Lp ℝ 2 μ →L[ℝ] ℝ,
        Tendsto (fun n => ℓ (u (σ n))) atTop (𝓝 (ℓ v)) := by
  let lowerMem : MemLp (fun _ : α => lower) (2 : ℝ≥0∞) μ := memLp_const lower
  let upperMem : MemLp (fun _ : α => upper) (2 : ℝ≥0∞) μ := memLp_const upper
  let lowerLp : Lp ℝ 2 μ := lowerMem.toLp (fun _ : α => lower)
  let upperLp : Lp ℝ 2 μ := upperMem.toLp (fun _ : α => upper)
  have lowerLp_rep : (lowerLp : α → ℝ) =ᵐ[μ] (fun _ : α => lower) := by
    exact MemLp.coeFn_toLp lowerMem
  have upperLp_rep : (upperLp : α → ℝ) =ᵐ[μ] (fun _ : α => upper) := by
    exact MemLp.coeFn_toLp upperMem
  have hupper_nonneg : 0 ≤ upper := hlower.trans hlowerupper
  have hnorm : ∀ n, ‖u n‖ ≤ ‖upperLp‖ := by
    intro n
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [hpoint n, upperLp_rep] with x hx hupper_rep
    calc
      ‖u n x‖ = u n x := Real.norm_of_nonneg (hlower.trans hx.1)
      _ ≤ upper := hx.2
      _ = ‖upperLp x‖ := by rw [hupper_rep, Real.norm_of_nonneg hupper_nonneg]
  have : SFinite μ := inferInstance
  have : IsSeparable μ := inferInstance
  have : SecondCountableTopology (Lp ℝ 2 μ) := inferInstance
  obtain ⟨v, _, σ, hσ, hweak⟩ :=
    Variational.hilbert_weak_subsequence u ‖upperLp‖ hnorm
  have hLpBounds : ∀ n, lowerLp ≤ u n ∧ u n ≤ upperLp := by
    intro n
    constructor
    · apply (Lp.coeFn_le lowerLp (u n)).mp
      filter_upwards [lowerLp_rep, hpoint n] with x hl hx
      rw [hl]
      exact hx.1
    · apply (Lp.coeFn_le (u n) upperLp).mp
      filter_upwards [hpoint n, upperLp_rep] with x hx hu
      rw [hu]
      exact hx.2
  obtain ⟨hLower, hUpper⟩ :=
    weakLimit_ae_order_bounds μ lowerLp upperLp (fun n => u (σ n)) v hweak
      (fun n => hLpBounds (σ n))
  have hLowerReal : ∀ᵐ x ∂μ, lower ≤ v x := by
    filter_upwards [hLower, lowerLp_rep] with x hx hl
    rw [hl] at hx
    exact hx
  have hUpperReal : ∀ᵐ x ∂μ, v x ≤ upper := by
    filter_upwards [hUpper, upperLp_rep] with x hx hu
    rw [hu] at hx
    exact hx
  have hpointLimit : ∀ᵐ x ∂μ, lower ≤ v x ∧ v x ≤ upper := by
    filter_upwards [hLowerReal, hUpperReal] with x hl hu
    exact ⟨hl, hu⟩
  exact ⟨v, σ, hσ, hpointLimit, hweak⟩

private theorem innerSL_toLp_eq_testIntegral
    {α : Type*} [MeasurableSpace α] {μ : Measure α} {g : α → ℝ}
    (hg : MemLp g 2 μ) {f : Lp ℝ 2 μ} :
    (innerSL ℝ (hg.toLp g)) f = ∫ x, inner ℝ (g x) (f x) ∂μ := by
  have hg_rep : (hg.toLp g : α → ℝ) =ᵐ[μ] g := MemLp.coeFn_toLp hg
  rw [innerSL_apply_apply, MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hg_rep] with x hx
  rw [hx]

/-- Weak `L²` convergence gives convergence of the actual integrals against every real `L²`
test function. The theorem also records integrability of each test pairing and of the limit
pairing, so the displayed integrals are genuine finite integrals. -/
theorem weakL2_testIntegral_convergence
    {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {u : ℕ → Lp ℝ 2 μ} {v : Lp ℝ 2 μ}
    (hweak : ∀ ℓ : Lp ℝ 2 μ →L[ℝ] ℝ,
      Tendsto (fun n => ℓ (u n)) atTop (𝓝 (ℓ v)))
    (g : α → ℝ) (hg : MemLp g 2 μ) :
    (∀ n, Integrable (fun x => inner ℝ (g x) (u n x)) μ) ∧
      Integrable (fun x => inner ℝ (g x) (v x)) μ ∧
      Tendsto (fun n => ∫ x, inner ℝ (g x) (u n x) ∂μ) atTop
        (𝓝 (∫ x, inner ℝ (g x) (v x) ∂μ)) := by
  have htestRep : (hg.toLp g : α → ℝ) =ᵐ[μ] g := MemLp.coeFn_toLp hg
  have hpairIntegrable (f : Lp ℝ 2 μ) :
      Integrable (fun x => inner ℝ (g x) (f x)) μ := by
    have hpairAE : (fun x => inner ℝ (g x) (f x)) =ᵐ[μ]
        (fun x => inner ℝ ((hg.toLp g : α → ℝ) x) (f x)) := by
      filter_upwards [htestRep] with x hx
      rw [← hx]
    exact (integrable_congr hpairAE).2 (MeasureTheory.L2.integrable_inner (hg.toLp g) f)
  refine ⟨fun n => hpairIntegrable (u n), hpairIntegrable v, ?_⟩
  simpa only [innerSL_toLp_eq_testIntegral (hg := hg)] using hweak (innerSL ℝ (hg.toLp g))

end MathLeanDirichletHeatKernelBounds.Internal
