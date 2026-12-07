/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.BoundedL2WeakCompactness
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.EvenBoundedRepresentative
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.Tactic.NormNum

/-! Weak compactness for even, order-bounded real `L²` sequences, together with an everywhere
even bounded measurable representative of the weak limit. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace MathLeanDirichletHeatKernelBounds.Internal

local instance instFactOneLETwoEvenWeak : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

/-- Weak limits preserve the fixed-point set of a continuous linear endomorphism. -/
theorem weakLimit_fixedPoint
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : ℕ → E} {v : E} (T : E →L[ℝ] E)
    (hweak : ∀ ℓ : E →L[ℝ] ℝ,
      Tendsto (fun n => ℓ (u n)) atTop (𝓝 (ℓ v)))
    (hfixed : ∀ n, T (u n) = u n) : T v = v := by
  have hconvex : Convex ℝ {x : E | T x = x} := by
    intro f hf g hg r s _hr _hs hrs
    change T f = f at hf
    change T g = g at hg
    change T (r • f + s • g) = r • f + s • g
    simp only [map_add, map_smul, hf, hg]
  have hclosed : IsClosed {x : E | T x = x} :=
    isClosed_eq T.continuous continuous_id
  have hv : v ∈ {x : E | T x = x} :=
    weakLimit_mem_of_forall_mem hconvex hclosed hweak (fun n => hfixed n)
  change T v = v at hv
  exact hv

/-- An even sequence bounded in a fixed nonnegative interval has a weakly convergent subsequence
whose limit admits an everywhere even bounded measurable representative. The weak convergence is
against every continuous real linear functional on `L²`. -/
theorem exists_even_bounded_weak_subsequence
    {α : Type*} [MeasurableSpace α] [MeasurableSpace.CountablyGenerated α]
    [AddGroup α] [MeasurableNeg α]
    (μ : Measure α) [IsFiniteMeasure μ]
    (hneg : MeasurePreserving (fun x : α => -x) μ μ)
    (lower upper : ℝ) (hlower : 0 ≤ lower) (hlowerupper : lower ≤ upper)
    (u : ℕ → Lp ℝ 2 μ)
    (hbound : ∀ n, ∀ᵐ x ∂μ, lower ≤ u n x ∧ u n x ≤ upper)
    (heven : ∀ n, (fun x : α => u n (-x)) =ᵐ[μ] u n) :
    ∃ (v : Lp ℝ 2 μ) (σ : ℕ → ℕ) (ρ : α → ℝ),
      StrictMono σ ∧ Measurable ρ ∧ ρ =ᵐ[μ] v ∧
        (∀ x, ρ (-x) = ρ x) ∧
        (∀ x, lower ≤ ρ x ∧ ρ x ≤ upper) ∧
        ∀ ℓ : Lp ℝ 2 μ →L[ℝ] ℝ,
          Tendsto (fun n => ℓ (u (σ n))) atTop (𝓝 (ℓ v)) := by
  obtain ⟨v, σ, hσ, hvBounds, hweak⟩ :=
    boundedL2_weak_subsequence μ lower upper hlower hlowerupper u hbound
  let reflection : Lp ℝ 2 μ →ₗᵢ[ℝ] Lp ℝ 2 μ :=
    Lp.compMeasurePreservingₗᵢ ℝ (fun x : α => -x) hneg
  have hpull (f : Lp ℝ 2 μ) :
      (reflection f : α → ℝ) =ᵐ[μ] (fun x => f (-x)) := by
    have hcomp := Lp.coeFn_compMeasurePreserving f hneg
    simpa only [reflection, Lp.compMeasurePreservingₗᵢ_apply_coe,
      Lp.compMeasurePreserving_val, Function.comp_def] using hcomp
  have hfixed : ∀ n, reflection (u n) = u n := by
    intro n
    apply Lp.ext
    filter_upwards [hpull (u n), heven n] with x hpullx hevenx
    exact hpullx.trans hevenx
  have hvfixed : reflection.toContinuousLinearMap v = v :=
    weakLimit_fixedPoint (u := fun n => u (σ n)) (v := v)
      reflection.toContinuousLinearMap hweak (fun n => hfixed (σ n))
  have hvEven : (fun x : α => v (-x)) =ᵐ[μ] v := by
    have hvPull := hpull v
    have hvRepEq : (reflection v : α → ℝ) =ᵐ[μ] v := Lp.ext_iff.mp hvfixed
    exact hvPull.symm.trans hvRepEq
  obtain ⟨ρ, hρmeas, hρae, hρeven, hρbound⟩ :=
    exists_even_bounded_measurable_representative μ hneg
      (fun x : α => v x) (Lp.aestronglyMeasurable v)
      lower upper hlowerupper hvBounds hvEven
  exact ⟨v, σ, ρ, hσ, hρmeas, hρae, hρeven, hρbound, hweak⟩

end MathLeanDirichletHeatKernelBounds.Internal
