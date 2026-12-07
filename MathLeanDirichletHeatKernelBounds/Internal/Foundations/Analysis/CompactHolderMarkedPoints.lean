/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.CompactHolderSubsequence

import Mathlib.Order.Filter.AtTopBot.Tendsto
import Mathlib.Topology.Constructions
import Mathlib.Topology.Sequences
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.UniformSpace.UniformApproximation

/-! Compactness for a uniformly Hölder-bounded sequence with a fixed zero and
a moving marked point. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open Set Filter
open scoped Topology

/-- Uniform absolute and Hölder bounds on a compact set give a uniformly
convergent subsequence. If a compact set of marked points carries value one
and the sequence vanishes at a fixed point, one further subsequence preserves
both values in the limit. -/
theorem exists_uniformly_convergent_subsequence_with_marked_values
    {d : ℕ} (K : Set (Space d)) (hK : IsCompact K)
    {β : ℝ} (hβ : 0 < β) (u : ℕ → Space d → ℝ) (C : ℝ)
    (hbound : ∀ n, ∀ x ∈ K, |u n x| ≤ C)
    (hholder : ∀ n, ∀ x ∈ K, ∀ y ∈ K,
      |u n x - u n y| ≤ C * ‖x - y‖ ^ β)
    (S : Set (Space d)) (hS : IsCompact S) (hSK : S ⊆ K)
    (zeta : ℕ → Space d) (hzeta : ∀ n, zeta n ∈ S)
    (x0 : Space d) (hx0 : x0 ∈ K)
    (hzero : ∀ n, u n x0 = 0)
    (hone : ∀ n, u n (zeta n) = 1) :
    ∃ (v : C(K, ℝ)) (zetaInf : Space d) (hzetaInf : zetaInf ∈ S)
      (sigma : ℕ → ℕ),
      StrictMono sigma ∧
      TendstoUniformly (fun n (x : K) => u (sigma n) x) v atTop ∧
      Tendsto (fun n => zeta (sigma n)) atTop (𝓝 zetaInf) ∧
      v ⟨x0, hx0⟩ = 0 ∧
      v ⟨zetaInf, hSK hzetaInf⟩ = 1 := by
  obtain ⟨v, sigma0, hStrict0, hUniform0⟩ :=
    exists_uniformly_convergent_subsequence_on_compact_of_holder_bounds
      K hK hβ u C hbound hholder
  obtain ⟨zetaInf, hzetaInf, tau, hTau,
      hzetaTau⟩ :=
    hS.tendsto_subseq (x := fun n => zeta (sigma0 n))
      (fun n => hzeta (sigma0 n))
  let sigma : ℕ → ℕ := fun n => sigma0 (tau n)
  have hStrict : StrictMono sigma := by
    intro i j hij
    exact hStrict0 (hTau hij)
  have hzetaLimit : Tendsto (fun n => zeta (sigma n)) atTop (𝓝 zetaInf) := by
    simpa only [sigma, Function.comp_def] using hzetaTau
  have hUniform :
      TendstoUniformly (fun n (x : K) => u (sigma n) x) v atTop := by
    intro V hV
    exact hTau.tendsto_atTop.eventually (hUniform0 V hV)
  have hzetaSubtype :
      Tendsto (fun n : ℕ => (⟨zeta (sigma n), hSK (hzeta (sigma n))⟩ : K))
        atTop (𝓝 (⟨zetaInf, hSK hzetaInf⟩ : K)) := by
    apply tendsto_subtype_rng.mpr
    exact hzetaLimit
  have hMovingValue :
      Tendsto (fun n : ℕ => u (sigma n) (zeta (sigma n))) atTop
        (𝓝 (v ⟨zetaInf, hSK hzetaInf⟩)) := by
    exact hUniform.tendsto_comp v.continuous.continuousAt hzetaSubtype
  have hOneValue :
      Tendsto (fun n : ℕ => u (sigma n) (zeta (sigma n))) atTop (𝓝 (1 : ℝ)) := by
    simpa only [hone] using
      (tendsto_const_nhds :
        Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 (1 : ℝ)))
  have hMarked : v ⟨zetaInf, hSK hzetaInf⟩ = 1 := by
    exact (tendsto_nhds_unique hOneValue hMovingValue).symm
  have hFixedValue := hUniform.tendsto_at (⟨x0, hx0⟩ : K)
  have hZeroValue : Tendsto (fun n : ℕ => u (sigma n) x0) atTop (𝓝 (0 : ℝ)) := by
    simpa only [hzero] using
      (tendsto_const_nhds :
        Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 (0 : ℝ)))
  have hFixed : v ⟨x0, hx0⟩ = 0 := by
    exact (tendsto_nhds_unique hZeroValue hFixedValue).symm
  exact ⟨v, zetaInf, hzetaInf, sigma, hStrict, hUniform, hzetaLimit, hFixed, hMarked⟩

end MathLeanDirichletHeatKernelBounds.Internal
