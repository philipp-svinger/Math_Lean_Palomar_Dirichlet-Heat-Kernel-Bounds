/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.EventualLocalHolderCompactness

/-! Arzelà--Ascoli on one compact spatial set. This is the bounded-domain
extraction used in the normalized one-phase blow-up argument. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open Set Filter Metric
open scoped Topology

/-- Uniform absolute and Hölder bounds on one compact set produce an actual
uniformly convergent subsequence on that set, without global regularity inputs. -/
theorem exists_uniformly_convergent_subsequence_on_compact_of_holder_bounds
    {d : ℕ} (K : Set (Space d)) (hK : IsCompact K)
    {β : ℝ} (hβ : 0 < β) (u : ℕ → Space d → ℝ) (C : ℝ)
    (hbound : ∀ n, ∀ x ∈ K, |u n x| ≤ C)
    (hholder : ∀ n, ∀ x ∈ K, ∀ y ∈ K,
      |u n x - u n y| ≤ C * ‖x - y‖ ^ β) :
    ∃ v : C(K, ℝ), ∃ σ : ℕ → ℕ, StrictMono σ ∧
      TendstoUniformly (fun n (x : K) => u (σ n) x) v atTop := by
  classical
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let w : ℕ → K → ℝ := fun n x => u n x
  have heq : Equicontinuous w := by
    intro x
    have hc : Continuous (fun y : K => (x : Space d)-y) :=
      continuous_const.sub continuous_subtypeVal
    have hn : Tendsto (fun y : K => ‖(x : Space d)-y‖) (𝓝 x) (𝓝 0) := by
      simpa only [sub_self, norm_zero] using hc.norm.tendsto x
    have hmod : Tendsto (fun y : K => C*‖(x : Space d)-y‖^β)
        (𝓝 x) (𝓝 0) := by
      simpa only [mul_zero] using
        ((tendsto_const_nhds : Tendsto (fun _ : K => C) (𝓝 x) (𝓝 C)).mul
          (hn.rpow_const_nhds_zero hβ))
    apply equicontinuousAt_of_continuity_modulus _ hmod w
    exact Eventually.of_forall fun y n => by
      simpa only [Real.dist_eq] using hholder n x x.property y y.property
  let W : ℕ → C(K, ℝ) := fun n => ⟨w n, heq.continuous n⟩
  have hcompact : IsCompact (closure (range W)) := by
    let : T2Space (UniformOnFun K ℝ {A : Set K | IsCompact A}) :=
      UniformOnFun.t2Space_of_covering (by
        apply eq_univ_iff_forall.mpr
        intro x
        exact mem_sUnion_of_mem (mem_singleton x) isCompact_singleton)
    apply ArzelaAscoli.isCompact_closure_of_isClosedEmbedding
      (F := fun f : C(K, ℝ) => (f : K → ℝ))
      (𝔖 := {A : Set K | IsCompact A})
      (fun _ hA => hA)
      ContinuousMap.isUniformEmbedding_toUniformOnFunIsCompact.isClosedEmbedding
    · intro A _hA
      have h := (heq.equicontinuousOn A).comp
        (fun f : range W => f.property.choose)
      have hrep : (fun f : range W => (f.val : K → ℝ)) =
          w ∘ (fun f : range W => f.property.choose) := by
        funext f x
        exact (congrArg (fun g : C(K, ℝ) => g x) f.property.choose_spec).symm
      change EquicontinuousOn (fun f : range W => (f.val : K → ℝ)) A
      rw [hrep]
      exact h
    · intro A _hA x _hx
      refine ⟨Icc (-C) C, isCompact_Icc, ?_⟩
      intro f hf
      obtain ⟨n, rfl⟩ := hf
      exact abs_le.mp (hbound n x x.property)
  obtain ⟨v, _hv, σ, hσ, hconv⟩ :=
    hcompact.tendsto_subseq (x := W) (fun n => subset_closure (mem_range_self n))
  refine ⟨v, σ, hσ, ?_⟩
  exact tendstoUniformlyOn_univ.mp
    (ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp hconv
      univ isCompact_univ)

end MathLeanDirichletHeatKernelBounds.Internal
