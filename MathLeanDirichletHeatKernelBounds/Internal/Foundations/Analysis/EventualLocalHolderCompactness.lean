/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Interface.Definitions
public import Mathlib.Topology.UniformSpace.Ascoli
public import Mathlib.Topology.MetricSpace.Equicontinuity
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Mathlib.Topology.Sequences
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.UniformSpace.CompleteSeparated
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
Arzelà–Ascoli extraction from eventual local Hölder bounds.

The analytic extraction at Ros-Oton 2024, lines 1490–1539, only needs regularity
on each fixed ball eventually. The original functions may be discontinuous
outside their growing regularity domains. This file proves only that analytic
extraction, with the bounds as inputs; it proves no PDE regularity assertion.

-/

public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open Set Filter Metric
open scoped Topology

variable {d : ℕ}

/-- Eventual local absolute and Hölder bounds give one subsequence converging
locally uniformly, and uniformly on every compact set, to a continuous function.
Neither global continuity of the sequence members nor a global bound is assumed.
The radius-dependent constants and thresholds are chosen inside the proof. -/
theorem exists_locally_uniformly_convergent_subsequence_of_eventual_local_holder_bounds
    {β : ℝ} (hβ : 0 < β) (u : ℕ → Space d → ℝ)
    (hbound : ∀ R : ℝ, 0 < R → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop,
      (∀ x ∈ closedBall (0 : Space d) R, |u n x| ≤ C) ∧
      (∀ x ∈ closedBall (0 : Space d) R,
        ∀ y ∈ closedBall (0 : Space d) R,
          |u n x - u n y| ≤ C * ‖x - y‖ ^ β)) :
    ∃ uInf : Space d → ℝ, Continuous uInf ∧
      ∃ σ : ℕ → ℕ, StrictMono σ ∧
        TendstoLocallyUniformly (fun n => u (σ n)) uInf atTop ∧
        ∀ K : Set (Space d), IsCompact K →
          TendstoUniformlyOn (fun n => u (σ n)) uInf atTop K := by
  classical
  let B : ℕ → Set (Space d) := fun m => closedBall 0 ((m : ℝ) + 1)
  have hB : ∀ m, IsCompact (B m) := fun m => isCompact_closedBall _ _
  let : ∀ m, CompactSpace (B m) := fun m => isCompact_iff_compactSpace.mp (hB m)
  obtain ⟨C, hC, hbounds⟩ := show ∃ C : ℕ → ℝ, (∀ m, 0 ≤ C m) ∧
      ∀ m, ∀ᶠ n : ℕ in atTop,
        (∀ x ∈ B m, |u n x| ≤ C m) ∧
        (∀ x ∈ B m, ∀ y ∈ B m,
          |u n x - u n y| ≤ C m * ‖x - y‖ ^ β) by
    have h := fun m : ℕ => hbound ((m : ℝ) + 1) (by positivity)
    choose C hC h using h
    exact ⟨C, hC, h⟩
  choose N hN using fun m => eventually_atTop.mp (hbounds m)
  -- Each coordinate is a genuine continuous function on its own compact ball.
  -- Replacing its finite prefix does not change that coordinate's eventual tail.
  let w : ∀ m : ℕ, ℕ → B m → ℝ := fun m n x =>
    if N m ≤ n then u n x else 0
  have hwabs : ∀ m n (x : B m), |w m n x| ≤ C m := by
    intro m n x
    by_cases hn : N m ≤ n
    · simpa only [w, ite_eq_left hn] using (hN m n hn).1 x x.property
    · simpa only [w, ite_eq_right hn, abs_zero] using hC m
  have hwholder : ∀ m n (x y : B m),
      |w m n x - w m n y| ≤ C m * ‖(x : Space d) - y‖ ^ β := by
    intro m n x y
    by_cases hn : N m ≤ n
    · simpa only [w, ite_eq_left hn] using
        (hN m n hn).2 x x.property y y.property
    · simpa only [w, ite_eq_right hn, sub_self, abs_zero] using
        mul_nonneg (hC m) (Real.rpow_nonneg (norm_nonneg _) _)
  have heq : ∀ m, Equicontinuous (w m) := by
    intro m x
    have hc : Continuous (fun y : B m => (x : Space d) - y) :=
      continuous_const.sub continuous_subtypeVal
    have hn : Tendsto (fun y : B m => ‖(x : Space d) - y‖) (𝓝 x) (𝓝 0) := by
      simpa only [sub_self, norm_zero] using hc.norm.tendsto x
    have hmod : Tendsto (fun y : B m => C m * ‖(x : Space d) - y‖ ^ β)
        (𝓝 x) (𝓝 0) := by
      simpa only [mul_zero] using
        ((tendsto_const_nhds : Tendsto (fun _ : B m => C m) (𝓝 x) (𝓝 (C m))).mul
          (hn.rpow_const_nhds_zero hβ))
    apply equicontinuousAt_of_continuity_modulus _ hmod (w m)
    exact Eventually.of_forall fun y n => by
      simpa only [Real.dist_eq] using hwholder m n x y
  let W : ∀ m : ℕ, ℕ → C(B m, ℝ) := fun m n =>
    ⟨w m n, (heq m).continuous n⟩
  have hcompact : ∀ m, IsCompact (closure (range (W m))) := by
    intro m
    let : T2Space (UniformOnFun (B m) ℝ {K : Set (B m) | IsCompact K}) :=
      UniformOnFun.t2Space_of_covering (by
        apply eq_univ_iff_forall.mpr
        intro x
        exact mem_sUnion_of_mem (mem_singleton x) isCompact_singleton)
    apply ArzelaAscoli.isCompact_closure_of_isClosedEmbedding
      (F := fun f : C(B m, ℝ) => (f : B m → ℝ))
      (𝔖 := {K : Set (B m) | IsCompact K})
      (fun _ hK => hK)
      ContinuousMap.isUniformEmbedding_toUniformOnFunIsCompact.isClosedEmbedding
    · intro K _hK
      have h := ((heq m).equicontinuousOn K).comp
        (fun f : range (W m) => f.property.choose)
      have hrep : (fun f : range (W m) => (f.val : B m → ℝ)) =
          w m ∘ (fun f : range (W m) => f.property.choose) := by
        funext f x
        exact (congrArg (fun g : C(B m, ℝ) => g x)
          f.property.choose_spec).symm
      change EquicontinuousOn (fun f : range (W m) => (f.val : B m → ℝ)) K
      rw [hrep]
      exact h
    · intro K _hK x _hxK
      refine ⟨Icc (-C m) (C m), isCompact_Icc, ?_⟩
      intro f hf
      obtain ⟨n, rfl⟩ := hf
      exact abs_le.mp (hwabs m n x)
  -- Countability of the exhaustion provides sequential compactness of this
  -- product. The single extraction happens here, before choosing any compact K.
  let P : ℕ → ∀ m : ℕ, C(B m, ℝ) := fun n m => W m n
  have hpcompact : IsCompact {v : ∀ m : ℕ, C(B m, ℝ) |
      ∀ m, v m ∈ closure (range (W m))} :=
    isCompact_pi_infinite hcompact
  obtain ⟨v, _hv, σ, hσ, hconv⟩ := hpcompact.tendsto_subseq (x := P)
    (fun n m => subset_closure (mem_range_self n))
  have hcoord : ∀ m, TendstoUniformly
      (fun n (x : B m) => w m (σ n) x) (v m) atTop := by
    intro m
    have hm : Tendsto (fun n => W m (σ n)) atTop (𝓝 (v m)) :=
      ((continuous_apply m).tendsto v).comp hconv
    exact tendstoUniformlyOn_univ.mp
      (ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp hm
        univ isCompact_univ)
  have htail : ∀ m, ∀ᶠ n : ℕ in atTop, N m ≤ σ n := fun m =>
    hσ.tendsto_atTop.eventually (eventually_ge_atTop (N m))
  have hpointBall : ∀ m (x : B m),
      Tendsto (fun n => u (σ n) x) atTop (𝓝 (v m x)) := by
    intro m x
    apply ((hcoord m).tendsto_at x).congr'
    filter_upwards [htail m] with n hn
    exact ite_eq_left hn
  have hpoint : ∀ x : Space d, ∃ a : ℝ,
      Tendsto (fun n => u (σ n) x) atTop (𝓝 a) := by
    intro x
    obtain ⟨m, hm⟩ := exists_nat_gt ‖x‖
    have hx : x ∈ B m := by
      change dist x 0 ≤ (m : ℝ) + 1
      rw [dist_zero_right]
      exact hm.le.trans (le_add_of_nonneg_right zero_le_one)
    exact ⟨v m ⟨x, hx⟩, hpointBall m ⟨x, hx⟩⟩
  choose uInf huInf using hpoint
  have hmatch : ∀ m (x : B m), v m x = uInf x := by
    intro m x
    exact tendsto_nhds_unique (hpointBall m x) (huInf x)
  have hball : ∀ m, TendstoUniformlyOn (fun n => u (σ n)) uInf atTop (B m) := by
    intro m V hV
    filter_upwards [hcoord m V hV, htail m] with n hn hnN x hx
    have h := hn ⟨x, hx⟩
    rw [hmatch m ⟨x, hx⟩] at h
    simpa only [w, ite_eq_left hnN] using h
  have hcontinuous : Continuous uInf := by
    rw [continuous_iff_continuousAt]
    intro x
    obtain ⟨m, hm⟩ := exists_nat_gt ‖x‖
    have hx : x ∈ ball (0 : Space d) ((m : ℝ) + 1) := by
      rw [mem_ball, dist_zero_right]
      exact hm.trans (lt_add_one _)
    have hc : ContinuousOn uInf (B m) := by
      apply continuousOn_iff_continuous_domRestrict.mpr
      have he : (B m).domRestrict uInf = (v m : B m → ℝ) := by
        funext y
        exact (hmatch m y).symm
      rw [he]
      exact (v m).continuous
    exact hc.continuousAt (closedBall_mem_nhds_of_mem hx)
  have hcompactConv : ∀ K : Set (Space d), IsCompact K →
      TendstoUniformlyOn (fun n => u (σ n)) uInf atTop K := by
    intro K hK
    obtain ⟨R, hKR⟩ := hK.isBounded.subset_closedBall (0 : Space d)
    obtain ⟨m, hm⟩ := exists_nat_gt R
    apply (hball m).mono
    exact hKR.trans (closedBall_subset_closedBall
      (hm.le.trans (le_add_of_nonneg_right zero_le_one)))
  exact ⟨uInf, hcontinuous, σ, hσ,
    tendstoLocallyUniformly_iff_forall_isCompact.mpr hcompactConv, hcompactConv⟩

end MathLeanDirichletHeatKernelBounds.Internal
