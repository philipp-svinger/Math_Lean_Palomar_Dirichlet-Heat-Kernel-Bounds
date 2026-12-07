/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.HolderTools
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.Linarith

/-! Transfer locally uniform ancient convergence to a closed unit cylinder
using the uniform parabolic Hölder control on a larger open cap. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open Filter Metric Set
open scoped ENNReal Topology

private theorem parabolic_closed_extension_with_pair_bound
    {d : ℕ} {s β C : ℝ} (hs : 0 < s) (hβ : 0 < β) (hC : 0 ≤ C)
    (U : Set (SpaceTime d)) (u : SpaceTime d → ℝ)
    (hu : parabolicHolderNorm s β U u ≤ ENNReal.ofReal C) :
    ∃ v : SpaceTime d → ℝ, ContinuousOn v (closure U) ∧ EqOn v u U ∧
      ∀ z ∈ closure U, ∀ w ∈ closure U,
        |v z - v w| ≤ C * (|z.1 - w.1| ^ (β / (2 * s)) + ‖z.2 - w.2‖ ^ β) := by
  have hfin : parabolicHolderNorm s β U u < ∞ := hu.trans_lt ENNReal.ofReal_lt_top
  obtain ⟨v, hv, hEq, _, hPair, _⟩ :=
    parabolicHolder_extend_closure_pointwise s β hs hβ U u hfin.ne
  have hS : parabolicHolderSeminorm s β U u ≤ parabolicHolderNorm s β U u := by
    rw [parabolicHolderNorm_eq_sup_add_seminorm]
    exact le_add_left le_rfl
  have hSC : (parabolicHolderSeminorm s β U u).toReal ≤ C := by
    simpa only [ENNReal.toReal_ofReal hC] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top (hS.trans hu)
  refine ⟨v, hv, hEq, fun z hz w hw => (hPair z hz w hw).trans ?_⟩
  exact mul_le_mul_of_nonneg_right hSC (by positivity)

/-- Uniform parabolic Hölder norms on a larger cap give convergence on the
closed unit cap, including terminal time. The extensions agree with the
original functions on the larger open cap for all sufficiently large
indices and for the limit. -/
theorem parabolic_tendstoUniformlyOn_closed_unit_of_local
    {d : ℕ} {s β C : ℝ} (hs : 0 < s) (hβ : 0 < β) (hC : 0 ≤ C)
    (f : ℕ → SpaceTime d → ℝ) (v : SpaceTime d → ℝ)
    (hLocal : TendstoLocallyUniformlyOn f v atTop (Iio (0 : ℝ) ×ˢ (univ : Set (Space d))))
    (hNorm : ∀ᶠ n in atTop, parabolicHolderNorm s β
      (Ioo (-2 : ℝ) 0 ×ˢ ball (0 : Space d) 2) (f n) ≤ ENNReal.ofReal C) :
    let U := Ioo (-2 : ℝ) 0 ×ˢ ball (0 : Space d) 2
    let K := Icc (-1 : ℝ) 0 ×ˢ closedBall (0 : Space d) 1
    ∃ F : ℕ → SpaceTime d → ℝ, ∃ V : SpaceTime d → ℝ,
      (∀ n, ContinuousOn (F n) K) ∧ ContinuousOn V K ∧
      (∀ᶠ n in atTop, EqOn (F n) (f n) U) ∧ EqOn V v U ∧
      TendstoUniformlyOn F V atTop K := by
  classical
  intro U K
  have hU : U ⊆ Iio (0 : ℝ) ×ˢ (univ : Set (Space d)) :=
    fun _ hz => ⟨hz.1.2, mem_univ _⟩
  have hK : K ⊆ closure U := by
    change Icc (-1 : ℝ) 0 ×ˢ closedBall (0 : Space d) 1 ⊆
      closure (Ioo (-2 : ℝ) 0 ×ˢ ball (0 : Space d) 2)
    rw [closure_prod_eq, closure_Ioo (by norm_num : (-2 : ℝ) ≠ 0)]
    intro z hz
    exact ⟨⟨by linarith only [hz.1.1], hz.1.2⟩,
      subset_closure (closedBall_subset_ball (by norm_num : (1 : ℝ) < 2) hz.2)⟩
  have hFinite {n : ℕ} (hn : parabolicHolderNorm s β U (f n) ≤ ENNReal.ofReal C) :
      parabolicHolderNorm s β U (f n) ≠ ∞ := (hn.trans_lt ENNReal.ofReal_lt_top).ne
  have hReal {n : ℕ} (hn : parabolicHolderNorm s β U (f n) ≤ ENNReal.ofReal C) :
      (parabolicHolderNorm s β U (f n)).toReal ≤ C := by
    simpa only [ENNReal.toReal_ofReal hC] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hn
  have hvBound (z : SpaceTime d) (hz : z ∈ U) : |v z| ≤ C := by
    have ht := (hLocal.tendsto_at (hU hz)).abs
    apply le_of_tendsto ht
    filter_upwards [hNorm] with n hn
    exact ((parabolicHolder_pointwise_of_finite s β U (f n) (hFinite hn)).1 z hz).trans
      (hReal hn)
  have hvPair (z : SpaceTime d) (hz : z ∈ U) (w : SpaceTime d) (hw : w ∈ U) :
      |v z - v w| ≤ C * (|z.1 - w.1| ^ (β / (2 * s)) + ‖z.2 - w.2‖ ^ β) := by
    have ht := ((hLocal.tendsto_at (hU hz)).sub (hLocal.tendsto_at (hU hw))).abs
    apply le_of_tendsto ht
    filter_upwards [hNorm] with n hn
    exact (parabolicHolder_difference_of_finite s β hs hβ U (f n) (hFinite hn) hz hw).trans
      (mul_le_mul_of_nonneg_right (hReal hn) (by positivity))
  have hvNorm : parabolicHolderNorm s β U v ≤ ENNReal.ofReal (C + C) := by
    rw [ENNReal.ofReal_add hC hC]
    exact parabolicHolderNorm_le_of_pointwise_bounds s β U v C C hvBound hvPair
  obtain ⟨V, hVcont, hVeq, hVpair⟩ := parabolic_closed_extension_with_pair_bound
    hs hβ (add_nonneg hC hC) U v hvNorm
  let Good (n : ℕ) := parabolicHolderNorm s β U (f n) ≤ ENNReal.ofReal C
  have hExt (n : ℕ) (hn : Good n) := parabolic_closed_extension_with_pair_bound
    hs hβ hC U (f n) hn
  let F (n : ℕ) := if hn : Good n then Classical.choose (hExt n hn) else fun _ => (0 : ℝ)
  have hF (n : ℕ) (hn : Good n) := Classical.choose_spec (hExt n hn)
  have hFSelect (n : ℕ) (hn : Good n) : F n = Classical.choose (hExt n hn) :=
    dite_eq_left hn
  have hFeq : ∀ᶠ n in atTop, EqOn (F n) (f n) U := by
    filter_upwards [hNorm] with n hn
    have hnGood : Good n := hn
    rw [hFSelect n hnGood]
    exact (hF n hnGood).2.1
  refine ⟨F, V, ?_, hVcont.mono hK, hFeq, hVeq, ?_⟩
  · intro n
    by_cases hn : Good n
    · rw [hFSelect n hn]
      exact (hF n hn).1.mono hK
    · change ContinuousOn (if h : Good n then Classical.choose (hExt n h) else fun _ => 0) K
      rw [dite_eq_right hn]
      exact continuousOn_const
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  let α := β / (2 * s)
  have hα : 0 < α := div_pos hβ (by positivity)
  have hCont : ContinuousAt (fun x : ℝ => (C + C) * x ^ α) 0 :=
    continuousAt_const.mul (Real.continuousAt_rpow_const 0 α (Or.inr hα.le))
  obtain ⟨η, hη, hSmall⟩ := Metric.continuousAt_iff.mp hCont (ε / 3) (by positivity)
  let δ := min (η / 2) ((1 : ℝ) / 2)
  have hδ : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδη : δ < η := (min_le_left _ _).trans_lt (by linarith only [hη])
  have hδ₁ : δ ≤ 1 := (min_le_right _ _).trans (by norm_num)
  let Kδ := Icc (-1 : ℝ) (-δ) ×ˢ closedBall (0 : Space d) 1
  have hδK : Kδ ⊆ K := fun _ hz =>
    ⟨⟨hz.1.1, hz.1.2.trans (neg_nonpos.mpr hδ.le)⟩, hz.2⟩
  have hδU : Kδ ⊆ U := by
    intro z hz
    exact ⟨⟨by linarith only [hz.1.1], hz.1.2.trans_lt (neg_neg_of_pos hδ)⟩,
      closedBall_subset_ball (by norm_num : (1 : ℝ) < 2) hz.2⟩
  have hCompact : IsCompact Kδ := isCompact_Icc.prod (isCompact_closedBall _ _)
  have hUniform := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hCompact).mp
    (hLocal.mono (hδU.trans hU))
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hUniform (ε / 3) (by positivity), hNorm]
    with n hn hnNorm
  intro z hz
  have hnGood : Good n := hnNorm
  let w : SpaceTime d := (min z.1 (-δ), z.2)
  have hw₁ : min z.1 (-δ) ∈ Icc (-1 : ℝ) (-δ) :=
    ⟨le_min hz.1.1 (by linarith only [hδ₁]), min_le_right _ _⟩
  have hw : w ∈ Kδ := ⟨hw₁, hz.2⟩
  have hzTime : |z.1 - w.1| < η := by
    change |z.1 - min z.1 (-δ)| < η
    rw [abs_of_nonneg (sub_nonneg.mpr (min_le_left _ _))]
    by_cases ht : z.1 ≤ -δ
    · rw [min_eq_left ht, sub_self]
      exact hη
    · rw [min_eq_right (le_of_not_ge ht)]
      linarith only [hz.1.2, hδη]
  have hGap : (C + C) * |z.1 - w.1| ^ α < ε / 3 := by
    have harg : dist |z.1 - w.1| 0 < η := by
      rwa [Real.dist_eq, sub_zero, abs_abs]
    have h := hSmall harg
    change dist ((C + C) * |z.1 - w.1| ^ α) ((C + C) * (0 : ℝ) ^ α) < _ at h
    rw [Real.zero_rpow hα.ne', mul_zero, Real.dist_eq, sub_zero,
      abs_of_nonneg (by positivity)] at h
    exact h
  have hVT := hVpair z (hK hz) w (hK (hδK hw))
  have hFT := (hF n hnGood).2.2 w (hK (hδK hw)) z (hK hz)
  have hSpace : w.2 = z.2 := rfl
  rw [hSpace, sub_self, norm_zero, Real.zero_rpow hβ.ne', add_zero] at hVT hFT
  rw [abs_sub_comm w.1 z.1] at hFT
  have hVz : dist (V z) (V w) < ε / 3 := (Real.dist_eq _ _).le.trans_lt (hVT.trans_lt hGap)
  have hFn : dist (F n w) (F n z) < ε / 3 := by
    have hLe : C * |z.1 - w.1| ^ α ≤ (C + C) * |z.1 - w.1| ^ α :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hC) (by positivity)
    rw [hFSelect n hnGood, Real.dist_eq]
    exact (hFT.trans hLe).trans_lt hGap
  have hMiddle : dist (V w) (F n w) < ε / 3 := by
    rw [hVeq (hδU hw), hFSelect n hnGood, (hF n hnGood).2.1 (hδU hw)]
    exact hn w hw
  exact (dist_triangle4 (V z) (V w) (F n w) (F n z)).trans_lt
    (by linarith only [hVz, hMiddle, hFn])

end MathLeanDirichletHeatKernelBounds.Internal
