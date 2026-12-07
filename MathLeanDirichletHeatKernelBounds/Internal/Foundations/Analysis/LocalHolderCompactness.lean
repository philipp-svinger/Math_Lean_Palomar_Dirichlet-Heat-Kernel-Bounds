/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.EventualLocalHolderCompactness
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
Local Hölder compactness for real-valued functions on Euclidean space.

This is the analytic Arzelà–Ascoli step used at Ros-Oton 2024, lines 1519ff.
The local absolute and Hölder bounds are inputs, not estimates proved here.
The same subsequence works on every compact set. No global bound is required.

-/

public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open Set Filter Metric
open scoped Topology

variable {d : ℕ}

/-- A common positive-power local modulus gives equicontinuity. In particular,
continuity of the individual functions need not be a separate hypothesis. -/
theorem equicontinuous_of_local_holder_bound
    {β : ℝ} (hβ : 0 < β) (u : ℕ → Space d → ℝ)
    (hholder : ∀ R : ℝ, 0 < R → ∃ C : ℝ, 0 ≤ C ∧
      ∀ n : ℕ, ∀ x ∈ closedBall (0 : Space d) R,
        ∀ y ∈ closedBall (0 : Space d) R,
          |u n x - u n y| ≤ C * ‖x - y‖ ^ β) :
    Equicontinuous u := by
  intro x
  obtain ⟨C, _hC, hC⟩ := hholder (‖x‖ + 1) (by positivity)
  have hx : x ∈ closedBall (0 : Space d) (‖x‖ + 1) := by
    simp only [mem_closedBall, dist_zero_right]
    exact le_add_of_nonneg_right zero_le_one
  have hnear : ∀ᶠ y : Space d in 𝓝 x, ‖y‖ < ‖x‖ + 1 :=
    (isOpen_lt continuous_norm continuous_const).mem_nhds (lt_add_one ‖x‖)
  have hn : Tendsto (fun y : Space d => ‖x - y‖) (𝓝 x) (𝓝 0) := by
    have hc : Continuous (fun y : Space d => x - y) :=
      continuous_const.sub continuous_id
    simpa only [sub_self, norm_zero] using hc.norm.tendsto x
  have hmod : Tendsto (fun y : Space d => C * ‖x - y‖ ^ β)
      (𝓝 x) (𝓝 0) := by
    simpa only [mul_zero] using
      ((tendsto_const_nhds :
        Tendsto (fun _ : Space d => C) (𝓝 x) (𝓝 C)).mul
          (hn.rpow_const_nhds_zero hβ))
  apply equicontinuousAt_of_continuity_modulus _ hmod u
  filter_upwards [hnear] with y hy n
  have hy' : y ∈ closedBall (0 : Space d) (‖x‖ + 1) := by
    simpa only [mem_closedBall, dist_zero_right] using hy.le
  simpa only [Real.dist_eq] using hC n x hx y hy'

/-- Local absolute and positive-exponent Hölder bounds produce an actual
locally uniformly convergent subsequence. The single `σ` precedes the
quantifier over compact sets, and the limit is globally continuous.

This theorem supplies no PDE regularity estimate and assumes no compact image,
convergent subsequence, or limit representative. It also applies in dimension zero.
-/
theorem exists_locally_uniformly_convergent_subsequence_of_local_holder_bounds
    {β : ℝ} (hβ : 0 < β) (u : ℕ → Space d → ℝ)
    (hbound : ∀ R : ℝ, 0 < R → ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
      (∀ x ∈ closedBall (0 : Space d) R, |u n x| ≤ C) ∧
      (∀ x ∈ closedBall (0 : Space d) R,
        ∀ y ∈ closedBall (0 : Space d) R,
          |u n x - u n y| ≤ C * ‖x - y‖ ^ β)) :
    ∃ uInf : Space d → ℝ, Continuous uInf ∧
      ∃ σ : ℕ → ℕ, StrictMono σ ∧
        TendstoLocallyUniformly (fun n => u (σ n)) uInf atTop ∧
        ∀ K : Set (Space d), IsCompact K →
          TendstoUniformlyOn (fun n => u (σ n)) uInf atTop K := by
  apply exists_locally_uniformly_convergent_subsequence_of_eventual_local_holder_bounds hβ u
  intro R hR
  obtain ⟨C, hC, h⟩ := hbound R hR
  exact ⟨C, hC, Eventually.of_forall h⟩

end MathLeanDirichletHeatKernelBounds.Internal
