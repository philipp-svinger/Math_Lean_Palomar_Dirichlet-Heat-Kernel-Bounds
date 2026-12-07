/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.DomainCharts
import Mathlib.Tactic.Linarith

/-! The implicit graph of a single local defining function. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open Metric Set
open scoped Topology NNReal

/-- A regular local defining function gives a tangent-normal chart, with no
connectedness assumption on the set. -/
theorem exists_lipschitzGraphChart_of_local_defining_function
    {d : ℕ} {D : Set (Space d)} (z : Space d) {R : ℝ} (hR : 0 < R)
    (φ : Space d → ℝ) (hφ : ContDiffOn ℝ 1 φ (ball z R))
    (hzero : φ z = 0) (hreg : fderiv ℝ φ z ≠ 0)
    (hside : ∀ x ∈ ball z R, x ∈ D ↔ φ x < 0) : Nonempty (LipschitzGraphChart D z) := by
  have hφz := hφ.contDiffAt (isOpen_ball.mem_nhds (mem_ball_self hR))
  obtain ⟨ν, hν, hNeg, hTan⟩ := exists_oriented_normal φ z hreg
  obtain ⟨g, hg, hg₀, hg', hGraph⟩ := definingFunction_exists_implicit_zero_graph
    φ z ν hφz hzero hNeg.ne hTan
  obtain ⟨ε, hε, hDec⟩ := definingFunction_normal_decreasing φ z ν
    (hφz.hasStrictFDerivAt_fderiv (by decide)) hν hNeg
  obtain ⟨η, hη, hRoot⟩ := Metric.mem_nhds_iff.mp hGraph
  let b := min R (min ε η) / 3
  have hb : 0 < b := div_pos (lt_min hR (lt_min hε hη)) (by norm_num)
  have hbR : 2 * b ≤ R := by
    have h := min_le_left R (min ε η)
    dsimp only [b]
    linarith
  have hbε : 2 * b ≤ ε := by
    have h := (min_le_right R (min ε η)).trans (min_le_left ε η)
    dsimp only [b]
    linarith
  have hbη : b ≤ η := by
    have h := (min_le_right R (min ε η)).trans (min_le_right ε η)
    dsimp only [b]
    linarith
  have hgSmall : ∀ᶠ y : TangentPlane ν in 𝓝 0, g y ∈ ball (0 : ℝ) b :=
    hg.continuousAt.tendsto.eventually (hg₀ ▸ ball_mem_nhds (0 : ℝ) hb)
  have hgDiff : ∀ᶠ y : TangentPlane ν in 𝓝 0, ContDiffAt ℝ 1 g y := hg.eventually (by decide)
  have hgDeriv : ∀ᶠ y : TangentPlane ν in 𝓝 0,
      fderiv ℝ g y ∈ ball (0 : TangentPlane ν →L[ℝ] ℝ) 1 :=
    (hg.continuousAt_fderiv (by decide)).tendsto.eventually
      (hg' ▸ ball_mem_nhds (0 : TangentPlane ν →L[ℝ] ℝ) one_pos)
  obtain ⟨κ, hκ, hGood⟩ := Metric.mem_nhds_iff.mp (hgSmall.and (hgDiff.and hgDeriv))
  obtain ⟨L, S, hS, hLip⟩ := hg.exists_lipschitzOnWith
  obtain ⟨τ, hτ, hSub⟩ := Metric.mem_nhds_iff.mp hS
  let r := min b (min κ τ)
  have hr : 0 < r := lt_min hb (lt_min hκ hτ)
  have hrb : r ≤ b := min_le_left _ _
  have hrκ : r ≤ κ := (min_le_right _ _).trans (min_le_left _ _)
  have hrτ : r ≤ τ := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨{
    normal := ν, normal_unit := hν, radius := r, radius_pos := hr
    graph := g, graph_zero := hg₀, graph_deriv_zero := hg'
    graph_contDiffOn := isOpen_ball.contDiffOn_iff.mpr fun y hy =>
      (hGood (ball_subset_ball hrκ hy)).2.1
    graph_lipschitz := ⟨L, hLip.mono (fun _ hy => hSub (ball_subset_ball hrτ hy))⟩
    graph_derivative_bound := ⟨1, zero_le_one, fun y hy =>
      le_of_lt (by simpa only [mem_ball, dist_zero_right] using
        (hGood (ball_subset_ball hrκ hy)).2.2)⟩
    mem_iff := ?_ }⟩
  intro y hy t ht
  have hyκ : y ∈ ball (0 : TangentPlane ν) κ := by
    simpa only [mem_ball, dist_zero_right] using hy.trans_le hrκ
  have hyb := hy.trans_le hrb
  have htb := ht.trans_le hrb
  have hgb : |g y| < b := by
    simpa only [mem_ball, dist_zero_right, Real.norm_eq_abs] using (hGood hyκ).1
  let X (v : ℝ) := z + tangentNormalMap ν (y, v)
  have hX (v : ℝ) (hv : |v| < b) : X v ∈ ball z (2 * b) := by
    have hnorm : ‖v • ν‖ = |v| := by rw [norm_smul, hν, mul_one, Real.norm_eq_abs]
    have hn := (norm_add_le (y : Space d) (v • ν)).trans_lt
      (show ‖y‖ + ‖v • ν‖ < 2 * b by rw [hnorm]; linarith)
    simpa [X, mem_ball, dist_eq_norm, tangentNormalMap] using hn
  have hφRoot : φ (X (g y)) = 0 := by
    have hpair : (y, g y) ∈ ball ((0, 0) : TangentPlane ν × ℝ) η := by
      simp only [mem_ball, Prod.dist_eq, max_lt_iff, dist_zero_right, Real.norm_eq_abs]
      exact ⟨hyb.trans_le hbη, hgb.trans_le hbη⟩
    exact (hRoot hpair).mpr rfl
  have hMono (v w : ℝ) (hv : |v| < b) (hw : |w| < b) (h : v < w) : φ (X w) < φ (X v) := by
    apply hDec (X v) (X w) (ball_subset_ball hbε (hX v hv))
      (ball_subset_ball hbε (hX w hw)) (w - v) (sub_pos.mpr h)
    simp [X, tangentNormalMap, sub_smul]
  rw [hside (X t) (ball_subset_ball hbR (hX t htb))]
  constructor
  · intro htneg
    by_contra! hnot
    rcases hnot.eq_or_lt with he | hlt
    · rw [he, hφRoot] at htneg
      exact lt_irrefl 0 htneg
    · have h := hMono t (g y) htb hgb hlt
      rw [hφRoot] at h
      exact h.not_gt htneg
  · intro hlt
    simpa only [hφRoot] using hMono (g y) t hgb htb hlt

end MathLeanDirichletHeatKernelBounds.Internal
