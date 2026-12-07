/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.HolderTools
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-! Glue compatible sharp representatives across a compact parabolic patch. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open Filter MeasureTheory Metric Set
open scoped ENNReal

/-- A point in the closure that is inside an open neighborhood is still in
the closure of the part of the set inside that neighborhood. -/
theorem closure_inter_open_subset_closure_inter
    {X : Type*} [TopologicalSpace X] {A W : Set X} (hW : IsOpen W) :
    closure A ∩ W ⊆ closure (A ∩ W) := by
  intro z hz
  apply _root_.mem_closure_iff.mpr
  intro O hO hzO
  obtain ⟨x, hx, hxA⟩ := _root_.mem_closure_iff.mp hz.1 (O ∩ W) (hO.inter hW) ⟨hzO, hz.2⟩
  exact ⟨x, hx.1, hxA, hx.2⟩

/-- Two actual continuous representatives agree through the relative closure
of any open neighborhood where the original patch fits in the local patch. -/
theorem continuous_representatives_eqOn_closure_inter
    {d : ℕ} {A P W : Set (SpaceTime d)} (hA : IsOpen A) (hW : IsOpen W)
    (hAP : A ∩ W ⊆ P) {u v w : SpaceTime d → ℝ}
    (hv : IsContinuousRepresentativeOn A u v) (hw : IsContinuousRepresentativeOn P u w)
    (hvC : ContinuousOn v (closure A)) (hwC : ContinuousOn w (closure P)) :
    EqOn v w (closure A ∩ W) := by
  have hSub : A ∩ W ⊆ closure A ∩ W := inter_subset_inter_left _ subset_closure
  have hCl := closure_inter_open_subset_closure_inter (A := A) hW
  have hCloseP : closure A ∩ W ⊆ closure P := hCl.trans (closure_mono hAP)
  have hAEv : u =ᵐ[volume.restrict (A ∩ W)] v :=
    ae_restrict_of_ae_restrict_of_subset inter_subset_left hv.2
  have hAEw := ae_restrict_of_ae_restrict_of_subset hAP hw.2
  have hEq := Measure.eqOn_open_of_ae_eq (hAEv.symm.trans hAEw)
    (hA.inter hW) (hv.1.mono inter_subset_left) (hw.1.mono hAP)
  exact hEq.of_subset_closure (hvC.mono inter_subset_left) (hwC.mono hCloseP) hSub hCl

/-- A uniform pointwise Hölder bound on the members of an open cover gives
a full Hölder bound on the compact carrier. The factor depends on a
Lebesgue number of the cover and the two exponents. -/
theorem parabolicHolderNorm_on_subset_of_compact_local_bounds_exists
    {d : ℕ} {s β : ℝ} (hs : 0 < s) (hβ : 0 < β)
    {A S : Set (SpaceTime d)} (hS : IsCompact S) (hAS : A ⊆ S)
    {ι : Type*} (W : ι → Set (SpaceTime d)) (hW : ∀ i, IsOpen (W i))
    (hCover : S ⊆ ⋃ i, W i) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (v : SpaceTime d → ℝ) (L : ℝ), 0 ≤ L →
        (∀ z ∈ A, |v z| ≤ L) →
        (∀ i, ∀ z ∈ A ∩ W i, ∀ w ∈ A ∩ W i,
          |v z - v w| ≤ L * (|z.1 - w.1| ^ (β / (2 * s)) + ‖z.2 - w.2‖ ^ β)) →
        parabolicHolderNorm s β A v ≤ ENNReal.ofReal (C * L) := by
  obtain ⟨δ, hδ, hLeb⟩ := lebesgue_number_lemma_of_metric hS hW hCover
  let θ := β / (2 * s)
  have hθ : 0 < θ := div_pos hβ (by positivity)
  let k := min (δ ^ θ) (δ ^ β)
  have hk : 0 < k := lt_min (Real.rpow_pos_of_pos hδ _) (Real.rpow_pos_of_pos hδ _)
  let B := max 1 (2 / k)
  have hB : 0 < B := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨1 + B, add_pos one_pos hB, ?_⟩
  intro v L hL hHeight hLocal
  have hDiff (z : SpaceTime d) (hz : z ∈ A) (w : SpaceTime d) (hw : w ∈ A) :
      |v z - v w| ≤ (B * L) * (|z.1 - w.1| ^ θ + ‖z.2 - w.2‖ ^ β) := by
    let D := |z.1 - w.1| ^ θ + ‖z.2 - w.2‖ ^ β
    have hD : 0 ≤ D := by dsimp only [D]; positivity
    by_cases hNear : dist w z < δ
    · obtain ⟨i, hi⟩ := hLeb z (hAS hz)
      have h := hLocal i z ⟨hz, hi (mem_ball_self hδ)⟩ w ⟨hw, hi (mem_ball.mpr hNear)⟩
      refine h.trans (mul_le_mul_of_nonneg_right ?_ hD)
      exact le_mul_of_one_le_left hL (le_max_left _ _)
    · have hFar : δ ≤ dist z w := by rw [dist_comm]; exact le_of_not_gt hNear
      rw [Prod.dist_eq, Real.dist_eq, dist_eq_norm] at hFar
      have hDenom : k ≤ D := by
        rcases le_total |z.1 - w.1| ‖z.2 - w.2‖ with h | h
        · rw [max_eq_right h] at hFar
          exact (min_le_right _ _).trans ((Real.rpow_le_rpow hδ.le hFar hβ.le).trans
            (le_add_of_nonneg_left (Real.rpow_nonneg (abs_nonneg _) _)))
        · rw [max_eq_left h] at hFar
          exact (min_le_left _ _).trans ((Real.rpow_le_rpow hδ.le hFar hθ.le).trans
            (le_add_of_nonneg_right (Real.rpow_nonneg (norm_nonneg _) _)))
      calc
        _ ≤ |v z| + |v w| := abs_sub _ _
        _ ≤ L + L := add_le_add (hHeight z hz) (hHeight w hw)
        _ = ((2 / k) * L) * k := by field_simp [hk.ne']; ring
        _ ≤ (B * L) * D := mul_le_mul
          (mul_le_mul_of_nonneg_right (le_max_right _ _) hL) hDenom hk.le (mul_nonneg hB.le hL)
  have hNorm := (parabolicHolderNorm_finite_of_pointwise_bounds s β A v L (B * L) hHeight hDiff).2
  rw [← ENNReal.ofReal_add hL (mul_nonneg hB.le hL)] at hNorm
  exact hNorm.trans_eq (congrArg ENNReal.ofReal (by ring))

/-- The compact-carrier version of the open-cover Hölder estimate. -/
theorem parabolicHolderNorm_of_compact_local_bounds_exists
    {d : ℕ} {s β : ℝ} (hs : 0 < s) (hβ : 0 < β)
    {S : Set (SpaceTime d)} (hS : IsCompact S)
    {ι : Type*} (W : ι → Set (SpaceTime d)) (hW : ∀ i, IsOpen (W i))
    (hCover : S ⊆ ⋃ i, W i) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (v : SpaceTime d → ℝ) (L : ℝ), 0 ≤ L →
        (∀ z ∈ S, |v z| ≤ L) →
        (∀ i, ∀ z ∈ S ∩ W i, ∀ w ∈ S ∩ W i,
          |v z - v w| ≤ L * (|z.1 - w.1| ^ (β / (2 * s)) + ‖z.2 - w.2‖ ^ β)) →
        parabolicHolderNorm s β S v ≤ ENNReal.ofReal (C * L) :=
  parabolicHolderNorm_on_subset_of_compact_local_bounds_exists hs hβ hS le_rfl W hW hCover

end MathLeanDirichletHeatKernelBounds.Internal

end
