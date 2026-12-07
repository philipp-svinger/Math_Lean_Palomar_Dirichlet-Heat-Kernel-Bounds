/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.DistanceIntegrals

/-! Uniform negative distance moments from local graph certificates on a
bounded open set. The argument applies to auxiliary sets with several components. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open MeasureTheory Metric Set
open scoped NNReal

/-- Compactness of the frontier makes the chart distance estimate uniform
over all interior centers. The integral uses the distance to the physical
frontier of `D`, including when the ball meets more than one component. -/
theorem integral_boundaryDistance_neg_rpow_of_graph_charts
    {d : ℕ} (hd : 0 < d) (D : Set (Space d)) (hD : IsOpen D)
    (hDb : Bornology.IsBounded D) (hne : Dᶜ.Nonempty)
    (hGraph : ∀ z ∈ frontier D, ∃ (c : LipschitzGraphChart D z) (L : ℝ≥0),
      LipschitzOnWith L c.graph (ball 0 c.radius))
    (ε : ℝ) (hε : ε ∈ Ioo 0 1) :
    ∃ r A : ℝ, 0 < r ∧ r ≤ 1 ∧ 0 < A ∧ ∀ x ∈ D, ∀ R : ℝ, 0 < R → R ≤ r →
      IntegrableOn (fun y => boundaryDistance D y ^ (-ε)) (D ∩ ball x R) volume ∧
        (∫ y in D ∩ ball x R, boundaryDistance D y ^ (-ε)) ≤ A * R ^ ((d : ℝ) - ε) := by
  classical
  have hLocal (z : frontier D) : ∃ b P : ℝ, 0 < b ∧ 0 < P ∧
      ∀ (x : Space d) (R : ℝ), 0 < R → dist x z.val + R ≤ b →
        IntegrableOn (fun y => boundaryDistance D y ^ (-ε)) (D ∩ ball x R) volume ∧
          (∫ y in D ∩ ball x R, boundaryDistance D y ^ (-ε)) ≤ P * R ^ ((d : ℝ) - ε) := by
    obtain ⟨c, L, hL⟩ := hGraph z.val z.property
    obtain ⟨P, hP, hI⟩ := c.integral_boundaryDistance_neg_rpow hd L hL hD ε hε
    refine ⟨c.radius / (4 * (1 + (L : ℝ))), P, div_pos c.radius_pos (by positivity), hP, ?_⟩
    intro x R hR hbuf
    obtain ⟨hInt, hBound⟩ := hI x R hR hbuf
    refine ⟨hInt, hBound.trans ?_⟩
    calc
      _ ≤ P * R ^ d * R ^ (-ε) := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos hR (le_max_left _ _) (neg_nonpos.mpr hε.1.le)) (by positivity)
      _ = _ := by rw [mul_assoc, ← Real.rpow_natCast, ← Real.rpow_add hR, sub_eq_add_neg]
  choose b P hb hP hI using hLocal
  have hFront : IsCompact (frontier D) :=
    hDb.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hCover : frontier D ⊆ ⋃ z : frontier D, ball z.val (b z / 2) := by
    intro z hz
    exact mem_iUnion.mpr ⟨⟨z, hz⟩, mem_ball_self (half_pos (hb _))⟩
  obtain ⟨t, ht⟩ := hFront.elim_finite_subcover (fun z : frontier D => ball z.val (b z / 2))
    (fun _ => isOpen_ball) hCover
  have hBounds (T : Finset (frontier D)) : ∃ r A : ℝ, 0 < r ∧ 0 < A ∧
      ∀ z ∈ T, r ≤ b z / 6 ∧ P z ≤ A := by
    induction T using Finset.induction_on with
    | empty => exact ⟨1, 1, by norm_num, by norm_num, by simp⟩
    | @insert z T hz ih =>
      obtain ⟨r, A, hr, hA, h⟩ := ih
      refine ⟨min r (b z / 6), max A (P z), lt_min hr (div_pos (hb z) (by norm_num)),
        hA.trans_le (le_max_left _ _), ?_⟩
      intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hw
      · exact ⟨min_le_right _ _, le_max_right _ _⟩
      · exact ⟨(min_le_left _ _).trans (h w hw).1, (h w hw).2.trans (le_max_left _ _)⟩
  obtain ⟨r, A, hr, hA, hFin⟩ := hBounds t
  let V : ℝ := (2 : ℝ) ^ ε * (volume : Measure (Space d)).real (ball 0 1)
  have hV : 0 < V := mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (unit_ball_volume_real_pos hd)
  refine ⟨min r 1, A + V, lt_min hr one_pos, min_le_right _ _, add_pos hA hV, ?_⟩
  intro x hx R hR hRr
  have hRpow : 0 ≤ R ^ ((d : ℝ) - ε) := Real.rpow_nonneg hR.le _
  by_cases hDeep : 2 * R ≤ boundaryDistance D x
  · obtain ⟨hInt, hBound⟩ := integral_boundaryDistance_neg_rpow_interior_max
      hd D hD x R ε hR hε.1 hDeep
    refine ⟨hInt, hBound.trans ?_⟩
    change V * R ^ d * (max R (boundaryDistance D x)) ^ (-ε) ≤ _
    calc
      _ ≤ V * R ^ d * R ^ (-ε) := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos hR (le_max_left _ _) (neg_nonpos.mpr hε.1.le)) (by positivity)
      _ = V * R ^ ((d : ℝ) - ε) := by
        rw [mul_assoc, ← Real.rpow_natCast, ← Real.rpow_add hR, sub_eq_add_neg]
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hA.le) hRpow
  · obtain ⟨w, hw, hDist⟩ := exists_nearest_frontier hx hne
    obtain ⟨z, hz, hwz⟩ := mem_iUnion₂.mp (ht hw)
    have hwz' : dist w z.val < b z / 2 := hwz
    have hxw : dist x w < 2 * R := by rwa [← hDist, ← not_le]
    have hRz : R ≤ b z / 6 := (hRr.trans (min_le_left _ _)).trans (hFin z hz).1
    have hBuf : dist x z.val + R ≤ b z := by linarith only [dist_triangle x w z.val, hxw, hwz', hRz]
    obtain ⟨hInt, hBound⟩ := hI z x R hR hBuf
    refine ⟨hInt, hBound.trans (mul_le_mul_of_nonneg_right ((hFin z hz).2.trans ?_) hRpow)⟩
    exact le_add_of_nonneg_right hV.le

end MathLeanDirichletHeatKernelBounds.Internal
