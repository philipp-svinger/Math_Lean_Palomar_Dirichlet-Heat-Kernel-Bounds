/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.DistanceIntegrals

/-! The inverse-distance moment on a bounded range of physical radii. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.DistanceIntegrals

open Filter MeasureTheory Metric Set

/-- The local inverse-distance moment extends over bounded centers and
bounded radii by a finite cover. The power is the same at every radius. -/
theorem integral_boundaryDistance_neg_rpow_on_bounded_patch_exists
    {d : ℕ} (hd : 0 < d) {α : ℝ} {Ω : Set (Space d)}
    (hΩ : IsC1AlphaDomain α Ω) (hα : α ∈ Ioo 0 1) (hΩc : Ωᶜ.Nonempty)
    (L A s : ℝ) (hs : s ∈ Ioo 0 1) :
    ∃ C : ℝ, 0 < C ∧
      ∀ x ∈ ball (0 : Space d) L, ∀ r : ℝ, 0 < r → r ≤ A →
      IntegrableOn (fun y => boundaryDistance Ω y ^ (-s)) (Ω ∩ ball x r) volume ∧
      (∫ y in Ω ∩ ball x r, boundaryDistance Ω y ^ (-s)) ≤ C * r ^ ((d : ℝ) - s) := by
  let K := closedBall (0 : Space d) (L + A)
  let f (y : Space d) := boundaryDistance Ω y ^ (-s)
  obtain ⟨δ, hδ, C, hC, hLocal⟩ := integral_boundaryDistance_neg_rpow hd hΩ hα hΩc
    (0 : Space d) (L + A + 1) s hs
  let U (z : K) := ball z.val δ
  have hCover : K ⊆ ⋃ z : K, U z := by
    intro z hz
    exact mem_iUnion.mpr ⟨⟨z, hz⟩, mem_ball_self hδ⟩
  obtain ⟨F, hF⟩ := (isCompact_closedBall (0 : Space d) (L + A)).elim_finite_subcover
    U (fun _ => isOpen_ball) hCover
  let V (z : K) := Ω ∩ U z
  have hFin : IntegrableOn f (⋃ z ∈ F, V z) volume := by
    apply integrableOn_finset_iUnion.mpr
    intro z _
    have hz : z.val ∈ ball (0 : Space d) (L + A + 1) :=
      closedBall_subset_ball (by linarith) z.property
    exact (hLocal z.val hz δ hδ le_rfl).1
  have hHull : IntegrableOn f (Ω ∩ K) volume := by
    apply hFin.mono_set
    intro y hy
    obtain ⟨z, hz, hyz⟩ := mem_iUnion₂.mp (hF hy.2)
    exact mem_iUnion₂.mpr ⟨z, hz, hy.1, hyz⟩
  let p := (d : ℝ) - s
  have hd₁ : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hd)
  have hp : 0 ≤ p := sub_nonneg.mpr (hs.2.le.trans hd₁)
  let M := ∫ y in Ω ∩ K, f y
  have hM : 0 ≤ M := integral_nonneg fun _ => Real.rpow_nonneg (boundaryDistance_nonneg Ω _) _
  let B := (M + 1) / δ ^ p
  have hB : 0 < B := div_pos (add_pos_of_nonneg_of_pos hM one_pos) (Real.rpow_pos_of_pos hδ _)
  refine ⟨C + B, add_pos hC hB, ?_⟩
  intro x hx r hr hrA
  have hSub : Ω ∩ ball x r ⊆ Ω ∩ K := by
    intro y hy
    refine ⟨hy.1, mem_closedBall.mpr ?_⟩
    exact (dist_triangle y x 0).trans ((add_le_add (mem_ball.mp hy.2).le
      (mem_ball.mp hx).le).trans (by linarith only [hrA]))
  have hInt : IntegrableOn f (Ω ∩ ball x r) volume := hHull.mono_set hSub
  refine ⟨hInt, ?_⟩
  by_cases hSmall : r ≤ δ
  · have hx' : x ∈ ball (0 : Space d) (L + A + 1) := by
      have hA : 0 < A := hr.trans_le hrA
      exact ball_subset_ball (by linarith only [hA]) hx
    calc
      _ ≤ C * r ^ d * (max r (boundaryDistance Ω x)) ^ (-s) := (hLocal x hx' r hr hSmall).2
      _ ≤ C * r ^ d * r ^ (-s) := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos hr (le_max_left _ _) (neg_nonpos.mpr hs.1.le)) (by positivity)
      _ = C * r ^ p := by rw [mul_assoc, ← Real.rpow_natCast, ← Real.rpow_add hr]; rfl
      _ ≤ (C + B) * r ^ p :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hB.le) (Real.rpow_nonneg hr.le _)
  · have hLarge : δ ≤ r := (lt_of_not_ge hSmall).le
    calc
      (∫ y in Ω ∩ ball x r, f y) ≤ M := setIntegral_mono_set hHull
        (Eventually.of_forall fun _ => Real.rpow_nonneg (boundaryDistance_nonneg Ω _) _)
        (Eventually.of_forall hSub)
      _ ≤ M + 1 := le_add_of_nonneg_right zero_le_one
      _ = B * δ ^ p := (div_mul_cancel₀ _ (Real.rpow_pos_of_pos hδ _).ne').symm
      _ ≤ B * r ^ p :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hδ.le hLarge hp) hB.le
      _ ≤ (C + B) * r ^ p :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC.le) (Real.rpow_nonneg hr.le _)

end MathLeanDirichletHeatKernelBounds.Internal.DistanceIntegrals

end
