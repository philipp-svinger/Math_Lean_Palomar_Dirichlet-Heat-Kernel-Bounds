/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.HopfDefectAffine

/-! The structural scale and coordinate geometry for the moving Hopf caps. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open Metric Set

/-- One positive chart scale fits the physical unit cylinder and leaves
a common time margin after the earlier positive value. -/
theorem hopf_affine_scale_exists {s b₀ : ℝ} (hs : 0 < s) (hb₀ : 0 < b₀) :
    ∃ b : ℝ, 0 < b ∧ b ≤ b₀ ∧ b ≤ 1 / 8 ∧
      b ^ (2 * s) ≤ (1 - (1 / 2 : ℝ) ^ (2 * s)) / 2 ∧
      b ^ (2 * s) < (3 / 4 : ℝ) ^ (2 * s) - (1 / 2 : ℝ) ^ (2 * s) := by
  have hs₂ : 0 < 2 * s := by positivity
  have hHalf : (1 / 2 : ℝ) ^ (2 * s) < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hs₂
  have hGap : 0 < (3 / 4 : ℝ) ^ (2 * s) - (1 / 2 : ℝ) ^ (2 * s) := by
    exact sub_pos.mpr (Real.rpow_lt_rpow (by norm_num) (by norm_num) hs₂)
  let η := min ((1 - (1 / 2 : ℝ) ^ (2 * s)) / 2)
    (((3 / 4 : ℝ) ^ (2 * s) - (1 / 2 : ℝ) ^ (2 * s)) / 2)
  have hη : 0 < η := lt_min (half_pos (sub_pos.mpr hHalf)) (half_pos hGap)
  let b := min (min b₀ (1 / 8 : ℝ)) (η ^ (2 * s)⁻¹)
  have hb : 0 < b := lt_min (lt_min hb₀ (by norm_num)) (Real.rpow_pos_of_pos hη _)
  have hPow : b ^ (2 * s) ≤ η :=
    (Real.rpow_le_rpow hb.le (min_le_right _ _) hs₂.le).trans_eq
      (Real.rpow_inv_rpow hη.le hs₂.ne')
  exact ⟨b, hb, (min_le_left _ _).trans (min_le_left _ _),
    (min_le_left _ _).trans (min_le_right _ _), hPow.trans (min_le_left _ _),
    (hPow.trans (min_le_right _ _)).trans_lt (half_lt_self hGap)⟩

/-- A physical nearest frontier point remains a nearest frontier point
after affine pullback. The depth and endpoint distance have the same
spatial scaling on the exact pulled-back domain. -/
theorem hopf_affine_nearest_frontier_data
    {d : ℕ} (Ω : Set (Space d)) (y x z : Space d) {b : ℝ}
    (hb : 0 < b) (O : Space d ≃ₗᵢ[ℝ] Space d)
    (hx : x ∈ Ω) (hz : z ∈ frontier Ω) (hDist : boundaryDistance Ω x = dist x z) :
    let S := spatialAffine y b hb O
    let Ω' := S ⁻¹' Ω
    let x' := S.symm x
    let z' := S.symm z
    x' ∈ Ω' ∧ z' ∈ frontier Ω' ∧
      boundaryDistance Ω x = b * boundaryDistance Ω' x' ∧
      boundaryDistance Ω' x' = dist x' z' := by
  intro S Ω' x' z'
  have hxEq : S x' = x := S.apply_symm_apply x
  have hzEq : S z' = z := S.apply_symm_apply z
  have hx' : x' ∈ Ω' := by
    change S x' ∈ Ω
    rwa [hxEq]
  have hz' : z' ∈ frontier Ω' := by
    change z' ∈ frontier (S ⁻¹' Ω)
    rw [← S.preimage_frontier]
    change S z' ∈ frontier Ω
    rwa [hzEq]
  have hImage : S '' Ω' = Ω := Set.image_preimage_eq Ω S.surjective
  have hDepth : boundaryDistance Ω x = b * boundaryDistance Ω' x' := by
    have h := boundaryDistance_spatialAffine_image y b hb O Ω' x'
    change boundaryDistance (S '' Ω') (S x') = _ at h
    rwa [hImage, hxEq] at h
  have hdist' : dist x z = b * dist x' z' := by
    have h := spatialAffine_dist y b hb O x' z'
    change dist (S x') (S z') = _ at h
    rwa [hxEq, hzEq] at h
  refine ⟨hx', hz', hDepth, ?_⟩
  exact mul_left_cancel₀ hb.ne' (hDepth.symm.trans (hDist.trans hdist'))

/-- A normalized small cap and its donor are both in the open normalized
unit cylinder. This includes the closed cap needed for the true trace. -/
theorem hopf_normalized_cap_and_donor_fit
    {d : ℕ} {s τ R : ℝ} (hτ : τ ∈ Ico (-(1 / 2 : ℝ)) 0)
    (hR : 0 < R) (hRsmall : R ≤ 1 / 64) (hTime : R ^ (2 * s) ≤ 1 / 4)
    (z y x : Space d) (hz : z ∈ ball (0 : Space d) (1 / 8))
    (hy : dist y z = 4 * R) (hx : dist x z ≤ R / 4) :
    let I := backwardInterval s τ R
    Icc (τ - R ^ (2 * s)) τ ×ˢ closedBall z R ⊆ cylinder s (univ : Set (Space d)) 1 ∧
      I ×ˢ ball y R ⊆ cylinder s (univ : Set (Space d)) 1 ∧
      (τ, x) ∈ cylinder s (univ : Set (Space d)) 1 := by
  intro I
  have hJ : Icc (τ - R ^ (2 * s)) τ ⊆ Ioo (-1 : ℝ) 0 := by
    intro t ht
    exact ⟨by linarith only [hτ.1, hTime, ht.1], ht.2.trans_lt hτ.2⟩
  have hI : I ⊆ Ioo (-1 : ℝ) 0 := Ioo_subset_Icc_self.trans hJ
  have hz' := mem_ball.mp hz
  have hB : closedBall z R ⊆ ball 0 1 := by
    intro a ha
    exact mem_ball.mpr ((dist_triangle a z 0).trans_lt
      (by linarith only [mem_closedBall.mp ha, hz', hRsmall]))
  have hBY : ball y R ⊆ ball 0 1 := by
    intro a ha
    have hd := dist_triangle a y z
    exact mem_ball.mpr ((dist_triangle a z 0).trans_lt
      (by linarith only [hd, mem_ball.mp ha, hy, hz', hRsmall]))
  have hX : x ∈ closedBall z R := mem_closedBall.mpr (hx.trans (by linarith only [hR]))
  have hT : τ ∈ Ioo (-1 : ℝ) 0 := ⟨by linarith only [hτ.1], hτ.2⟩
  simpa only [cylinder, Real.one_rpow, univ_inter] using
    (show (Icc (τ - R ^ (2 * s)) τ ×ˢ closedBall z R ⊆ Ioo (-1 : ℝ) 0 ×ˢ ball 0 1) ∧
        (I ×ˢ ball y R ⊆ Ioo (-1 : ℝ) 0 ×ˢ ball 0 1) ∧
        (τ, x) ∈ Ioo (-1 : ℝ) 0 ×ˢ ball 0 1 from
      ⟨prod_mono hJ hB, prod_mono hI hBY, hT, hB hX⟩)

/-- The exact affine image of a normalized donor lies in the compact
interior slab used for the common positive amplitude. -/
theorem hopf_normalized_donor_image_subset
    {d : ℕ} {s T τ b R : ℝ} (hb : 0 < b) (hb₈ : b ≤ 1 / 8)
    (hR : 0 < R) (hRsmall : R ≤ 1 / 64) (a z y : Space d)
    (ha : a ∈ closedBall (0 : Space d) (3 / 4))
    (hz : z ∈ ball (0 : Space d) (1 / 8)) (hy : dist y z = 4 * R)
    (O : Space d ≃ₗᵢ[ℝ] Space d) (Ω : Set (Space d))
    (ht₀ : T + b ^ (2 * s) * τ ∈ Ioo (-((1 / 2 : ℝ) ^ (2 * s))) 0) :
    let S := spatialAffine a b hb O
    let P := spacetimeAffine T a b s hb O
    let Ω' := S ⁻¹' Ω
    let r := b * R
    (∀ x ∈ ball y R, R ≤ boundaryDistance Ω' x) →
    P '' (backwardInterval s τ R ×ˢ ball y R) ⊆
      Ico (-((1 / 2 : ℝ) ^ (2 * s)) - r ^ (2 * s)) 0 ×ˢ
        (closedBall (0 : Space d) (7 / 8) ∩ {x | r ≤ boundaryDistance Ω x}) := by
  intro S P Ω' r hDepth w hw
  obtain ⟨⟨t, x⟩, htx, rfl⟩ := hw
  have hbpow : 0 < b ^ (2 * s) := Real.rpow_pos_of_pos hb _
  have ht : τ - R ^ (2 * s) < t := htx.1.1
  have ht' : t < τ := htx.1.2
  have hρpow : r ^ (2 * s) = b ^ (2 * s) * R ^ (2 * s) := Real.mul_rpow hb.le hR.le
  have hTime : (P (t, x)).1 ∈ Ico (-((1 / 2 : ℝ) ^ (2 * s)) - r ^ (2 * s)) 0 := by
    change -((1 / 2 : ℝ) ^ (2 * s)) - r ^ (2 * s) ≤ T + b ^ (2 * s) * t ∧
      T + b ^ (2 * s) * t < 0
    rw [hρpow]
    refine ⟨?_, ?_⟩
    · have hmul := mul_lt_mul_of_pos_left ht hbpow
      linarith only [hmul, ht₀.1]
    · have hmul := mul_lt_mul_of_pos_left ht' hbpow
      linarith only [hmul, ht₀.2]
  have hx₁ : ‖x‖ ≤ 1 := by
    rw [← dist_zero_right]
    have hxy := mem_ball.mp htx.2
    have hz₀ := mem_ball.mp hz
    have htr₁ := dist_triangle x y z
    have htr₂ := dist_triangle x z (0 : Space d)
    linarith only [hxy, hz₀, hy, htr₁, htr₂, hRsmall]
  have hSpace : S x ∈ closedBall (0 : Space d) (7 / 8) := by
    apply mem_closedBall.mpr
    rw [dist_zero_right]
    change ‖a + b • O x‖ ≤ 7 / 8
    have ha' : ‖a‖ ≤ 3 / 4 := by simpa only [dist_zero_right] using mem_closedBall.mp ha
    have hSmul : ‖b • O x‖ ≤ 1 / 8 := by
      rw [norm_smul, O.norm_map, Real.norm_eq_abs, abs_of_pos hb]
      exact (mul_le_of_le_one_right hb.le hx₁).trans hb₈
    exact (norm_add_le _ _).trans (by linarith only [ha', hSmul])
  have hEq : boundaryDistance Ω (S x) = b * boundaryDistance Ω' x := by
    have h := boundaryDistance_spatialAffine_image a b hb O Ω' x
    change boundaryDistance (S '' Ω') (S x) = _ at h
    rwa [show S '' Ω' = Ω from Set.image_preimage_eq Ω S.surjective] at h
  have hbDepth : r ≤ boundaryDistance Ω (S x) :=
    (mul_le_mul_of_nonneg_left (hDepth x htx.2) hb.le).trans_eq hEq.symm
  exact ⟨hTime, hSpace, hbDepth⟩

/-- A finite family of positive lower coefficients and radii has simultaneous
positive lower bounds. The quantified property retains the witness for each
member of the family. -/
theorem finite_exists_common_positive_pair
    {ι : Type*} (E : Set ι) (hE : E.Finite) (P : ι → ℝ → ℝ → Prop)
    (hP : ∀ i ∈ E, ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ P i a b) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧
      ∀ i ∈ E, ∃ a b : ℝ, A ≤ a ∧ B ≤ b ∧ P i a b := by
  classical
  revert hP
  refine Set.Finite.induction_on E hE ?_ ?_
  · intro _
    exact ⟨1, 1, one_pos, one_pos, fun _ h => h.elim⟩
  · intro a E _ _ ih hP
    obtain ⟨A, B, hA, hB, hAll⟩ := ih (fun i hi => hP i (mem_insert_of_mem _ hi))
    obtain ⟨x, y, hx, hy, hxy⟩ := hP a (mem_insert _ _)
    refine ⟨min A x, min B y, lt_min hA hx, lt_min hB hy, ?_⟩
    intro i hi
    rcases mem_insert_iff.mp hi with rfl | hi
    · exact ⟨x, y, min_le_right _ _, min_le_right _ _, hxy⟩
    · obtain ⟨u, v, hu, hv, huv⟩ := hAll i hi
      exact ⟨u, v, (min_le_left _ _).trans hu, (min_le_left _ _).trans hv, huv⟩

end MathLeanDirichletHeatKernelBounds.Internal

end
