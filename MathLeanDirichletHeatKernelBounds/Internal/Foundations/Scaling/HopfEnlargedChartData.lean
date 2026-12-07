/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.HopfPhysicalChartData

/-! Affine chart data for Hopf bounds on the enlarged physical patch. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open Metric Set

/-- One positive chart scale fits the physical unit cylinder and leaves
the required time and frontier margins for every target radius `η ≤ 5/8`. -/
theorem hopf_enlarged_affine_scale_exists {s η b₀ : ℝ}
    (hs : 0 < s) (hη : 0 < η) (hη₅₈ : η ≤ 5 / 8) (hb₀ : 0 < b₀) :
    ∃ b : ℝ, 0 < b ∧ b ≤ b₀ ∧ b ≤ 1 / 8 ∧
      b ^ (2 * s) ≤ (1 - η ^ (2 * s)) / 2 ∧
      b ^ (2 * s) < (3 / 4 : ℝ) ^ (2 * s) - η ^ (2 * s) := by
  have hs₂ : 0 < 2 * s := by positivity
  have hηlt1 : η < 1 := hη₅₈.trans_lt (by norm_num)
  have hηpow : η ^ (2 * s) < 1 :=
    Real.rpow_lt_one hη.le hηlt1 hs₂
  have hGap : 0 < (3 / 4 : ℝ) ^ (2 * s) - η ^ (2 * s) := by
    apply sub_pos.mpr
    exact Real.rpow_lt_rpow hη.le (hη₅₈.trans_lt (by norm_num)) hs₂
  let b₁ := min ((1 - η ^ (2 * s)) / 2)
    (((3 / 4 : ℝ) ^ (2 * s) - η ^ (2 * s)) / 2)
  have hb₁ : 0 < b₁ :=
    lt_min (half_pos (sub_pos.mpr hηpow)) (half_pos hGap)
  let b := min (min b₀ (1 / 8 : ℝ)) (b₁ ^ (2 * s)⁻¹)
  have hb : 0 < b :=
    lt_min (lt_min hb₀ (by norm_num)) (Real.rpow_pos_of_pos hb₁ _)
  have hPow : b ^ (2 * s) ≤ b₁ := by
    exact (Real.rpow_le_rpow hb.le (min_le_right _ _) hs₂.le).trans_eq
      (Real.rpow_inv_rpow hb₁.le hs₂.ne')
  exact ⟨b, hb, (min_le_left _ _).trans (min_le_left _ _),
    (min_le_left _ _).trans (min_le_right _ _),
    hPow.trans (min_le_left _ _),
    (hPow.trans (min_le_right _ _)).trans_lt (half_lt_self hGap)⟩

/-- The same defect anchor normalizes any time in the enlarged physical
interval, while its cylinder remains inside the unit cylinder. -/
theorem hopf_enlarged_defect_normalization_data
    {d : ℕ} (s t₀ η : ℝ) (z : Space d) (b : ℝ)
    (hs : 0 < s) (hη : 0 < η) (hη₅₈ : η ≤ 5 / 8)
    (hb : 0 < b) (hb8 : b ≤ 1 / 8)
    (hbscale : b ^ (2 * s) ≤ (1 - η ^ (2 * s)) / 2)
    (ht₀ : t₀ ∈ Ioo (-(η ^ (2 * s))) 0)
    (hz : z ∈ closedBall (0 : Space d) (3 / 4 : ℝ))
    (O : Space d ≃ₗᵢ[ℝ] Space d) :
    let T := hopfDefectTimeAnchor s t₀ b
    let P := spacetimeAffine T z b s hb O
    ∃ τ : ℝ, -(1 / 2 : ℝ) ≤ τ ∧ τ < 0 ∧ P (τ, 0) = (t₀, z) ∧
      centeredCylinder s (Set.univ : Set (Space d)) T z b ⊆
        cylinder s (Set.univ : Set (Space d)) 1 := by
  dsimp only
  let T := hopfDefectTimeAnchor s t₀ b
  let P := spacetimeAffine T z b s hb O
  let a := η ^ (2 * s)
  let bp := b ^ (2 * s)
  have ha0 : 0 < a := Real.rpow_pos_of_pos hη _
  have ha1 : a < 1 :=
    Real.rpow_lt_one hη.le (hη₅₈.trans_lt (by norm_num)) (by positivity)
  have hbp : 0 < bp := Real.rpow_pos_of_pos hb _
  have hTlo : -a < T := by
    dsimp [T, hopfDefectTimeAnchor, a, bp]
    apply lt_min
    · linarith
    · linarith [ht₀.1, hbp]
  have hTt₀ : t₀ < T := by
    dsimp [T, hopfDefectTimeAnchor, bp]
    apply lt_min
    · exact ht₀.2
    · linarith [hbp]
  have hTright : T ≤ t₀ + bp / 2 := by
    dsimp [T, hopfDefectTimeAnchor]
    exact min_le_right _ _
  let τ := (t₀ - T) / bp
  have hτlo : -(1 / 2 : ℝ) ≤ τ := by
    apply (le_div_iff₀ hbp).2
    linarith only [hTright]
  have hτhi : τ < 0 :=
    div_neg_of_neg_of_pos (sub_neg.mpr hTt₀) hbp
  have hP : P (τ, 0) = (t₀, z) := by
    apply Prod.ext
    · change timeAffine T b s hb τ = t₀
      rw [timeAffine_apply]
      dsimp only [τ, bp]
      field_simp [ne_of_gt hbp]
      ring
    · change spatialAffine z b hb O 0 = z
      simp only [spatialAffine_apply, map_zero, smul_zero, add_zero]
  have hbscale' : bp ≤ (1 - a) / 2 := by
    dsimp only [bp, a]
    exact hbscale
  have hsum : a + bp < 1 := by
    linarith [hbscale', ha1]
  have hTleft : -1 < T - bp := by
    linarith [hTlo, hsum]
  have hleft : 0 - (1 : ℝ) ^ (2 * s) ≤ T - bp := by
    simpa using hTleft.le
  have hTle : T ≤ 0 := by
    dsimp [T, hopfDefectTimeAnchor]
    exact min_le_left _ _
  have hzNorm : ‖z‖ ≤ (3 / 4 : ℝ) := by
    simpa [dist_eq_norm] using hz
  have hspace : ‖z - (0 : Space d)‖ + b ≤ 1 := by
    simpa using (show ‖z‖ + b ≤ 1 by linarith [hzNorm, hb8])
  have hsubset : centeredCylinder s (Set.univ : Set (Space d)) T z b ⊆
      centeredCylinder s (Set.univ : Set (Space d)) 0 0 1 :=
    centeredCylinder_subset hleft hTle hspace
  refine ⟨τ, hτlo, hτhi, hP, ?_⟩
  simpa [centeredCylinder, backwardInterval, cylinder] using hsubset

/-- The affine image of a normalized donor lies in the enlarged physical
slab, with the actual left endpoint shifted by the physical donor radius. -/
theorem hopf_enlarged_normalized_donor_image_subset
    {d : ℕ} {s η T τ b R : ℝ}
    (_hη : 0 < η) (hb : 0 < b) (hb₈ : b ≤ 1 / 8)
    (hR : 0 < R) (hRsmall : R ≤ 1 / 64) (a z y : Space d)
    (ha : a ∈ closedBall (0 : Space d) (3 / 4))
    (hz : z ∈ ball (0 : Space d) (1 / 8))
    (hy : dist y z = 4 * R)
    (O : Space d ≃ₗᵢ[ℝ] Space d) (Ω : Set (Space d))
    (ht₀ : T + b ^ (2 * s) * τ ∈ Ioo (-(η ^ (2 * s))) 0) :
    let S := spatialAffine a b hb O
    let P := spacetimeAffine T a b s hb O
    let Ω' := S ⁻¹' Ω
    let r := b * R
    (∀ x ∈ ball y R, R ≤ boundaryDistance Ω' x) →
    P '' (backwardInterval s τ R ×ˢ ball y R) ⊆
      Ico (-(η ^ (2 * s)) - r ^ (2 * s)) 0 ×ˢ
        (closedBall (0 : Space d) (7 / 8) ∩ {x | r ≤ boundaryDistance Ω x}) := by
  intro S P Ω' r hDepth w hw
  obtain ⟨⟨t, x⟩, htx, rfl⟩ := hw
  have hbpow : 0 < b ^ (2 * s) := Real.rpow_pos_of_pos hb _
  have ht : τ - R ^ (2 * s) < t := htx.1.1
  have ht' : t < τ := htx.1.2
  have hρpow : r ^ (2 * s) = b ^ (2 * s) * R ^ (2 * s) :=
    Real.mul_rpow hb.le hR.le
  have hTime : (P (t, x)).1 ∈ Ico (-(η ^ (2 * s)) - r ^ (2 * s)) 0 := by
    change -(η ^ (2 * s)) - r ^ (2 * s) ≤ T + b ^ (2 * s) * t ∧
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
    have ha' : ‖a‖ ≤ 3 / 4 := by
      simpa only [dist_zero_right] using mem_closedBall.mp ha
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

end MathLeanDirichletHeatKernelBounds.Internal

end
