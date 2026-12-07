/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications.FrozenLocalDataTails
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.TailTimeL1Split
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! Ordinary tail data of the actual frozen comparison from the parent excess. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications

open Filter MeasureTheory Metric Set
open scoped ENNReal

/-- Moving the inner cutoff outwards in the modified tail keeps the exact
normalization ratio of the two radii. -/
theorem modifiedTail_le_smaller_radius
    {d : ℕ} {s σ r R : ℝ} (hr : 0 < r) (hR : 0 < R) (hrR : r ≤ R)
    (B : Set (Space d)) (x₀ : Space d) (u : SpaceTime d → ℝ) (t : ℝ) :
    modifiedTail s σ B R x₀ u t ≤
      ENNReal.ofReal ((R / r) ^ (2 * s - σ)) * modifiedTail s σ B r x₀ u t := by
  have hPow : (R / r) ^ (2 * s - σ) * r ^ (2 * s - σ) = R ^ (2 * s - σ) := by
    rw [Real.div_rpow hR.le hr.le, div_mul_cancel₀ _ (Real.rpow_pos_of_pos hr _).ne']
  unfold modifiedTail
  rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg (div_nonneg hR.le hr.le) _), hPow]
  exact mul_le_mul_of_nonneg_left (lintegral_mono_set
    (sdiff_subset_sdiff_right (ball_subset_ball hrR))) bot_le

/-- Spatial Cauchy–Schwarz with the actual ball volume and section norm. -/
theorem spatial_abs_mass_le_section_two
    {d : ℕ} (hd : 0 < d) {R A : ℝ} (hR : 0 < R) (hA : 0 ≤ A)
    (x₀ : Space d) (v : Space d → ℝ)
    (hLp : eLpNorm v 2 (volume.restrict (ball x₀ R)) ≤ ENNReal.ofReal A) :
    let V := (volume : Measure (Space d)).real (ball 0 1)
    (∫⁻ x in ball x₀ R, ENNReal.ofReal |v x|) ≤
      ENNReal.ofReal (V ^ (1 / 2 : ℝ) * R ^ ((d : ℝ) / 2) * A) := by
  intro V
  let μ : Measure (Space d) := volume.restrict (ball x₀ R)
  have hmem : MemLp v 2 μ :=
    (memLp_iff_eLpNorm_of_ne_zero (by norm_num)).2 (hLp.trans_lt ENNReal.ofReal_lt_top)
  have hvol : μ univ = ENNReal.ofReal (R ^ d * V) := by
    rw [show μ univ = volume (ball x₀ R) from Measure.restrict_apply_univ _,
      ball_volume_eq_radius_pow hd x₀ hR,
      ← ENNReal.ofReal_toReal (measure_ball_lt_top (μ := (volume : Measure (Space d)))
        (x := 0) (r := 1)).ne, ← ENNReal.ofReal_mul (pow_nonneg hR.le _)]
    rfl
  have hMass : (∫⁻ x, ENNReal.ofReal |v x| ∂μ) = eLpNorm v 1 μ := by
    rw [eLpNorm_one_eq_lintegral_eNorm hmem.aestronglyMeasurable]
    simp only [Real.eNorm_eq_ofReal_abs]
  have hHolder := eLpNorm_le_eLpNorm_mul_rpow_measure_univ
    (p := (1 : ℝ≥0∞)) (q := (2 : ℝ≥0∞)) (by norm_num) hmem.aestronglyMeasurable
  have hExp : 1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal = (1 / 2 : ℝ) := by norm_num
  have hV : 0 ≤ V := ENNReal.toReal_nonneg
  have hScale : (R ^ d * V) ^ (1 / 2 : ℝ) =
      V ^ (1 / 2 : ℝ) * R ^ ((d : ℝ) / 2) := by
    rw [Real.mul_rpow (pow_nonneg hR.le _) hV, ← Real.rpow_natCast R d,
      ← Real.rpow_mul hR.le, mul_comm (R ^ _)]
    congr 1
    ring_nf
  rw [hMass]
  refine hHolder.trans ((mul_le_mul' hLp le_rfl).trans_eq ?_)
  rw [hExp, hvol, ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), hScale,
    ← ENNReal.ofReal_mul hA, mul_comm A]

/-- The actual section norm controls the tail of a supported correction
at any cutoff radius up to the support radius. -/
theorem compact_correction_tail_le_section_two
    {d : ℕ} (hd : 0 < d) {s r R A : ℝ} (hs : 0 < s)
    (hr : 0 < r) (hR : 0 < R) (hrR : r ≤ R) (hA : 0 ≤ A)
    (x₀ : Space d) (w : SpaceTime d → ℝ) (t : ℝ)
    (hZero : ∀ y ∉ ball x₀ R, w (t, y) = 0)
    (hLp : eLpNorm (fun y => w (t, y)) 2 (volume.restrict (ball x₀ R)) ≤ ENNReal.ofReal A) :
    let V := (volume : Measure (Space d)).real (ball 0 1)
    tail s r x₀ w t ≤ ENNReal.ofReal (r ^ (-(d : ℝ)) * (V ^ (1 / 2 : ℝ) * R ^ ((d : ℝ) / 2) *
      A)) := by
  intro V
  have hTailZero : tail s R x₀ w t = 0 := by
    unfold tail
    have hI : (∫⁻ y in (ball x₀ R)ᶜ,
      ENNReal.ofReal (|w (t, y)| / ‖y - x₀‖ ^ ((d : ℝ) + 2 * s))) = 0 := by
      apply lintegral_eq_zero_of_ae_eq_zero
      filter_upwards [ae_restrict_mem measurableSet_ball.compl] with y hy
      rw [hZero y hy, abs_zero, zero_div, ENNReal.ofReal_zero, Pi.zero_apply]
    rw [hI, mul_zero]
  have h := tail_le_radius_split_add_ball_mass s r R hs hr hR hrR x₀ w t
  rw [hTailZero, mul_zero, zero_add] at h
  refine h.trans ((mul_le_mul_of_nonneg_left
    (spatial_abs_mass_le_section_two hd hR hA x₀ (fun y => w (t, y)) hLp) bot_le).trans_eq ?_)
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _)]

/-- At half the support radius the same bound has the exact power used in
the weighted replacement estimate. -/
theorem frozen_correction_half_radius_tail_le_section_two
    {d : ℕ} (hd : 0 < d) {s R A : ℝ} (hs : 0 < s) (hR : 0 < R) (hA : 0 ≤ A)
    (x₀ : Space d) (w : SpaceTime d → ℝ) (t : ℝ)
    (hZero : ∀ y ∉ ball x₀ R, w (t, y) = 0)
    (hLp : eLpNorm (fun y => w (t, y)) 2 (volume.restrict (ball x₀ R)) ≤ ENNReal.ofReal A) :
    let V := (volume : Measure (Space d)).real (ball 0 1)
    tail s (R / 2) x₀ w t ≤
      ENNReal.ofReal ((2 : ℝ) ^ d * V ^ (1 / 2 : ℝ) * R ^ (-(d : ℝ) / 2) * A) := by
  intro V
  refine (compact_correction_tail_le_section_two hd hs (half_pos hR) hR
    (by linarith only [hR]) hA x₀ w t hZero hLp).trans_eq ?_
  congr 1
  rw [Real.div_rpow hR.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
    div_inv_eq_mul, Real.rpow_natCast]
  rw [show R ^ (-(d : ℝ)) * (2 : ℝ) ^ d * (V ^ (1 / 2 : ℝ) * R ^ ((d : ℝ) / 2) * A) =
      (2 : ℝ) ^ d * V ^ (1 / 2 : ℝ) * (R ^ (-(d : ℝ)) * R ^ ((d : ℝ) / 2)) * A by ring,
    ← Real.rpow_add hR, show -(d : ℝ) + (d : ℝ) / 2 = -(d : ℝ) / 2 by ring]

/-- Tail at half the frozen radius, with the original modified tail at
one sixteenth of that radius and the separately retained far datum. -/
theorem frozen_comparison_tail_from_parent_data
    {d : ℕ} (hd : 0 < d) {s σ R A T F : ℝ}
    (hs : 0 < s) (hσ : 0 ≤ σ) (hR : 0 < R) (hA : 0 ≤ A) (hT : 0 ≤ T) (hF : 0 ≤ F)
    (x₀ : Space d) (hx₀ : x₀ ∈ ball (0 : Space d) (1 / 2))
    (u w : SpaceTime d → ℝ) (t : ℝ)
    (hu : AEMeasurable (fun y => u (t, y)) volume)
    (hw : AEMeasurable (fun y => w (t, y)) volume)
    (hZero : ∀ y ∉ ball x₀ R, w (t, y) = 0)
    (hLp : eLpNorm (fun y => w (t, y)) 2 (volume.restrict (ball x₀ R)) ≤ ENNReal.ofReal A)
    (hModified : modifiedTail s σ (ball 0 1) (R / 16) x₀ u t ≤ ENNReal.ofReal T)
    (hFar : tail s 1 (0 : Space d) u t ≤ ENNReal.ofReal F) :
    let V := (volume : Measure (Space d)).real (ball 0 1)
    tail s (R / 2) x₀ (fun z => u z - w z) t ≤
      ENNReal.ofReal ((8 : ℝ) ^ (2 * s - σ) * T +
        ((R / 2) ^ (2 * s) * (2 : ℝ) ^ ((d : ℝ) + 2 * s)) * F +
        (2 : ℝ) ^ d * V ^ (1 / 2 : ℝ) * R ^ (-(d : ℝ) / 2) * A) := by
  intro V
  have hHalf := half_pos hR
  have hSmall : 0 < R / 16 := by positivity
  have hRatio : (R / 2) / (R / 16) = 8 := by field_simp [hR.ne']; ring
  have hmod := modifiedTail_le_smaller_radius (s := s) (σ := σ) hSmall hHalf
    (by linarith) (ball 0 1) x₀ u t
  rw [hRatio] at hmod
  have huTail := tail_le_modifiedTail_add_origin_tail hs hσ x₀ hx₀ hHalf u t
  have hwTail := frozen_correction_half_radius_tail_le_section_two hd hs hR hA x₀ w t hZero hLp
  have hTri := tail_add_le_ae s (R / 2) x₀ (u := u) (v := fun z => -w z) t hu hw.neg
  have hNeg : tail s (R / 2) x₀ (fun z => -w z) t = tail s (R / 2) x₀ w t := by
    simp only [tail, abs_neg]
  rw [hNeg] at hTri
  let C₁ := (8 : ℝ) ^ (2 * s - σ)
  let C₂ := (R / 2) ^ (2 * s) * (2 : ℝ) ^ ((d : ℝ) + 2 * s)
  let C₃ := (2 : ℝ) ^ d * V ^ (1 / 2 : ℝ) * R ^ (-(d : ℝ) / 2)
  have h₁ : 0 ≤ C₁ := by dsimp only [C₁]; positivity
  have h₂ : 0 ≤ C₂ := by dsimp only [C₂]; positivity
  have h₃ : 0 ≤ C₃ := by dsimp only [C₃]; positivity
  have huBound : tail s (R / 2) x₀ u t ≤
      ENNReal.ofReal (C₁ * T) + ENNReal.ofReal (C₂ * F) := by
    rw [ENNReal.ofReal_mul h₁, ENNReal.ofReal_mul h₂]
    exact huTail.trans (add_le_add
      (hmod.trans (mul_le_mul_of_nonneg_left hModified bot_le))
      (mul_le_mul_of_nonneg_left hFar bot_le))
  change tail s (R / 2) x₀ (fun z => u z + -w z) t ≤ _
  refine (hTri.trans (add_le_add huBound hwTail)).trans_eq ?_
  change ENNReal.ofReal (C₁ * T) + ENNReal.ofReal (C₂ * F) + ENNReal.ofReal (C₃ * A) = _
  rw [← ENNReal.ofReal_add (mul_nonneg h₁ hT) (mul_nonneg h₂ hF),
    ← ENNReal.ofReal_add (add_nonneg (mul_nonneg h₁ hT) (mul_nonneg h₂ hF)) (mul_nonneg h₃ hA)]

/-- A spacetime field with the full spatial carrier has measurable sections almost everywhere. -/
theorem ae_aemeasurable_spatial_section
    {d : ℕ} (I : Set ℝ) (u : SpaceTime d → ℝ)
    (hu : AEStronglyMeasurable u (volume.restrict (I ×ˢ univ))) :
    ∀ᵐ t ∂volume.restrict I, AEMeasurable (fun x => u (t, x)) volume := by
  let v := hu.mk u
  have hv : Measurable v := hu.measurable_mk
  have he := ae_slices_of_ae_spacetime_restrict hu.ae_eq_mk
  filter_upwards [he] with t ht
  rw [Measure.restrict_univ] at ht
  have hEq : (fun x => u (t, x)) =ᵐ[volume] (fun x => v (t, x)) := ht
  have hv' : Measurable (fun x : Space d => v (t, x)) :=
    hv.comp (measurable_const.prodMk measurable_id)
  exact hv'.aemeasurable.congr hEq.symm

/-- The pointwise comparison tail estimate applies on the original time
carrier under the actual weak measurability and section bounds. -/
theorem frozen_comparison_tail_from_parent_data_ae
    {d : ℕ} (hd : 0 < d) {s σ R A T F : ℝ}
    (hs : 0 < s) (hσ : 0 ≤ σ) (hR : 0 < R) (hA : 0 ≤ A) (hT : 0 ≤ T) (hF : 0 ≤ F)
    (x₀ : Space d) (hx₀ : x₀ ∈ ball (0 : Space d) (1 / 2))
    (I : Set ℝ) (u w : SpaceTime d → ℝ)
    (hu : AEStronglyMeasurable u (volume.restrict (I ×ˢ univ)))
    (hw : AEStronglyMeasurable w (volume.restrict (I ×ˢ univ)))
    (hZero : ∀ t y, y ∉ ball x₀ R → w (t, y) = 0)
    (hLp : ∀ᵐ t ∂volume.restrict I,
      eLpNorm (fun y => w (t, y)) 2 (volume.restrict (ball x₀ R)) ≤ ENNReal.ofReal A)
    (hModified : ∀ᵐ t ∂volume.restrict I,
      modifiedTail s σ (ball 0 1) (R / 16) x₀ u t ≤ ENNReal.ofReal T)
    (hFar : ∀ᵐ t ∂volume.restrict I, tail s 1 (0 : Space d) u t ≤ ENNReal.ofReal F) :
    let V := (volume : Measure (Space d)).real (ball 0 1)
    ∀ᵐ t ∂volume.restrict I,
      tail s (R / 2) x₀ (fun z => u z - w z) t ≤
        ENNReal.ofReal ((8 : ℝ) ^ (2 * s - σ) * T +
          ((R / 2) ^ (2 * s) * (2 : ℝ) ^ ((d : ℝ) + 2 * s)) * F +
          (2 : ℝ) ^ d * V ^ (1 / 2 : ℝ) * R ^ (-(d : ℝ) / 2) * A) := by
  intro V
  filter_upwards [ae_aemeasurable_spatial_section I u hu, ae_aemeasurable_spatial_section I w hw,
    hLp, hModified, hFar] with t hut hwt hLpt hModt hFt
  exact frozen_comparison_tail_from_parent_data hd hs hσ hR hA hT hF x₀ hx₀ u w t hut hwt
    (hZero t) hLpt hModt hFt

end MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications
