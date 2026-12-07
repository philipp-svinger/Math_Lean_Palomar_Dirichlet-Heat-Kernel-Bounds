/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.CampanatoSectionDecay

/-! The original quotient means appearing in all annuli of the ordinary tail. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Metric Set
open scoped ENNReal

/-- The measured section estimate gives the true local mass decay and
the mean differences at arbitrary smaller radii. The parent mean stays
the actual mean on the full original cylinder. -/
theorem homogeneous_quotient_mean_control_exists
    {d : ℕ} (hd : 0 < d) {s ε b A : ℝ} (hs : 0 < s) (hε : 0 < ε) (hb : 0 < b) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (Ω : Set (Space d)) (t₀ : ℝ) (x₀ : Space d) (R : ℝ), 0 < R →
      ∀ (q : SpaceTime d → ℝ) (X : ℝ), 0 ≤ X →
        let p := (d : ℝ) + 2 * s
        let Q (r : ℝ) := centeredCylinder s Ω t₀ x₀ r
        let m (r : ℝ) := cylinderAverage s Ω t₀ x₀ r q
        IntegrableOn q (Q R) volume →
        (∀ r : ℝ, 0 < r → r ≤ R →
          b * r ^ p ≤ (volume : Measure (SpaceTime d)).real (Q r)) →
        (∫ z in Q R, |q z - m R|) ≤ X →
        (∀ r : ℝ, 0 < r → r ≤ R / 16 →
          ∀ᵐ t ∂volume.restrict (backwardInterval s t₀ r),
            (∫ x in Ω ∩ ball x₀ r, |q (t, x) - m r|) ≤
              A * r ^ (-(2 * s)) * (r / R) ^ (p + ε) * X) →
        (∀ r : ℝ, 0 < r → r ≤ R / 16 →
          (∫ z in Q r, |q z - m r|) ≤ A * (r / R) ^ (p + ε) * X) ∧
        (∀ r : ℝ, 0 < r → r ≤ R / 16 → |m r - m R| ≤ C * R ^ (-p) * X) ∧
        ∀ r ρ : ℝ, 0 < ρ → ρ ≤ r → r ≤ R / 16 →
          |m ρ - m r| ≤ C * R ^ (-p) * (r / R) ^ ε * X := by
  obtain ⟨B, hB, hLimit⟩ := campanato_single_center_mean_limit_exists hd hs hε hb
  let p := (d : ℝ) + 2 * s
  let L := (b * (1 / 16 : ℝ) ^ p)⁻¹
  let C := 2 * B * A + L
  have hL : 0 < L := by dsimp only [L]; positivity
  have hBpos : 0 < 2 * B * A := by positivity
  refine ⟨C, add_pos hBpos hL, ?_⟩
  intro Ω t₀ x₀ R hR q X hX p' Q m hq hDensity hParent hSections
  let r₀ := R / 16
  let M := A * R ^ (-(p + ε)) * X
  have hr₀ : 0 < r₀ := by dsimp only [r₀]; positivity
  have hr₀R : r₀ ≤ R := by dsimp only [r₀]; linarith only [hR]
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  have hLocalInt (r : ℝ) (hr : 0 < r) (hrR : r ≤ R) : IntegrableOn q (Q r) volume :=
    hq.mono_set (centeredCylinder_mono hs hr hrR)
  have hAbs (r : ℝ) (hr : 0 < r) (hrR : r ≤ r₀) :
      (∫ z in Q r, |q z - m r|) ≤ A * (r / R) ^ (p + ε) * X := by
    have h := cylinder_integral_abs_sub_le_of_section_bound hr Ω x₀ q (m r) _
      (hLocalInt r hr (hrR.trans hr₀R)) (hSections r hr hrR)
    refine h.trans_eq ?_
    have he : r ^ (2 * s) * r ^ (-(2 * s)) = 1 := by
      rw [← Real.rpow_add hr, add_neg_cancel, Real.rpow_zero]
    calc
      _ = A * (r / R) ^ (p + ε) * X * (r ^ (2 * s) * r ^ (-(2 * s))) := by ring
      _ = _ := by rw [he, mul_one]
  have hOsc (r : ℝ) (hr : 0 < r) (hrR : r ≤ r₀) :
      (∫ z in Q r, |q z - m r|) ≤ M * r ^ (p + ε) := by
    apply (hAbs r hr hrR).trans_eq
    dsimp only [M]
    rw [Real.div_rpow hr.le hR.le, Real.rpow_neg hR.le]
    ring
  obtain ⟨a, hMean⟩ := hLimit Ω t₀ x₀ r₀ hr₀ q M hM (hLocalInt r₀ hr₀ hr₀R)
    (fun r hr hrR => hDensity r hr (hrR.trans hr₀R)) hOsc
  have hDelta (r ρ : ℝ) (hρ : 0 < ρ) (hρr : ρ ≤ r) (hrR : r ≤ r₀) :
      |m ρ - m r| ≤ (2 * B * A) * R ^ (-p) * (r / R) ^ ε * X := by
    have hr := hρ.trans_le hρr
    have hPower := Real.rpow_le_rpow hρ.le hρr hε.le
    have hρBound := (hMean ρ hρ (hρr.trans hrR)).trans
      (mul_le_mul_of_nonneg_left hPower (by positivity))
    calc
      _ ≤ |m ρ - a| + |a - m r| := abs_sub_le _ _ _
      _ ≤ B * M * r ^ ε + B * M * r ^ ε := by
        rw [abs_sub_comm (m ρ) a]
        exact add_le_add hρBound (hMean r hr hrR)
      _ = _ := by
        dsimp only [M]
        rw [show -(p + ε) = -p + -ε by ring, Real.rpow_add hR,
          Real.div_rpow hr.le hR.le, Real.rpow_neg hR.le ε]
        ring
  have hParentDiff : |m r₀ - m R| ≤ L * R ^ (-p) * X := by
    have hKernel : (∫ z in Q R, |q z - m R|) ≤ (R ^ (-p) * X) * R ^ (p + 0) := by
      refine hParent.trans_eq ?_
      rw [add_zero]
      have he : R ^ (-p) * R ^ p = 1 := by
        rw [← Real.rpow_add hR, neg_add_cancel, Real.rpow_zero]
      rw [mul_right_comm, he, one_mul]
    have hh := campanato_nested_mean_bound hd s hs Ω t₀ x₀ q r₀ R b (R ^ (-p) * X) 0
      hr₀ hr₀R hb hq (hDensity r₀ hr₀ hr₀R) hKernel
    have hP : 0 < b * r₀ ^ p := mul_pos hb (Real.rpow_pos_of_pos hr₀ _)
    apply le_of_mul_le_mul_left _ hP
    refine hh.trans_eq ?_
    change R ^ (-p) * X * R ^ (p + 0) = (b * r₀ ^ p) * (L * R ^ (-p) * X)
    have hR0 : r₀ = (1 / 16 : ℝ) * R := by dsimp only [r₀]; ring
    rw [add_zero, hR0, Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 1 / 16) hR.le]
    dsimp only [L]
    field_simp [hb.ne', (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 16) p).ne']
  refine ⟨hAbs, ?_, ?_⟩
  · intro r hr hrR
    have hSmall := hDelta r₀ r hr hrR le_rfl
    have hOne : (r₀ / R) ^ ε ≤ 1 :=
      Real.rpow_le_one (div_nonneg hr₀.le hR.le) ((div_le_one hR).mpr hr₀R) hε.le
    calc
      _ ≤ |m r - m r₀| + |m r₀ - m R| := abs_sub_le _ _ _
      _ ≤ (2 * B * A) * R ^ (-p) * (r₀ / R) ^ ε * X + L * R ^ (-p) * X :=
        add_le_add hSmall hParentDiff
      _ ≤ (2 * B * A) * R ^ (-p) * 1 * X + L * R ^ (-p) * X :=
        add_le_add_left (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hOne (by positivity)) hX) _
      _ = _ := by dsimp only [C]; ring
  · intro r ρ hρ hρr hrR
    have hr := hρ.trans_le hρr
    exact (hDelta r ρ hρ hρr hrR).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right hL.le) (by positivity)) (by positivity)) hX)

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic

end
