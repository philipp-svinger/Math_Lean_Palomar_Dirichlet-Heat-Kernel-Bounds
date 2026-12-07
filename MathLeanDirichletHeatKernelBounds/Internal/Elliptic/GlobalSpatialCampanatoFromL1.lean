/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.SpatialCampanatoHolder
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.RadialIntegrals
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.CylinderAverages

/-! The Campanato estimate with a linear global mass bound for the supplied
continuous representative. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

/-- The error between the actual continuous value and a ball mean is
the sum of the genuine dyadic mean errors on that same ball. -/
theorem spatial_campanato_value_mean_bound_at_radius
    {d : ℕ} (hd : 0 < d) {β : ℝ} (hβ : 0 < β)
    (f : Space d → ℝ) (x : Space d) (hf : ContinuousAt f x)
    (R L : ℝ) (hR : 0 < R) (hL : 0 ≤ L) (hi : IntegrableOn f (ball x R) volume)
    (hOsc : ∀ r : ℝ, 0 < r → r ≤ R →
      (∫ y in ball x r, |f y - (⨍ z in ball x r, f z)|) ≤ L * r ^ ((d : ℝ) + β)) :
    |f x - (⨍ y in ball x R, f y)| ≤
      (L / (((volume : Measure (Space d)).real (ball (0 : Space d) 1)) * (1 / 2 : ℝ) ^ d)) *
        R ^ β / (1 - (1 / 2 : ℝ) ^ β) := by
  let V := (volume : Measure (Space d)).real (ball (0 : Space d) 1)
  have hV : 0 < V := unit_ball_volume_real_pos hd
  let r (n : ℕ) := (1 / 2 : ℝ) ^ n * R
  let a (n : ℕ) := ⨍ y in ball x (r n), f y
  let q := (1 / 2 : ℝ) ^ β
  let P := L / (V * (1 / 2 : ℝ) ^ d) * R ^ β
  have hq₀ : 0 ≤ q := (Real.rpow_pos_of_pos (by norm_num) _).le
  have hq₁ : q < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hβ
  have hP : 0 ≤ P := by dsimp only [P]; positivity
  have hr (n : ℕ) : 0 < r n := mul_pos (pow_pos (by norm_num) n) hR
  have hrR (n : ℕ) : r n ≤ R := mul_le_of_le_one_left hR.le
    (pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num))
  have hInt (n : ℕ) : IntegrableOn f (ball x (r n)) volume :=
    hi.mono_set (ball_subset_ball (hrR n))
  have hScale (n : ℕ) : (r n) ^ β = q ^ n * R ^ β := by
    dsimp only [r, q]
    rw [Real.mul_rpow (pow_nonneg (by norm_num) _) hR.le,
      ← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 1 / 2),
      ← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    congr 1
    ring_nf
  have hDiff (n : ℕ) : |a (n + 1) - a n| ≤ P * q ^ n := by
    have hStep : r (n + 1) = (1 / 2 : ℝ) * r n := by dsimp only [r]; rw [pow_succ]; ring
    have hSub : r (n + 1) ≤ r n := by rw [hStep]; linarith only [hr n]
    have h := spatial_campanato_nested_means hd f x x (r (n + 1)) (r n) L β
      (hr _) (hr _) (ball_subset_ball hSub) (hInt n) (hOsc (r n) (hr n) (hrR n))
    change (r (n + 1) ^ d * V) * |a (n + 1) - a n| ≤ L * (r n) ^ ((d : ℝ) + β) at h
    have hEq : (r (n + 1) ^ d * V) * (L / (V * (1 / 2 : ℝ) ^ d) * (r n) ^ β) =
        L * (r n) ^ ((d : ℝ) + β) := by
      rw [hStep, mul_pow, Real.rpow_add (hr n), Real.rpow_natCast]
      field_simp [hV.ne', (pow_pos (by norm_num : (0 : ℝ) < 1 / 2) d).ne']
    rw [← hEq] at h
    have h' := (mul_le_mul_iff_right₀ (mul_pos (pow_pos (hr _) _) hV)).1 h
    rw [hScale] at h'
    exact h'.trans_eq (by dsimp only [P]; ring)
  obtain ⟨b, hbLim, hb⟩ := geometric_increment_limit q P a hq₀ hq₁ hP hDiff
  have hrLim : Tendsto r atTop (𝓝 0) := by
    simpa only [r, zero_mul] using
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num)).mul_const R)
  have hTrue := spatial_ball_average_tendsto_of_continuousAt f x hf r hr hrLim hInt
  have hbEq : b = f x := tendsto_nhds_unique hbLim hTrue
  have h := hb 0
  rw [hbEq] at h
  simpa [a, r, P, V, q, abs_sub_comm] using h

/-- Uniform local oscillation and a global L¹ budget give the full
pointwise Hölder estimate for the actual continuous function. -/
theorem global_spatial_holder_of_l1_oscillation_exists
    {d : ℕ} (hd : 0 < d) {β R : ℝ} (hβ : 0 < β) (hR : 0 < R) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : Space d → ℝ, Continuous f → Integrable f volume →
      ∀ L N : ℝ, 0 ≤ L → 0 ≤ N →
      (∫ x : Space d, |f x|) ≤ N →
      (∀ (x : Space d) (r : ℝ), 0 < r → r ≤ R →
        (∫ y in ball x r, |f y - (⨍ z in ball x r, f z)|) ≤ L * r ^ ((d : ℝ) + β)) →
      ∀ x y : Space d, |f x - f y| ≤ C * (L + N) * ‖x - y‖ ^ β := by
  let V := (volume : Measure (Space d)).real (ball (0 : Space d) 1)
  have hV : 0 < V := unit_ball_volume_real_pos hd
  have hq : 0 < 1 - (1 / 2 : ℝ) ^ β :=
    sub_pos.mpr (Real.rpow_lt_one (by norm_num) (by norm_num) hβ)
  let P := (V * (1 / 2 : ℝ) ^ d)⁻¹ / (1 - (1 / 2 : ℝ) ^ β)
  let Q := (4 : ℝ) ^ ((d : ℝ) + β) / V
  let A := P * R ^ β + (R ^ d * V)⁻¹
  let C := 2 * (P + Q) + (2 * A) / (R / 4) ^ β
  have hP : 0 < P := by dsimp only [P]; positivity
  have hQ : 0 < Q := by dsimp only [Q]; positivity
  have hA : 0 < A := by dsimp only [A]; positivity
  refine ⟨C, by dsimp only [C]; positivity, ?_⟩
  intro f hf hi L N hL hN hMass hOsc
  have hMean (x : Space d) (r : ℝ) (hr : 0 < r) (hrR : r ≤ R) :
      |f x - (⨍ y in ball x r, f y)| ≤ P * L * r ^ β := by
    have h := spatial_campanato_value_mean_bound_at_radius hd hβ f x hf.continuousAt
      r L hr hL hi.integrableOn (fun t ht htR => hOsc x t ht (htR.trans hrR))
    exact h.trans_eq (by dsimp only [P, V]; ring)
  have hSup (x : Space d) : |f x| ≤ A * (L + N) := by
    let μ : Measure (Space d) := volume.restrict (ball x R)
    let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr measure_ball_ne_top
    let : NeZero μ := ⟨by
      rw [ne_eq, Measure.restrict_eq_zero]
      exact (measure_ball_pos _ _ hR).ne'⟩
    let a := ⨍ y, f y ∂μ
    have h := abs_average_sub_le_average_abs μ f hi.integrableOn 0
    simp only [sub_zero] at h
    rw [average_eq μ (fun y => |f y|), smul_eq_mul, measureReal_restrict_apply_univ,
      ball_volume_real_eq_radius_pow hd x hR] at h
    have hLocal : (∫ y in ball x R, |f y|) ≤ N :=
      (setIntegral_le_integral hi.abs (Eventually.of_forall fun _ => abs_nonneg _)).trans hMass
    have ha := h.trans (mul_le_mul_of_nonneg_left hLocal (inv_nonneg.mpr (by positivity)))
    calc
      |f x| ≤ |f x - a| + |a| := by simpa only [sub_add_cancel] using abs_add_le (f x - a) a
      _ ≤ P * L * R ^ β + (R ^ d * V)⁻¹ * N := add_le_add (hMean x R hR le_rfl) ha
      _ ≤ (P * R ^ β) * (L + N) + (R ^ d * V)⁻¹ * (L + N) := by
        rw [mul_assoc P L (R ^ β), mul_comm L (R ^ β), ← mul_assoc]
        exact add_le_add (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hN) (by positivity))
          (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hL) (by positivity))
      _ = _ := by dsimp only [A]; ring
  intro x y
  by_cases hxy : x = y
  · subst y
    simp [Real.zero_rpow hβ.ne']
  let r := ‖x - y‖
  have hr : 0 < r := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have hrp : 0 ≤ r ^ β := Real.rpow_nonneg hr.le _
  by_cases hrR : 4 * r ≤ R
  · have hrR' : r ≤ R := by linarith only [hrR, hr]
    let ax := ⨍ z in ball x r, f z
    let ay := ⨍ z in ball y r, f z
    let a := ⨍ z in ball x (4 * r), f z
    have hSub : ball y r ⊆ ball x (4 * r) := by
      apply ball_subset_ball'
      have hDist : dist y x = r := by rw [dist_comm, dist_eq_norm]
      rw [hDist]
      linarith only [hr]
    have hFactor : (r ^ d * V) * (Q * L * r ^ β) = L * (4 * r) ^ ((d : ℝ) + β) := by
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) hr.le, Real.rpow_add hr, Real.rpow_natCast]
      dsimp only [Q]
      field_simp [hV.ne']
    have hCommon (w : Space d) (hw : ball w r ⊆ ball x (4 * r)) :
        |(⨍ y in ball w r, f y) - a| ≤ Q * L * r ^ β := by
      have h := spatial_campanato_nested_means hd f w x r (4 * r) L β hr (by positivity) hw
        hi.integrableOn (hOsc x (4 * r) (by positivity) hrR)
      change (r ^ d * V) * |(⨍ y in ball w r, f y) - a| ≤ _ at h
      rw [← hFactor] at h
      exact (mul_le_mul_iff_right₀ (mul_pos (pow_pos hr _) hV)).1 h
    have hXm : |f x - ax| ≤ P * L * r ^ β := hMean x r hr hrR'
    have hYm : |f y - ay| ≤ P * L * r ^ β := hMean y r hr hrR'
    have hXa : |ax - a| ≤ Q * L * r ^ β := hCommon x (ball_subset_ball (by linarith only [hr]))
    have hYa : |ay - a| ≤ Q * L * r ^ β := hCommon y hSub
    have hTri : |f x - f y| ≤ |f x - ax| + |ax - a| + |ay - a| + |f y - ay| := by
      have h := abs_sub_le (f x) a (f y)
      have hx := abs_sub_le (f x) ax a
      have hy := abs_sub_le (f y) ay a
      rw [abs_sub_comm a (f y)] at h
      linarith only [h, hx, hy]
    calc
      _ ≤ 2 * (P + Q) * L * r ^ β := by linarith only [hTri, hXm, hYm, hXa, hYa]
      _ ≤ C * (L + N) * r ^ β := mul_le_mul_of_nonneg_right
        (mul_le_mul (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_right hN)
          hL (by dsimp only [C]; positivity)) hrp
  · have hrFar : R / 4 ≤ r := by linarith only [lt_of_not_ge hrR]
    have hRP : 0 < (R / 4) ^ β := Real.rpow_pos_of_pos (div_pos hR (by norm_num)) _
    have hFar : (R / 4) ^ β ≤ r ^ β := Real.rpow_le_rpow (by positivity) hrFar hβ.le
    have hScale : 2 * A ≤ ((2 * A) / (R / 4) ^ β) * r ^ β := by
      calc
        _ = ((2 * A) / (R / 4) ^ β) * (R / 4) ^ β := (div_mul_cancel₀ _ hRP.ne').symm
        _ ≤ _ := mul_le_mul_of_nonneg_left hFar (by positivity)
    calc
      _ ≤ |f x| + |f y| := abs_sub _ _
      _ ≤ A * (L + N) + A * (L + N) := add_le_add (hSup x) (hSup y)
      _ = 2 * A * (L + N) := by ring
      _ ≤ (((2 * A) / (R / 4) ^ β) * r ^ β) * (L + N) :=
        mul_le_mul_of_nonneg_right hScale (add_nonneg hL hN)
      _ ≤ C * (L + N) * r ^ β := by
        rw [mul_right_comm]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (add_nonneg hL hN))
            hrp

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic
