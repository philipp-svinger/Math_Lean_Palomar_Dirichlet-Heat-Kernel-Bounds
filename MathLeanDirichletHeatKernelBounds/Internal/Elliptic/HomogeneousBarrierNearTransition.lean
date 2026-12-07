/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.CylinderAverages
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.SectionMeanOscillation

/-! Restriction of the near-boundary estimate to the adjacent depth range. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Metric Set
open scoped ENNReal

/-- The estimate at radius `4 * ρ` applies to the actual smaller spacetime
mean. This covers every child whose depth is at most four child radii,
using the near-boundary branch on its enlarged cap. -/
theorem ae_quotient_campanato_of_near_enlargement
    {d : ℕ} {s ε t₀ R ρ C X : ℝ} (hs : 0 < s) (hρ : 0 < ρ) (hρR : ρ ≤ R / 16)
    (Ω : Set (Space d)) (hΩ : IsOpen Ω)
    (x₀ : Space d) (hx₀ : x₀ ∈ Ω) (hDepth : boundaryDistance Ω x₀ ≤ 4 * ρ)
    (q : SpaceTime d → ℝ) (hq : IntegrableOn q (centeredCylinder s Ω t₀ x₀ R) volume)
    (hNear : ∀ r : ℝ, 0 < r → r ≤ R / 4 → boundaryDistance Ω x₀ ≤ r →
      ∀ᵐ t ∂volume.restrict (backwardInterval s t₀ r),
        (∫ x in Ω ∩ ball x₀ r, |q (t, x) - cylinderAverage s Ω t₀ x₀ r q|) ≤
          C * r ^ (-(2 * s)) * (r / R) ^ ((d : ℝ) + 2 * s + ε) * X) :
    ∀ᵐ t ∂volume.restrict (backwardInterval s t₀ ρ),
      (∫ x in Ω ∩ ball x₀ ρ, |q (t, x) - cylinderAverage s Ω t₀ x₀ ρ q|) ≤
        (2 * (4 : ℝ) ^ ((d : ℝ) + ε) * C) * ρ ^ (-(2 * s)) *
          (ρ / R) ^ ((d : ℝ) + 2 * s + ε) * X := by
  let p := (d : ℝ) + 2 * s
  let r := 4 * ρ
  let I := backwardInterval s t₀ ρ
  let J := backwardInterval s t₀ r
  let D := Ω ∩ ball x₀ ρ
  let E := Ω ∩ ball x₀ r
  have hr : 0 < r := by dsimp only [r]; positivity
  have hR : 0 < R := by linarith only [hρ, hρR]
  have hrR : r ≤ R / 4 := by dsimp only [r]; linarith only [hρR]
  have hρr : ρ ≤ r := by dsimp only [r]; linarith only [hρ]
  have hI : I ⊆ J := backwardInterval_subset
    (sub_le_sub_left (Real.rpow_le_rpow hρ.le hρr (by positivity)) _) le_rfl
  have hD : D ⊆ E := inter_subset_inter_right Ω (ball_subset_ball hρr)
  have hIp : (volume : Measure ℝ) I ≠ 0 :=
    isOpen_Ioo.measure_ne_zero _ (nonempty_Ioo.mpr
      (sub_lt_self _ (Real.rpow_pos_of_pos hρ _)))
  have hIf : (volume : Measure ℝ) I ≠ ∞ := measure_Ioo_lt_top.ne
  have hDp : (volume : Measure (Space d)) D ≠ 0 :=
    (hΩ.inter isOpen_ball).measure_ne_zero _ ⟨x₀, hx₀, mem_ball_self hρ⟩
  have hEf : (volume : Measure (Space d)) E ≠ ∞ :=
    ((measure_mono (show E ⊆ ball x₀ r from inter_subset_right)).trans_lt measure_ball_lt_top).ne
  have hQr : J ×ˢ E ⊆ centeredCylinder s Ω t₀ x₀ R :=
    centeredCylinder_mono hs hr (hrR.trans (by linarith only [hR]))
  have h := ae_integral_abs_sub_spacetime_average_le_twice_of_subset hI hD hIp hIf hDp hEf
    q (hq.mono_set hQr) (cylinderAverage s Ω t₀ x₀ r q) _ (hNear r hr hrR hDepth)
  have hScale : r ^ (-(2 * s)) * (r / R) ^ (p + ε) =
      (4 : ℝ) ^ ((d : ℝ) + ε) * (ρ ^ (-(2 * s)) * (ρ / R) ^ (p + ε)) := by
    have hCoeff : (4 : ℝ) ^ (-(2 * s)) * (4 : ℝ) ^ (p + ε) = (4 : ℝ) ^ ((d : ℝ) + ε) := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 4)]
      congr 1
      dsimp only [p]
      ring
    dsimp only [r]
    rw [mul_div_assoc, Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) hρ.le,
      Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) (div_nonneg hρ.le hR.le), ← hCoeff]
    ring
  filter_upwards [h] with t ht
  calc
    _ ≤ 2 * (C * r ^ (-(2 * s)) * (r / R) ^ (p + ε) * X) := ht
    _ = _ := by
      rw [mul_assoc C, hScale]
      ring

/-- A larger near-boundary cap gives the target power on its smaller
comparable radii, with their own actual spacetime means. -/
theorem ae_quotient_campanato_of_comparable_cap
    {d : ℕ} {s ε t₀ R ρ r C X L : ℝ}
    (hs : 0 < s) (hε : 0 ≤ ε) (hR : 0 < R) (hρ : 0 < ρ)
    (hρr : ρ ≤ r) (hrR : r ≤ R) (hL : 0 ≤ L) (hratio : r ≤ L * ρ)
    (hC : 0 ≤ C) (hX : 0 ≤ X)
    (Ω : Set (Space d)) (hΩ : IsOpen Ω) (x₀ : Space d) (hx₀ : x₀ ∈ Ω)
    (q : SpaceTime d → ℝ) (hq : IntegrableOn q (centeredCylinder s Ω t₀ x₀ R) volume)
    (hBound : ∀ᵐ t ∂volume.restrict (backwardInterval s t₀ r),
      (∫ x in Ω ∩ ball x₀ r, |q (t, x) - cylinderAverage s Ω t₀ x₀ r q|) ≤
        C * r ^ (-(2 * s)) * (r / R) ^ ((d : ℝ) + 2 * s + ε) * X) :
    ∀ᵐ t ∂volume.restrict (backwardInterval s t₀ ρ),
      (∫ x in Ω ∩ ball x₀ ρ, |q (t, x) - cylinderAverage s Ω t₀ x₀ ρ q|) ≤
        (2 * L ^ ((d : ℝ) + ε) * C) * ρ ^ (-(2 * s)) * (ρ / R) ^ ((d : ℝ) + 2 * s + ε) * X := by
  let p := (d : ℝ) + 2 * s
  let I := backwardInterval s t₀ ρ
  let J := backwardInterval s t₀ r
  let D := Ω ∩ ball x₀ ρ
  let E := Ω ∩ ball x₀ r
  have hr : 0 < r := hρ.trans_le hρr
  have hI : I ⊆ J := backwardInterval_subset
    (sub_le_sub_left (Real.rpow_le_rpow hρ.le hρr (by positivity)) _) le_rfl
  have hD : D ⊆ E := inter_subset_inter_right Ω (ball_subset_ball hρr)
  have hIp : (volume : Measure ℝ) I ≠ 0 :=
    isOpen_Ioo.measure_ne_zero _ (nonempty_Ioo.mpr (sub_lt_self _ (Real.rpow_pos_of_pos hρ _)))
  have hIf : (volume : Measure ℝ) I ≠ ∞ := measure_Ioo_lt_top.ne
  have hDp : (volume : Measure (Space d)) D ≠ 0 :=
    (hΩ.inter isOpen_ball).measure_ne_zero _ ⟨x₀, hx₀, mem_ball_self hρ⟩
  have hEf : (volume : Measure (Space d)) E ≠ ∞ :=
    ((measure_mono (show E ⊆ ball x₀ r from inter_subset_right)).trans_lt measure_ball_lt_top).ne
  have hQr : J ×ˢ E ⊆ centeredCylinder s Ω t₀ x₀ R := centeredCylinder_mono hs hr hrR
  have hMain := ae_integral_abs_sub_spacetime_average_le_twice_of_subset hI hD hIp hIf hDp hEf
    q (hq.mono_set hQr) (cylinderAverage s Ω t₀ x₀ r q) _ hBound
  have hScale (a : ℝ) (ha : 0 < a) :
      a ^ (-(2 * s)) * (a / R) ^ (p + ε) = a ^ ((d : ℝ) + ε) * R ^ (-(p + ε)) := by
    rw [Real.div_rpow ha.le hR.le, div_eq_mul_inv, ← mul_assoc, ← Real.rpow_add ha,
      Real.rpow_neg hR.le]
    congr 2
    dsimp only [p]
    ring
  have hPow : r ^ ((d : ℝ) + ε) ≤ L ^ ((d : ℝ) + ε) * ρ ^ ((d : ℝ) + ε) := by
    rw [← Real.mul_rpow hL hρ.le]
    exact Real.rpow_le_rpow hr.le hratio (by positivity)
  filter_upwards [hMain] with t ht
  calc
    _ ≤ 2 * (C * r ^ (-(2 * s)) * (r / R) ^ (p + ε) * X) := ht
    _ = (2 * C * R ^ (-(p + ε)) * X) * r ^ ((d : ℝ) + ε) := by rw [mul_assoc C, hScale _ hr]; ring
    _ ≤ (2 * C * R ^ (-(p + ε)) * X) * (L ^ ((d : ℝ) + ε) * ρ ^ ((d : ℝ) + ε)) :=
      mul_le_mul_of_nonneg_left hPow (by positivity)
    _ = _ := by
      rw [mul_assoc (2 * L ^ ((d : ℝ) + ε) * C), hScale _ hρ]
      ring

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic

end
