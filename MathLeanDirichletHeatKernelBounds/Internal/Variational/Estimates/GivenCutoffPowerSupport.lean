/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.EnergyCutoff

/-! Geometric support and L² leaves for an arbitrary nested cutoff. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory MeasureTheory.Measure Set
open MathLeanDirichletHeatKernelBounds.Internal

variable {d : ℕ}

private theorem givenCutoff_eq_zero_of_not_mem_outer
    (x₀ : Space d) {R : ℝ} (hR : 0 < R) (eta : Space d → ℝ)
    (hsupport : Function.support eta ⊆ Metric.ball x₀ (R / 2))
    {x : Space d} (hx : x ∉ Metric.ball x₀ (2 * R)) : eta x = 0 := by
  by_contra hne
  have hxSupport : x ∈ Function.support eta := by
    change eta x ≠ 0
    exact hne
  have hxInner := hsupport hxSupport
  have hxInner' : dist x x₀ < R / 2 := hxInner
  have hxOuter' : dist x x₀ < 2 * R := by linarith
  exact hx (by simpa only [Metric.mem_ball] using hxOuter')

/-- The cutoff product is pointwise dominated by the local indicator. -/
theorem givenCutoff_mul_indicator_sq_le
    (x₀ : Space d) {R : ℝ} (hR : 0 < R) (eta : Space d → ℝ)
    (hrange : ∀ x, eta x ∈ Icc (0 : ℝ) 1)
    (hsupport : Function.support eta ⊆ Metric.ball x₀ (R / 2))
    (G : Space d → ℝ) (x : Space d) :
    (eta x * G x) ^ 2 ≤
      ((Metric.ball x₀ (2 * R)).indicator G x) ^ 2 := by
  let B : Set (Space d) := Metric.ball x₀ (2 * R)
  by_cases hx : x ∈ B
  · have hηsq : eta x ^ 2 ≤ 1 := by
      rcases hrange x with ⟨hη0, hη1⟩
      nlinarith
    calc
      (eta x * G x) ^ 2 = eta x ^ 2 * (G x) ^ 2 := by ring
      _ ≤ 1 * (G x) ^ 2 :=
        mul_le_mul_of_nonneg_right hηsq (sq_nonneg (G x))
      _ = (B.indicator G x) ^ 2 := by
        rw [Set.indicator_of_mem hx, one_mul]
  · have hηx := givenCutoff_eq_zero_of_not_mem_outer x₀ hR eta hsupport hx
    simp [B, hx, hηx]

/-- A point crossing the outer ball sees only the exterior radial kernel. -/
theorem givenCutoff_gagliardo_sq_cross_le
    (s : ℝ) (x₀ : Space d) {R delta : ℝ}
    (hR : 0 < R) (hdelta : 0 < delta) (hdeltaR : delta ≤ R)
    (eta : Space d → ℝ) (hrange : ∀ z, eta z ∈ Icc (0 : ℝ) 1)
    (hsupport : Function.support eta ⊆ Metric.ball x₀ (R / 2))
    (G : Space d → ℝ) (x y : Space d)
    (hx : x ∈ Metric.ball x₀ (2 * R))
    (hy : y ∉ Metric.ball x₀ (2 * R)) :
    (gagliardoDifference s (fun z => eta z * G z) (x, y)) ^ 2 ≤
      ((Metric.ball x₀ (2 * R)).indicator G x) ^ 2 *
        cutoffEnergyRadialMajorant s delta (x - y) := by
  let B : Set (Space d) := Metric.ball x₀ (2 * R)
  have hxy : x ≠ y := by
    intro h
    subst y
    exact hy hx
  have hηy : eta y = 0 :=
    givenCutoff_eq_zero_of_not_mem_outer x₀ hR eta hsupport hy
  by_cases hηx : eta x = 0
  · calc
      (gagliardoDifference s (fun z => eta z * G z) (x, y)) ^ 2 = 0 := by
        simp [gagliardoDifference, hηx, hηy]
      _ ≤ (B.indicator G x) ^ 2 *
          cutoffEnergyRadialMajorant s delta (x - y) :=
        mul_nonneg (sq_nonneg _) (cutoffEnergyRadialMajorant_nonneg s delta _)
  · have hxSupport : x ∈ Function.support eta := by
      change eta x ≠ 0
      exact hηx
    have hxInner := hsupport hxSupport
    have hxInner' : dist x x₀ < R / 2 := hxInner
    have hyOuter : 2 * R ≤ dist y x₀ := le_of_not_gt hy
    have htri : dist y x₀ ≤ dist y x + dist x x₀ := dist_triangle y x x₀
    have hyx : dist y x = ‖x - y‖ := by
      rw [dist_eq_norm, show y - x = -(x - y) by abel, norm_neg]
    have hgap : R ≤ ‖x - y‖ := by
      have htri' : 2 * R ≤ dist y x + dist x x₀ := hyOuter.trans htri
      rw [hyx] at htri'
      linarith
    have hfar : delta ≤ ‖x - y‖ := hdeltaR.trans hgap
    have hnorm : 0 < ‖x - y‖ :=
      norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
    let q : ℝ := (d : ℝ) + 2 * s
    have hden : 0 < ‖x - y‖ ^ q := Real.rpow_pos_of_pos hnorm q
    have hnum := givenCutoff_mul_indicator_sq_le
      x₀ hR eta hrange hsupport G x
    rw [gagliardoDifference_sq]
    simp only [hηy, zero_mul, sub_zero]
    calc
      (eta x * G x) ^ 2 / ‖x - y‖ ^ q ≤
          (B.indicator G x) ^ 2 / ‖x - y‖ ^ q :=
        div_le_div_of_nonneg_right hnum hden.le
      _ = (B.indicator G x) ^ 2 *
          cutoffEnergyRadialMajorant s delta (x - y) := by
        rw [cutoffEnergyRadialMajorant_far s hdelta hfar]
        rw [show -(d : ℝ) - 2 * s = -q by dsimp [q]; ring,
          Real.rpow_neg hnorm.le]
        ring

/-- A measurable nested cutoff globalizes local L² without global measurability
of its input. -/
theorem givenCutoff_mul_memLp_of_ball
    (x₀ : Space d) {R : ℝ} (hR : 0 < R) (eta : Space d → ℝ)
    (hηmeas : Measurable eta)
    (hrange : ∀ x, eta x ∈ Icc (0 : ℝ) 1)
    (hsupport : Function.support eta ⊆ Metric.ball x₀ (R / 2))
    (G : Space d → ℝ)
    (hG : MemLp G 2
      ((volume : Measure (Space d)).restrict (Metric.ball x₀ (2 * R)))) :
    MemLp (fun x => eta x * G x) 2 (volume : Measure (Space d)) := by
  let B : Set (Space d) := Metric.ball x₀ (2 * R)
  have hB : MeasurableSet B := by
    dsimp [B]
    exact Metric.isOpen_ball.measurableSet
  have hGglobal : MemLp (B.indicator G) 2 (volume : Measure (Space d)) :=
    (memLp_indicator_iff_restrict hB.nullMeasurableSet).2 hG
  have heq : (fun x => eta x * G x) = (fun x => eta x * B.indicator G x) := by
    funext x
    by_cases hx : x ∈ B
    · simp [B, hx]
    · have hηx := givenCutoff_eq_zero_of_not_mem_outer x₀ hR eta hsupport hx
      simp [B, hx, hηx]
  have hmeas : AEStronglyMeasurable (fun x => eta x * G x)
      (volume : Measure (Space d)) := by
    rw [heq]
    exact hηmeas.aestronglyMeasurable.mul hGglobal.aestronglyMeasurable
  have hbound : ∀ x, ‖eta x * G x‖ ≤ ‖B.indicator G x‖ := by
    intro x
    by_cases hx : x ∈ B
    · have hη := hrange x
      simpa only [Real.norm_eq_abs, abs_mul, abs_of_nonneg hη.1,
        Set.indicator_of_mem hx, one_mul] using
        (mul_le_of_le_one_left (abs_nonneg (G x)) hη.2)
    · have hηx := givenCutoff_eq_zero_of_not_mem_outer x₀ hR eta hsupport hx
      simp [Set.indicator_of_notMem hx, hηx]
  exact hGglobal.norm.mono' hmeas (Filter.Eventually.of_forall hbound)

end MathLeanDirichletHeatKernelBounds.Internal.Variational
