/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.RegularizedBoundaryDistanceSmoothAverage
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.SecondDifference
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Abel

/-! Quantitative second differences of the normalized averaging formula. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open Filter MeasureTheory Metric Set
open scoped ContDiff ENNReal

/-- For trial radii near one, a common compact bound for the scaled bump
controls the second difference of the actual distance average. Only the
distance at the center is needed in the bound on the nonsmooth factor. -/
theorem exists_boundaryDistance_average_secondDifference_bound
    {d : ℕ} (φ : Space d → ℝ) (hφ : ContDiff ℝ ∞ φ) (hNonneg : ∀ y, 0 ≤ φ y)
    (hSupp : Function.support φ ⊆ closedBall (0 : Space d) 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Ω : Set (Space d)), boundaryDistance Ω 0 ≤ 3 / 2 →
      ∀ (t b : ℝ) (h : Space d), ‖h‖ ≤ 1 / 4 →
      t ∈ Icc (1 / 2) (3 / 2) → t + b ∈ Icc (1 / 2) (3 / 2) →
      t - b ∈ Icc (1 / 2) (3 / 2) →
      let μ := (volume : Measure (Space d)).withDensity (fun z => ENNReal.ofReal (φ z))
      |averagedBoundaryDistance Ω μ h (t + b) + averagedBoundaryDistance Ω μ (-h) (t - b) -
        (averagedBoundaryDistance Ω μ 0 t + averagedBoundaryDistance Ω μ 0 t)| ≤
          C * ‖(b, h)‖ ^ 2 := by
  let U : Set (ℝ × Space d) := Ioo 0 4 ×ˢ univ
  let K : Set (ℝ × Space d) := Icc (1 / 2) (3 / 2) ×ˢ closedBall 0 3
  let k (z : ℝ × Space d) := regularizedBoundaryDistanceKernel φ z.1 z.2
  have hU : IsOpen U := isOpen_Ioo.prod isOpen_univ
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_closedBall _ _)
  have hKConvex : Convex ℝ K := (convex_Icc _ _).prod (convex_closedBall _ _)
  have hKU : K ⊆ U := Set.prod_mono (Icc_subset_Ioo (by norm_num) (by norm_num)) (subset_univ _)
  have hkSmooth : ContDiffOn ℝ 2 k U := by
    apply ContDiffOn.of_le _ (show (2 : ℕ∞ω) ≤ (∞ : ℕ∞ω) by simp)
    simpa only [U, k, show (2 : ℝ) * 2 = 4 by norm_num] using
      regularizedBoundaryDistanceKernel_contDiffOn φ hφ 2
  obtain ⟨B, hB, hSecond⟩ := exists_norm_secondDifference_le_of_contDiffOn hU hK hKConvex
    hKU k hkSmooth
  let V : Set (Space d) := closedBall 0 2
  have hV : IsCompact V := isCompact_closedBall _ _
  have hVfin : (volume : Measure (Space d)) V < ⊤ := hV.measure_lt_top
  let m := (volume : Measure (Space d)).real V
  let C := 1 + 4 * B * m
  have hm : 0 ≤ m := ENNReal.toReal_nonneg
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro Ω hOrigin t b h hh ht htPlus htMinus μ
  have hPos {a : ℝ} (ha : a ∈ Icc (1 / 2 : ℝ) (3 / 2)) : 0 < a :=
    (by norm_num : (0 : ℝ) < 1 / 2).trans_le ha.1
  let F (x : Space d) (a : ℝ) (y : Space d) :=
    boundaryDistance Ω y * regularizedBoundaryDistanceKernel φ a (x - y)
  have hIntegral (x : Space d) (hx : ‖x‖ ≤ 1 / 4)
      (a : ℝ) (ha : a ∈ Icc (1 / 2 : ℝ) (3 / 2)) :
      averagedBoundaryDistance Ω μ x a = ∫ y in V, F x a y := by
    rw [averagedBoundaryDistance_eq_integral_regularizedKernel Ω φ hφ hNonneg x a (hPos ha)]
    apply (setIntegral_eq_integral_of_forall_compl_eq_zero _).symm
    intro y hy
    have hNormY : 2 < ‖y‖ := lt_of_not_ge (fun h => hy (mem_closedBall_zero_iff.mpr h))
    have hTri := norm_sub_le x (x - y)
    rw [sub_sub_cancel] at hTri
    have hFar : a / 2 < ‖x - y‖ := by linarith only [hNormY, hTri, hx, ha.2]
    change boundaryDistance Ω y * regularizedBoundaryDistanceKernel φ a (x - y) = 0
    rw [regularizedBoundaryDistanceKernel_eq_zero_of_half_lt_norm φ hSupp (hPos ha) _ hFar,
      mul_zero]
  have hInt (x : Space d) (a : ℝ) : IntegrableOn (F x a) V := by
    have hArg : Continuous (fun y : Space d => (a / 2)⁻¹ • (x - y)) := by fun_prop
    have hKernel : Continuous (fun y : Space d => regularizedBoundaryDistanceKernel φ a (x - y)) :=
      continuous_const.mul (hφ.continuous.comp hArg)
    exact ((continuous_infDist_pt Ωᶜ).mul hKernel).continuousOn.integrableOn_compact hV
  have hNeg : ‖-h‖ ≤ 1 / 4 := by simpa only [norm_neg] using hh
  have hZero : ‖(0 : Space d)‖ ≤ 1 / 4 := by norm_num
  have hPlusInt : IntegrableOn (fun y => F h (t + b) y + F (-h) (t - b) y) V :=
    (hInt h (t + b)).add (hInt (-h) (t - b))
  have hMidInt : IntegrableOn (fun y => F 0 t y + F 0 t y) V := (hInt 0 t).add (hInt 0 t)
  rw [hIntegral h hh (t + b) htPlus, hIntegral (-h) hNeg (t - b) htMinus,
    hIntegral 0 hZero t ht, ← integral_add (hInt h (t + b)) (hInt (-h) (t - b)),
    ← integral_add (hInt 0 t) (hInt 0 t),
    ← integral_sub hPlusInt hMidInt]
  let G (y : Space d) := F h (t + b) y + F (-h) (t - b) y - (F 0 t y + F 0 t y)
  change |∫ y in V, G y| ≤ C * ‖(b, h)‖ ^ 2
  have hBound (y : Space d) (hy : y ∈ V) : ‖G y‖ ≤ 4 * B * ‖(b, h)‖ ^ 2 := by
    have hyNorm := mem_closedBall_zero_iff.mp hy
    let q : ℝ × Space d := (t, -y)
    let w : ℝ × Space d := (b, h)
    have hq : q ∈ K := ⟨ht, mem_closedBall_zero_iff.mpr (by
      rw [norm_neg]; linarith only [hyNorm])⟩
    have htNorm : ‖-y + h‖ ≤ 3 :=
      (norm_add_le _ _).trans (by rw [norm_neg]; linarith only [hh, hyNorm])
    have hsNorm : ‖-y - h‖ ≤ 3 :=
      (norm_sub_le _ _).trans (by rw [norm_neg]; linarith only [hh, hyNorm])
    have hqPlus : q + w ∈ K := ⟨htPlus, mem_closedBall_zero_iff.mpr htNorm⟩
    have hqMinus : q - w ∈ K := ⟨htMinus, mem_closedBall_zero_iff.mpr hsNorm⟩
    have hDiff := hSecond q w hq hqPlus hqMinus
    have hDistance : boundaryDistance Ω y ≤ 4 := by
      have h := boundaryDistance_le_add_dist Ω y 0
      rw [dist_zero_right] at h
      linarith only [h, hOrigin, hyNorm]
    have hEq : G y = boundaryDistance Ω y * (k (q + w) + k (q - w) - (k q + k q)) := by
      dsimp only [G, F, k, q, w, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub]
      rw [show -y + h = h - y by abel, show -y - h = -h - y by abel, zero_sub]
      ring
    rw [hEq, norm_mul, Real.norm_eq_abs (boundaryDistance Ω y),
      abs_of_nonneg (boundaryDistance_nonneg Ω _)]
    exact (mul_le_mul hDistance hDiff (norm_nonneg _) (by norm_num)).trans_eq (by ring)
  have hμfin : IsFiniteMeasure ((volume : Measure (Space d)).restrict V) :=
    isFiniteMeasure_restrict.mpr hVfin.ne
  rw [← Real.norm_eq_abs]
  calc
    _ ≤ (4 * B * ‖(b, h)‖ ^ 2) * ((volume : Measure (Space d)).restrict V).real univ := by
      apply norm_integral_le_of_norm_le_const
      exact (ae_restrict_mem hV.measurableSet).mono (fun y hy => hBound y hy)
    _ = (4 * B * m) * ‖(b, h)‖ ^ 2 := by
      rw [measureReal_restrict_apply_univ]
      dsimp only [m]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (sq_nonneg _)

end MathLeanDirichletHeatKernelBounds.Internal
