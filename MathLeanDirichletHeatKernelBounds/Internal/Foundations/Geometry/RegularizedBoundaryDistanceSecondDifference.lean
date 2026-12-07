/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.RegularizedBoundaryDistance
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.ParabolicChangeOfVariables
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.BoundaryDistanceAverageSecondDifference
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.BoundaryDistanceProbabilityBump
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.RegularizedBoundaryDistanceImplicit
import Mathlib.Tactic.FieldSimp

/-! The quadratic local remainder of the regularized distance. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open Filter MeasureTheory Metric Set
open scoped ContDiff ENNReal

/-- The exact distance average commutes with simultaneous dilation of
the domain, spatial center and trial radius. -/
theorem averagedBoundaryDistance_spatialAffine_preimage
    {d : ℕ} (Ω : Set (Space d)) (μ : Measure (Space d))
    (x : Space d) (a : ℝ) (ha : 0 < a) (y : Space d) (t : ℝ) :
    let S := spatialAffine x a ha (LinearIsometryEquiv.refl ℝ (Space d))
    averagedBoundaryDistance (S ⁻¹' Ω) μ y t =
      a⁻¹ * averagedBoundaryDistance Ω μ (S y) (a * t) := by
  intro S
  unfold averagedBoundaryDistance
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with z
  have hDist := boundaryDistance_spatialAffine_preimage x a ha
    (LinearIsometryEquiv.refl ℝ (Space d)) Ω (y - (t / 2) • z)
  change boundaryDistance (S ⁻¹' Ω) (y - (t / 2) • z) =
    a⁻¹ * boundaryDistance Ω (S (y - (t / 2) • z)) at hDist
  have hAffine (v : Space d) : S v = x + a • v := by simp [S, spatialAffine_apply]
  rw [hDist]
  rw [hAffine, hAffine, smul_sub, smul_smul,
    show a * (t / 2) = a * t / 2 by ring, add_sub_assoc]

/-- The averaging fixed point has a quadratic symmetric difference
at increments smaller than a fixed fraction of the true depth. -/
theorem exists_regularized_boundaryDistance_fixedPoint_secondDifference_bound
    {d : ℕ} (φ : Space d → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφNonneg : ∀ z, 0 ≤ φ z)
    (hφSupport : Function.support φ ⊆ closedBall (0 : Space d) 1)
    (μ : Measure (Space d)) [IsProbabilityMeasure μ]
    (hμeq : μ = volume.withDensity (fun z => ENNReal.ofReal (φ z)))
    (hμ : ∀ᵐ z ∂μ, ‖z‖ ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Ω : Set (Space d)) (δ : Space d → ℝ),
      LipschitzWith 2 δ →
      (∀ x, δ x = averagedBoundaryDistance Ω μ x (δ x)) →
      (∀ x, (2 / 3) * boundaryDistance Ω x ≤ δ x) →
      ∀ x h : Space d, 0 < boundaryDistance Ω x →
        ‖h‖ ≤ boundaryDistance Ω x / 6 →
        |δ (x + h) + δ (x - h) - (δ x + δ x)| ≤
          C * ‖h‖ ^ 2 / boundaryDistance Ω x := by
  obtain ⟨B, hB, hSecond⟩ := exists_boundaryDistance_average_secondDifference_bound
    φ hφ hφNonneg hφSupport
  refine ⟨12 * B, by positivity, ?_⟩
  intro Ω δ hLip hFixed hLower x h hDepth hh
  let D := boundaryDistance Ω x
  let a := δ x
  have ha : 0 < a := (mul_pos (by norm_num) hDepth).trans_le (hLower x)
  let S := spatialAffine x a ha (LinearIsometryEquiv.refl ℝ (Space d))
  let H := S ⁻¹' Ω
  let v (y : Space d) := a⁻¹ * δ (S y)
  let u : Space d := a⁻¹ • h
  have hS (y : Space d) : S y = x + a • y := by simp [S, spatialAffine_apply]
  have hSzero : S 0 = x := by rw [hS, smul_zero, add_zero]
  have hv₀ : v 0 = 1 := by
    dsimp only [v]
    rw [hSzero, show δ x = a from rfl, inv_mul_cancel₀ ha.ne']
  have hvFixed (y : Space d) : v y = averagedBoundaryDistance H μ y (v y) := by
    have hScale := averagedBoundaryDistance_spatialAffine_preimage Ω μ x a ha y (v y)
    change averagedBoundaryDistance H μ y (v y) =
      a⁻¹ * averagedBoundaryDistance Ω μ (S y) (a * v y) at hScale
    rw [hScale, show a * v y = δ (S y) by
      dsimp only [v]; rw [← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul],
      ← hFixed (S y)]
  have hvLip (y z : Space d) : |v y - v z| ≤ 2 * dist y z := by
    have h := hLip.dist_le_mul (S y) (S z)
    change dist (δ (S y)) (δ (S z)) ≤ 2 * dist (S y) (S z) at h
    rw [Real.dist_eq, show dist (S y) (S z) = a * dist y z from spatialAffine_dist _ _ _ _ _ _]
      at h
    dsimp only [v]
    rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr ha)]
    exact (mul_le_mul_of_nonneg_left h (inv_nonneg.mpr ha.le)).trans_eq (by
      rw [show (a⁻¹ * (2 * (a * dist y z))) = (a⁻¹ * a) * (2 * dist y z) by ring,
        inv_mul_cancel₀ ha.ne', one_mul])
  have hOrigin : boundaryDistance H 0 ≤ 3 / 2 := by
    have h := boundaryDistance_spatialAffine_preimage x a ha
      (LinearIsometryEquiv.refl ℝ (Space d)) Ω 0
    change boundaryDistance H 0 = a⁻¹ * boundaryDistance Ω (S 0) at h
    rw [h, hSzero, ← div_eq_inv_mul]
    apply (div_le_iff₀ ha).mpr
    have hl := hLower x
    change (2 / 3 : ℝ) * D ≤ a at hl
    linarith only [hl]
  have huNorm : ‖u‖ = ‖h‖ / a := by
    dsimp only [u]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ha), ← div_eq_inv_mul]
  have hu : ‖u‖ ≤ 1 / 4 := by
    rw [huNorm]
    apply (div_le_iff₀ ha).mpr
    have hl := hLower x
    change (2 / 3 : ℝ) * D ≤ a at hl
    linarith only [hh, hl]
  have hPos (y : Space d) (hy : ‖y‖ ≤ 1 / 4) : v y ∈ Icc (1 / 2 : ℝ) (3 / 2) := by
    have he := hvLip y 0
    rw [hv₀, dist_zero_right] at he
    exact ⟨by linarith only [(abs_le.mp he).1, hy], by linarith only [(abs_le.mp he).2, hy]⟩
  have hPlus := hPos u hu
  have hMinus := hPos (-u) (by rw [norm_neg]; exact hu)
  let m := (v u + v (-u)) / 2
  let b := (v u - v (-u)) / 2
  have hm : m ∈ Icc (1 / 2 : ℝ) (3 / 2) := by
    change (1 / 2 : ℝ) ≤ m ∧ m ≤ 3 / 2
    exact ⟨by dsimp only [m]; linarith only [hPlus.1, hMinus.1],
      by dsimp only [m]; linarith only [hPlus.2, hMinus.2]⟩
  have hmP : m + b = v u := by dsimp only [m, b]; ring
  have hmM : m - b = v (-u) := by dsimp only [m, b]; ring
  have hBump := hSecond H hOrigin m b u hu hm (hmP.symm ▸ hPlus) (hmM.symm ▸ hMinus)
  change |averagedBoundaryDistance H
      (volume.withDensity (fun z => ENNReal.ofReal (φ z))) u (m + b) +
    averagedBoundaryDistance H
      (volume.withDensity (fun z => ENNReal.ofReal (φ z))) (-u) (m - b) -
    (averagedBoundaryDistance H (volume.withDensity (fun z => ENNReal.ofReal (φ z))) 0 m +
      averagedBoundaryDistance H (volume.withDensity (fun z => ENNReal.ofReal (φ z))) 0 m)| ≤
    B * ‖(b, u)‖ ^ 2 at hBump
  rw [← hμeq, hmP, hmM, ← hvFixed u, ← hvFixed (-u)] at hBump
  let F := averagedBoundaryDistance H μ (0 : Space d)
  have hResidual : 2 * |m - F m| ≤ B * ‖(b, u)‖ ^ 2 := by
    have he : v u + v (-u) - (F m + F m) = 2 * (m - F m) := by dsimp only [m]; ring
    change |v u + v (-u) - (F m + F m)| ≤ _ at hBump
    rwa [he, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at hBump
  have hError : |m - 1| ≤ |m - F m| + |m - 1| / 2 := by
    have h₁ : F 1 = 1 := by
      have he := (hvFixed 0).symm
      rwa [hv₀] at he
    have hLipF := averagedBoundaryDistance_abs_sub_le H μ hμ 0 0 m 1
    change |F m - F 1| ≤ dist (0 : Space d) 0 + |m - 1| / 2 at hLipF
    rw [h₁, dist_self, zero_add] at hLipF
    exact (abs_sub_le _ (F m) _).trans (add_le_add le_rfl hLipF)
  have hBnorm : |b| ≤ 2 * ‖u‖ := by
    have h := hvLip u (-u)
    rw [dist_eq_norm, sub_neg_eq_add] at h
    have hAdd := norm_add_le u u
    dsimp only [b]
    rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    linarith only [h, hAdd]
  have hProd : ‖(b, u)‖ ≤ 2 * ‖u‖ := by
    rw [Prod.norm_def, Real.norm_eq_abs]
    exact max_le hBnorm (by linarith only [norm_nonneg u])
  have hSecondV : |v u + v (-u) - (v 0 + v 0)| ≤ 8 * B * ‖u‖ ^ 2 := by
    have hSquare := pow_le_pow_left₀ (norm_nonneg (b, u)) hProd 2
    have hScale := mul_le_mul_of_nonneg_left hSquare hB.le
    rw [hv₀, show v u + v (-u) - (1 + 1) = 2 * (m - 1) by dsimp only [m]; ring,
      abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    nlinarith only [hResidual, hError, hScale]
  have hSP : S u = x + h := by
    rw [hS]
    dsimp only [u]
    rw [smul_smul, mul_inv_cancel₀ ha.ne', one_smul]
  have hSM : S (-u) = x - h := by
    rw [hS, smul_neg, show a • u = h by
      dsimp only [u]; rw [smul_smul, mul_inv_cancel₀ ha.ne', one_smul],
      sub_eq_add_neg]
  dsimp only [v] at hSecondV
  rw [hSP, hSM, hSzero, ← mul_add, ← mul_add, ← mul_sub,
    abs_mul, abs_of_pos (inv_pos.mpr ha), huNorm] at hSecondV
  have hPhysical := mul_le_mul_of_nonneg_left hSecondV ha.le
  rw [← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul] at hPhysical
  have hLowerA : (2 / 3 : ℝ) * D ≤ a := hLower x
  have hInv : a⁻¹ ≤ (3 / 2 : ℝ) * D⁻¹ := by
    apply (inv_le_iff_one_le_mul₀ ha).mpr
    rw [show (3 / 2 : ℝ) * D⁻¹ * a = ((3 / 2) * a) / D by ring]
    exact (le_div_iff₀ hDepth).mpr (by rw [one_mul]; linarith only [hLowerA])
  calc
    _ ≤ a * (8 * B * (‖h‖ / a) ^ 2) := hPhysical
    _ = 8 * B * ‖h‖ ^ 2 * a⁻¹ := by field_simp [ha.ne']
    _ ≤ 8 * B * ‖h‖ ^ 2 * ((3 / 2 : ℝ) * D⁻¹) :=
      mul_le_mul_of_nonneg_left hInv (by positivity)
    _ = _ := by ring

/-- The dimension-dependent bump produces a smooth regularized distance
with its quantitative quadratic symmetric difference on the depth ball. -/
theorem exists_smooth_regularized_boundaryDistance_with_secondDifference (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (Ω : Set (Space d)), IsOpen Ω → Ωᶜ.Nonempty →
        ∃ δ : Space d → ℝ, LipschitzWith 2 δ ∧ ContDiffOn ℝ ∞ δ Ω ∧
          (∀ x, (2 / 3) * boundaryDistance Ω x ≤ δ x ∧ δ x ≤ 2 * boundaryDistance Ω x) ∧
          ∀ x ∈ Ω, ∀ h : Space d, ‖h‖ ≤ boundaryDistance Ω x / 6 →
            |δ (x + h) + δ (x - h) - (δ x + δ x)| ≤
              C * ‖h‖ ^ 2 / boundaryDistance Ω x := by
  obtain ⟨φ, hφ, hNonneg, _, hSupp, hProb, hConcentrated⟩ :=
    exists_smooth_unit_ball_probability_density d
  let μ := (volume : Measure (Space d)).withDensity (fun z => ENNReal.ofReal (φ z))
  have : IsProbabilityMeasure μ := hProb
  have hSupport : Function.support φ ⊆ closedBall (0 : Space d) 1 :=
    (subset_tsupport φ).trans (hSupp.trans ball_subset_closedBall)
  obtain ⟨C, hC, hSecond⟩ := exists_regularized_boundaryDistance_fixedPoint_secondDifference_bound
    φ hφ hNonneg hSupport μ rfl hConcentrated
  refine ⟨C, hC, ?_⟩
  intro Ω hΩ hExterior
  obtain ⟨δ, hLip, hFixed, _, hCompare⟩ := exists_averaged_boundaryDistance_fixedPoint Ω μ
    hConcentrated
  have hLower (x : Space d) : (2 / 3 : ℝ) * boundaryDistance Ω x ≤ δ x := (hCompare x).1
  have hSmooth := contDiffOn_of_averaged_boundaryDistance_fixedPoint hΩ hExterior μ hConcentrated
    δ hLip hFixed hLower (averagedBoundaryDistance_contDiffOn Ω φ hφ hNonneg hSupport)
  exact ⟨δ, hLip, hSmooth, hCompare, fun x hx h hh =>
    hSecond Ω δ hLip hFixed hLower x h (boundaryDistance_pos hΩ hExterior hx) hh⟩

end MathLeanDirichletHeatKernelBounds.Internal
