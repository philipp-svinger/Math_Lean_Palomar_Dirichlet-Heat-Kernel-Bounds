/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.StationaryTangentProjectionInvariants
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.StationaryCorrectedProfileCompactness
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.ParabolicProjectionCoefficientLimit

/-! The limiting stationary tangent coefficient and its pointwise expansion. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

/-- Uniform bounds for the literal stationary projection scores give a
single coefficient and a pointwise expansion throughout the smaller
physical ball. The proof keeps the original projected barrier. -/
theorem stationary_tangent_expansion_of_uniform_projection_bound_exists
    {d : ℕ} (hd : 0 < d) {s ε P m a M : ℝ}
    (hs : 0 < s) (hε : 0 < ε) (hP : 0 < P) (hm : 0 < m) (ha : 0 < a) (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (u B : Space d → ℝ), Continuous u → Continuous B →
        (∀ x, |u x| ≤ 1) → (∀ x, |B x| ≤ P * ‖x‖ ^ s) →
        (∀ r : ℝ, 0 < r →
          ∃ A : Set (Space d), MeasurableSet A ∧ A ⊆ ball (0 : Space d) r ∧
            a * r ^ (d : ℝ) ≤ (volume : Measure (Space d)).real A ∧
            ∀ᵐ x ∂((volume : Measure (Space d)).restrict A), m * r ^ s ≤ B x) →
        (∀ r : ℝ, 0 < r → r < 1 →
          parabolicProjectionResidualScore s (s + ε) r (fun z : SpaceTime d => u z.2) B ≤ M) →
        ∃ q : ℝ, |q| ≤ C ∧
          ∀ x ∈ ball (0 : Space d) (1 / 2), |u x - q * B x| ≤ C * ‖x‖ ^ (s + ε) := by
  obtain ⟨D, hD, hLimit⟩ := parabolic_fixed_projection_coefficient_exists
    (r₀ := 1 / 2) hd hs hε (by norm_num) (by norm_num) hP hm ha
  obtain ⟨N, _, hBound⟩ := parabolic_projection_uniform_residual_bound_exists hd hs hP hm ha
  let γ := s + ε
  have hγ : 0 < γ := add_pos hs hε
  let C := D * (1 + M) + D * M * (2 : ℝ) ^ γ
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro u B hu hB hU hBAbs hMass hScore
  let U (z : SpaceTime d) := u z.2
  let Q (r : ℝ) := Ioo (-(r ^ (2 * s))) 0 ×ˢ ball (0 : Space d) r
  have hUCont : Continuous U := hu.comp continuous_snd
  have hUlp (r : ℝ) : MemLp U 2 (volume.restrict (Q r)) := by
    let : IsFiniteMeasure ((volume : Measure (Space d)).restrict (ball (0 : Space d) r)) :=
      isFiniteMeasure_restrict.mpr measure_ball_ne_top
    let : IsFiniteMeasure ((volume : Measure (SpaceTime d)).restrict (Q r)) := by
      simp only [Q, spacetime_restrict_eq_prod]
      infer_instance
    exact MemLp.of_bound hUCont.aestronglyMeasurable 1
      (Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using hU x.2)
  have hBUpper (r : ℝ) :
      ∀ᵐ x ∂(volume : Measure (Space d)).restrict (ball 0 r), |B x| ≤ P * r ^ s := by
    filter_upwards [ae_restrict_mem (measurableSet_ball : MeasurableSet (ball (0 : Space d) r))]
      with x hx
    exact (hBAbs x).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (norm_nonneg _) (mem_ball_zero_iff.mp hx).le hs.le) hP.le)
  have hBlp (r : ℝ) : MemLp B 2 (volume.restrict (ball (0 : Space d) r)) := by
    let : IsFiniteMeasure ((volume : Measure (Space d)).restrict (ball (0 : Space d) r)) :=
      isFiniteMeasure_restrict.mpr measure_ball_ne_top
    exact MemLp.of_bound hB.aestronglyMeasurable (P * r ^ s)
      (by simpa only [Real.norm_eq_abs] using hBUpper r)
  have hFinite (ρ : ℝ) (hρ : 0 < ρ) (hρ₁ : ρ < 1) :
      eLpNorm (parabolicProjectionResidual s ρ U B) ∞
        (volume.restrict (cylinder s univ ρ)) < ⊤ :=
    (hBound U (by simpa only [Q, cylinder, univ_inter] using hUlp 1)
      (Eventually.of_forall fun z => hU z.2) B (hBlp 1) ρ hρ hρ₁
      (hBUpper ρ) (hMass ρ hρ)).trans_lt ENNReal.ofReal_lt_top
  have hResidual (r : ℝ) (hr : 0 < r) (hr₂ : r ≤ 1 / 2) :
      ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict (Q r),
        |U z - parabolicProjectionCoefficient s r U B * B z.2| ≤ M * r ^ γ := by
    have hr₁ : r < 1 := hr₂.trans_lt (by norm_num)
    have hCont : Continuous (parabolicProjectionResidual s r U B) :=
      hUCont.sub (continuous_const.mul (hB.comp continuous_snd))
    simpa only [Q, cylinder, univ_inter, parabolicProjectionResidual] using
      ae_parabolic_projection_residual_le_of_score_le hr U B hCont.aestronglyMeasurable
        (hFinite r hr hr₁) (hScore r hr hr₁)
  obtain ⟨q, hq, _, _, hEq⟩ := hLimit U B (hUlp _)
    (hBlp _) (fun r hr _ => hMass r hr) (fun r _ _ => hBUpper r)
    1 M zero_le_one hM (Eventually.of_forall fun z => hU z.2) hResidual
  have hPoint (r : ℝ) (hr : 0 < r) (hr₂ : r ≤ 1 / 2) :
      ∀ x ∈ ball (0 : Space d) r, |u x - q * B x| ≤ D * M * r ^ γ := by
    have hTime : -(r ^ (2 * s)) < 0 := neg_lt_zero.mpr (Real.rpow_pos_of_pos hr _)
    have hAE := ae_spatial_of_stationary_ae_on_cylinder hTime (ball (0 : Space d) r)
      (p := fun x => |u x - q * B x| ≤ D * M * r ^ γ) (hEq r hr hr₂)
    exact abs_sub_le_on_open_of_ae isOpen_ball hu.continuousOn
      (continuous_const.mul hB).continuousOn hAE
  refine ⟨q, hq.trans (le_add_of_nonneg_right (by positivity)), ?_⟩
  intro x hx
  by_cases hx₀ : ‖x‖ = 0
  · let r (n : ℕ) : ℝ := (1 / 2 : ℝ) * (1 / ((n : ℝ) + 1))
    have hr (n : ℕ) : 0 < r n := by dsimp only [r]; positivity
    have hr₂ (n : ℕ) : r n ≤ 1 / 2 := by
      have h := (div_le_one (show 0 < (n : ℝ) + 1 by positivity)).mpr
        (le_add_of_nonneg_left (Nat.cast_nonneg n) : (1 : ℝ) ≤ (n : ℝ) + 1)
      exact mul_le_of_le_one_right (by norm_num) h
    have hrLim : Tendsto r atTop (𝓝 0) := by
      simpa only [r, mul_zero] using
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (1 / 2 : ℝ)
    have hDlim : Tendsto (fun n => (D * M) * r n ^ γ) atTop (𝓝 0) := by
      simpa only [mul_zero] using (hrLim.rpow_const_nhds_zero hγ).const_mul (D * M)
    rw [hx₀, Real.zero_rpow hγ.ne', mul_zero]
    exact ge_of_tendsto hDlim (Eventually.of_forall fun n => hPoint (r n) (hr n) (hr₂ n)
      x (mem_ball_zero_iff.mpr (hx₀.symm ▸ hr n)))
  · have hxPos : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hx₀)
    let r := min (2 * ‖x‖) (1 / 2)
    have hxr : ‖x‖ < r := lt_min (by linarith only [hxPos]) (mem_ball_zero_iff.mp hx)
    have hr : 0 < r := hxPos.trans hxr
    have hr₂ : r ≤ 1 / 2 := min_le_right _ _
    calc
      _ ≤ D * M * r ^ γ := hPoint r hr hr₂ x (mem_ball_zero_iff.mpr hxr)
      _ ≤ D * M * (2 * ‖x‖) ^ γ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hr.le (min_le_left _ _) hγ.le) (mul_nonneg hD.le hM)
      _ = (D * M * (2 : ℝ) ^ γ) * ‖x‖ ^ γ := by
        rw [Real.mul_rpow (by norm_num) (norm_nonneg _), mul_assoc]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity))
        (Real.rpow_nonneg (norm_nonneg _) _)

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic
