/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.MollifierPolynomialConvergence
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.SmoothKernelAbsoluteDecay
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.SubcriticalGrowthWeightedTail

/-! A translated smooth test transfers the distributional equation to each mollification. -/

public section
namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Metric Set ContinuousLinearMap
open scoped ContDiff Convolution ENNReal InnerProductSpace

/-- A smooth test supported beyond the mollification radius can be translated by every
displacement in the support of the mollifier. The absolute decay of the test operator
and the subcritical growth of the profile justify interchanging the two integrals. -/
theorem hsMollify_distributional_halfspace_equation
    {d : ℕ} (hd : 0 < d) {s lower upper β : ℝ} (hs : 0 < s) (hs₁ : s < 1)
    (hlower : 0 < lower) (hupper : lower ≤ upper) (hβ : 0 ≤ β) (hβ₂ : β < 2 * s)
    (K₀ : Space d → Space d → ℝ≥0∞)
    (hK : IsEllipticKernel s lower upper (fun _ : ℝ => K₀))
    (ν : Space d) (hν : ‖ν‖ = 1) (u : Space d → ℝ) (hu : Continuous u)
    (A : ℝ) (hA : 0 ≤ A) (hgrowth : ∀ x, |u x| ≤ A * (1 + ‖x‖) ^ β)
    (heq : ∀ φ : Space d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ {x | 0 < inner ℝ x ν} →
      (∫ x, u x * (∫ h : Space d,
        (2 * φ x - φ (x + h) - φ (x - h)) * (K₀ 0 h).toReal)) = 0)
    {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) (φ : Space d → ℝ)
    (hφ : ContDiff ℝ ∞ φ) (hcomp : HasCompactSupport φ)
    (hΩ : tsupport φ ⊆ {x | ε < inner ℝ x ν}) :
    (∫ x, hsMollify ε hε u x * (∫ h : Space d,
      (2 * φ x - φ (x + h) - φ (x - h)) * (K₀ 0 h).toReal)) = 0 := by
  let ψ : Space d → ℝ := hsMollifierKernel ε hε
  let q := (d : ℝ) + 2 * s
  let D (x : Space d) := ∫ h : Space d,
    (2 * φ x - φ (x + h) - φ (x - h)) * (K₀ 0 h).toReal
  have hψ (z : Space d) : 0 ≤ ψ z := hsMollifierKernel_nonneg ε hε z
  obtain ⟨C, hC, hdecay⟩ := smooth_compact_kernel_operator_abs_integral_decay hd hs hs₁
    (hlower.trans_le hupper) φ hφ hcomp
  have hD (x : Space d) : |D x| ≤ C / (1 + ‖x‖) ^ q := by
    exact abs_integral_le_integral_abs.trans (hdecay lower hlower hupper K₀ hK x).2
  have hker : Measurable (fun h : Space d => (K₀ 0 h).toReal) := by
    have hm : Measurable (fun h : Space d => ((0 : ℝ), (0 : Space d), h)) := by fun_prop
    exact (hK.1.comp hm).ennreal_toReal
  have hDm : Measurable D := by
    have hφm := hφ.continuous.measurable
    have hm : Measurable (fun z : Space d × Space d =>
      (2 * φ z.1 - φ (z.1 + z.2) - φ (z.1 - z.2)) * (K₀ 0 z.2).toReal) := by
      exact (((measurable_const.mul (hφm.comp measurable_fst)).sub
        (hφm.comp (measurable_fst.add measurable_snd))).sub
        (hφm.comp (measurable_fst.sub measurable_snd))).mul (hker.comp measurable_snd)
    exact hm.stronglyMeasurable.integral_prod_right'.measurable
  let B := A * (2 : ℝ) ^ β
  have hB : 0 ≤ B := mul_nonneg hA (Real.rpow_nonneg (by norm_num) _)
  let G (x z : Space d) := (ψ z * u (x - z)) * D x
  have hInt : Integrable (Function.uncurry G) (volume.prod volume) := by
    have hψm : Measurable ψ := (hsMollifierKernel_smooth ε hε).continuous.measurable
    have hGm : Measurable (Function.uncurry G) := ((hψm.comp measurable_snd).mul
      (hu.measurable.comp (measurable_fst.sub measurable_snd))).mul (hDm.comp measurable_fst)
    have hdom := ((integrable_subcritical_weighted_profile hd hs hβ₂).const_mul (B * C)).mul_prod
      (hsMollifierKernel_integrable (d := d) ε hε)
    apply hdom.mono' hGm.aestronglyMeasurable
    filter_upwards [] with z
    rcases z with ⟨x, y⟩
    change ‖(ψ y * u (x - y)) * D x‖ ≤
      ((B * C) * (1 + ‖x‖) ^ (β - q)) * ψ y
    by_cases hy : ψ y = 0
    · simp [hy]
    have hyball : y ∈ ball (0 : Space d) ε := by
      rw [← hsMollifierKernel_support ε hε]
      exact hy
    have h₁ : 1 + ‖x - y‖ ≤ 2 * (1 + ‖x‖) := by
      linarith only [norm_sub_le x y, (mem_ball_zero_iff.mp hyball).le.trans hε₁, norm_nonneg x]
    have hu' : |u (x - y)| ≤ B * (1 + ‖x‖) ^ β := by
      apply (hgrowth _).trans
      have h := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) h₁ hβ) hA
      simpa only [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2)
        (by positivity : 0 ≤ 1 + ‖x‖), B, mul_assoc] using h
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hψ y)]
    calc
      _ ≤ (ψ y * (B * (1 + ‖x‖) ^ β)) * (C / (1 + ‖x‖) ^ q) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hu' (hψ y)) (hD x) (abs_nonneg _)
          (mul_nonneg (hψ y) (mul_nonneg hB (Real.rpow_nonneg (by positivity) _)))
      _ = _ := by rw [Real.rpow_sub (by positivity : 0 < 1 + ‖x‖)]; ring
  have hzero (z : Space d) : (∫ x, G x z) = 0 := by
    by_cases hz : ψ z = 0
    · simp [G, hz]
    have hzball : z ∈ ball (0 : Space d) ε := by
      rw [← hsMollifierKernel_support ε hε]
      exact hz
    let T : Space d ≃ₜ Space d := Homeomorph.addLeft z
    let f := φ ∘ T
    have hf : ContDiff ℝ ∞ f := hφ.comp (contDiff_const.add contDiff_id)
    have hfc : HasCompactSupport f := hcomp.comp_homeomorph T
    have hfs : tsupport f ⊆ {x | 0 < inner ℝ x ν} := by
      change tsupport (φ ∘ T) ⊆ _
      rw [tsupport_comp_eq_preimage]
      intro x hx
      have h := hΩ hx
      change ε < inner ℝ (z + x) ν at h
      rw [inner_add_left] at h
      have hzν := real_inner_le_norm z ν
      rw [hν, mul_one] at hzν
      change 0 < inner ℝ x ν
      linarith only [h, hzν, mem_ball_zero_iff.mp hzball]
    have hEq := heq f hf hfc hfs
    have hDx (x : Space d) : D (z + x) = ∫ h : Space d,
        (2 * f x - f (x + h) - f (x - h)) * (K₀ 0 h).toReal := by
      dsimp only [D, f, Function.comp_apply]
      have hT (a : Space d) : T a = z + a := rfl
      simp only [hT, add_assoc, add_sub_assoc]
    rw [← integral_add_left_eq_self (fun x => G x z) z]
    simp only [G, add_sub_cancel_left, hDx, mul_assoc, integral_const_mul, hEq, mul_zero]
  change (∫ x, hsMollify ε hε u x * D x) = 0
  calc
    _ = ∫ x, ∫ z, G x z := by
      apply integral_congr_ae
      filter_upwards [] with x
      change (∫ z, ψ z * u (x - z)) * D x = ∫ z, (ψ z * u (x - z)) * D x
      rw [integral_mul_const]
    _ = ∫ z, ∫ x, G x z := integral_integral_swap hInt
    _ = 0 := by simp only [hzero, integral_zero]

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic
