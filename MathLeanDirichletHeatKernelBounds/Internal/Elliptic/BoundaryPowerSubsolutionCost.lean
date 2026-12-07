/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.BoundaryDistance
public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.SymmetricKernelLocalSmoothness
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.CutoffRadialIntegrals
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.KernelBasics
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.RegularizedBoundaryPowerSecondDifference
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.RealExteriorKernelDensity

/-! The bounded positive part of the order-near-`2s` barrier operator. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Metric Set RadialIntegrals
open scoped ENNReal

/-- Keep the entire nonnegative interior mass from the far-field increment.
The remaining positive cost is bounded on the scale of the central depth. -/
theorem boundaryPower_operator_upper_add_far_mass_exists
    {d : ℕ} (hd : 0 < d) {s lower upper C₀ : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hlower : 0 < lower) (hupper : lower ≤ upper)
    (hC₀ : 0 ≤ C₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Ω : Set (Space d)), IsOpen Ω → Ωᶜ.Nonempty →
      ∀ (δ : Space d → ℝ), LipschitzWith 2 δ →
      (∀ y, (2 / 3) * boundaryDistance Ω y ≤ δ y ∧ δ y ≤ 2 * boundaryDistance Ω y) →
      (∀ x ∈ Ω, ∀ h : Space d, ‖h‖ ≤ boundaryDistance Ω x / 6 →
        |δ (x + h) + δ (x - h) - (δ x + δ x)| ≤ C₀ * ‖h‖ ^ 2 / boundaryDistance Ω x) →
      ∀ (K : Kernel d), IsEllipticKernel s lower upper K →
      ∀ (t p : ℝ), 0 ≤ p → p ≤ 2 → ∀ x ∈ Ω,
        let W (y : Space d) := δ y ^ p
        let G (y : Space d) := symmetricKernelIncrement W x y * (K t x y).toReal
        let F := (ball x (boundaryDistance Ω x / 6))ᶜ
        Integrable G → (∃ M : ℝ, ∀ y, |W y| ≤ M) →
        IntegrableOn (fun y => W y * (K t x y).toReal) F ∧
        (∫ y, G y) + (∫ y in F, W y * (K t x y).toReal) ≤
          C * boundaryDistance Ω x ^ (p - 2 * s) := by
  obtain ⟨A, B, hA, hB, hRadial⟩ := cutoff_radial_bounds hd ⟨hs, hs₁⟩
  have hU : 0 < upper := hlower.trans_le hupper
  let Cn := (3 * C₀ + 144) * upper * A * (1 / 6 : ℝ) ^ (2 - 2 * s)
  let Cf := 2 * upper * B * (1 / 6 : ℝ) ^ (-2 * s)
  have hCn : 0 < Cn := by dsimp only [Cn]; positivity
  have hCf : 0 < Cf := by dsimp only [Cf]; positivity
  refine ⟨4 * (Cn + Cf), by positivity, ?_⟩
  intro Ω hΩ hExt δ hLip hCompare hQuad K hK t p hp hp₂ x hx W G F hG hBound
  let D := boundaryDistance Ω x
  let N := ball x (D / 6)
  let k (y : Space d) := (K t x y).toReal
  have hD : 0 < D := boundaryDistance_pos hΩ hExt hx
  have hR : 0 < D / 6 := div_pos hD (by norm_num)
  have hδ (y : Space d) : 0 ≤ δ y := (mul_nonneg (by norm_num)
    (boundaryDistance_nonneg Ω y)).trans (hCompare y).1
  have hW (y : Space d) : 0 ≤ W y := Real.rpow_nonneg (hδ y) _
  let V := W x
  have hV : 0 ≤ V := hW x
  have hk (y : Space d) : 0 ≤ k y := ENNReal.toReal_nonneg
  have hkMeas : Measurable k := (kernel_toReal_measurable_fixedTime hK t).comp
    (measurable_const.prodMk measurable_id : Measurable fun y : Space d => (x, y))
  have hkInt : IntegrableOn k F :=
    real_kernel_integrableOn_compl_ball hd hs hlower hupper K hK t x hR
  have hRefl : IntegrableOn (fun y => W y * k y) F := by
    obtain ⟨M, hM⟩ := hBound
    have hWM : Measurable W := ((Real.continuous_rpow_const hp).comp hLip.continuous).measurable
    apply (hkInt.const_mul M).mono' (hWM.mul hkMeas).aestronglyMeasurable.restrict
    filter_upwards [] with y
    change ‖W y * k y‖ ≤ M * k y
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hk y)]
    exact mul_le_mul_of_nonneg_right (hM y) (hk y)
  have hFirst : (∫ y in N, G y) ≤ Cn * V * D ^ (-2 * s) := by
    let M := (3 * C₀ + 144) * V / D ^ 2
    have hM : 0 ≤ M := by dsimp only [M]; positivity
    obtain ⟨hRadInt, hRad, -, -⟩ := hRadial x (D / 6) hR
    have hPoint : ∀ y ∈ N, G y ≤
        (M * upper) * ‖y - x‖ ^ (2 - (d : ℝ) - 2 * s) := by
      intro y hy
      by_cases hxy : x = y
      · subst y
        simp only [G, symmetricKernelIncrement, sub_self, sub_zero, zero_mul, norm_zero]
        positivity
      have hY : ‖y - x‖ ≤ D / 6 := by
        simpa only [dist_eq_norm] using (mem_ball.mp hy).le
      have hQuadW := regularized_boundaryDistance_power_secondDifference hΩ hExt hC₀ hLip
        (fun z => (hCompare z).1) hQuad hp hp₂ hx (y - x) hY
      have hAbs : |symmetricKernelIncrement W x y| ≤ M * ‖y - x‖ ^ 2 := by
        have hEq : symmetricKernelIncrement W x y =
            -(W (x + (y - x)) + W (x - (y - x)) - (W x + W x)) := by
          rw [add_sub_cancel]
          dsimp only [symmetricKernelIncrement]
          ring
        rw [hEq, abs_neg]
        exact hQuadW.trans_eq (by dsimp only [M]; ring)
      calc
        G y ≤ |symmetricKernelIncrement W x y| * k y :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (hk y)
        _ ≤ (M * ‖y - x‖ ^ 2) * k y := mul_le_mul_of_nonneg_right hAbs (hk y)
        _ = M * (‖y - x‖ ^ (2 : ℝ) * k y) := by rw [Real.rpow_two]; ring
        _ ≤ _ := (mul_le_mul_of_nonneg_left (kernel_toReal_mul_rpow_le hK hlower hupper
          t 2 hxy) hM).trans_eq (by ring)
    calc
      _ ≤ ∫ y in N, (M * upper) * ‖y - x‖ ^ (2 - (d : ℝ) - 2 * s) :=
        setIntegral_mono_on hG.integrableOn (hRadInt.const_mul _) measurableSet_ball hPoint
      _ ≤ (M * upper) * (A * (D / 6) ^ (2 - 2 * s)) := by
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left hRad (mul_nonneg hM hU.le)
      _ = _ := by
        rw [show D / 6 = (1 / 6 : ℝ) * D by ring, Real.mul_rpow (by norm_num) hD.le]
        have hPow : D ^ (2 - 2 * s) / D ^ (2 : ℕ) = D ^ (-2 * s) := by
          rw [← Real.rpow_two, ← Real.rpow_sub hD]
          ring_nf
        dsimp only [M, Cn]
        rw [← hPow]
        ring
  have hSecond : (∫ y in F, G y) + (∫ y in F, W y * k y) ≤ Cf * V * D ^ (-2 * s) := by
    obtain ⟨-, -, hRadInt, hRad⟩ := hRadial x (D / 6) hR
    have hCost : ∀ y ∈ F, G y + W y * k y ≤ (2 * V) * k y := by
      intro y _
      change symmetricKernelIncrement W x y * k y + W y * k y ≤ 2 * W x * k y
      dsimp only [symmetricKernelIncrement]
      nlinarith only [mul_nonneg (hW (x - (y - x))) (hk y)]
    have hKernel : ∀ y ∈ F, k y ≤ upper * ‖y - x‖ ^ (-(d : ℝ) - 2 * s) := by
      intro y hy
      have hxy : x ≠ y := fun h => hy (h ▸ mem_ball_self hR)
      have h := (kernel_toReal_bounds hK hlower hupper t hxy).2
      rw [norm_sub_rev x y, div_eq_mul_inv] at h
      rw [show -(d : ℝ) - 2 * s = -((d : ℝ) + 2 * s) by ring,
        Real.rpow_neg (norm_nonneg _)]
      exact h
    calc
      _ = ∫ y in F, G y + W y * k y := (integral_add hG.integrableOn hRefl).symm
      _ ≤ ∫ y in F, (2 * V) * k y :=
        setIntegral_mono_on (hG.integrableOn.add hRefl) (hkInt.const_mul _)
          measurableSet_ball.compl hCost
      _ = (2 * V) * (∫ y in F, k y) := integral_const_mul _ _
      _ ≤ (2 * V) * (∫ y in F, upper * ‖y - x‖ ^ (-(d : ℝ) - 2 * s)) :=
        mul_le_mul_of_nonneg_left (setIntegral_mono_on hkInt (hRadInt.const_mul _)
          measurableSet_ball.compl hKernel) (by positivity)
      _ ≤ (2 * V) * (upper * (B * (D / 6) ^ (-2 * s))) := by
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hRad hU.le) (by positivity)
      _ = _ := by
        rw [show D / 6 = (1 / 6 : ℝ) * D by ring, Real.mul_rpow (by norm_num) hD.le]
        dsimp only [Cf]
        ring
  have hVUpper : V ≤ 4 * D ^ p := by
    calc
      _ ≤ (2 * D) ^ p := Real.rpow_le_rpow (hδ x) (hCompare x).2 hp
      _ = (2 : ℝ) ^ p * D ^ p := Real.mul_rpow (by norm_num) hD.le
      _ ≤ (2 : ℝ) ^ (2 : ℝ) * D ^ p := mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) hp₂) (Real.rpow_nonneg hD.le _)
      _ = _ := by rw [Real.rpow_two]; norm_num
  refine ⟨hRefl, ?_⟩
  calc
    _ = (∫ y in N, G y) + ((∫ y in F, G y) + (∫ y in F, W y * k y)) := by
      rw [← integral_add_compl (s := N) measurableSet_ball hG, add_assoc]
    _ ≤ _ := add_le_add hFirst hSecond
    _ = (Cn + Cf) * V * D ^ (-2 * s) := by ring
    _ ≤ (Cn + Cf) * (4 * D ^ p) * D ^ (-2 * s) := by
      gcongr
    _ = _ := by
      rw [show p - 2 * s = p + (-2 * s) by ring, Real.rpow_add hD]
      ring

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic
