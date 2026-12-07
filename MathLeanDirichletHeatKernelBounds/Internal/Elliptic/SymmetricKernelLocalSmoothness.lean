/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.RealExteriorKernelDensity
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.SecondDifference
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.KernelBasics

/-! The absolute symmetric kernel integral of bounded, locally smooth data. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Metric Set
open scoped ContDiff ENNReal

/-- The symmetric increment written in the original spatial integration
variable. The two evaluation points are reflections about the base point. -/
def symmetricKernelIncrement {d : ℕ} (v : Space d → ℝ) (x y : Space d) : ℝ :=
  v x + v x - (v y + v (x - (y - x)))

/-- A real elliptic kernel times a radial power has the expected shifted
power as a pointwise bound off the diagonal. -/
theorem kernel_toReal_mul_rpow_le
    {d : ℕ} {s lower upper : ℝ}
    {K : Kernel d} (hK : IsEllipticKernel s lower upper K)
    (hlower : 0 < lower) (hupper : lower ≤ upper) (t : ℝ) (β : ℝ)
    {x y : Space d} (hxy : x ≠ y) :
    ‖y - x‖ ^ β * (K t x y).toReal ≤ upper * ‖y - x‖ ^ (β - (d : ℝ) - 2 * s) := by
  have hn : 0 < ‖y - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy.symm)
  have h := (kernel_toReal_bounds hK hlower hupper t hxy).2
  rw [norm_sub_rev x y] at h
  calc
    _ ≤ ‖y - x‖ ^ β * (upper / ‖y - x‖ ^ ((d : ℝ) + 2 * s)) :=
      mul_le_mul_of_nonneg_left h (Real.rpow_nonneg hn.le _)
    _ = upper * ‖y - x‖ ^ (β - (d : ℝ) - 2 * s) := by
      rw [show β - (d : ℝ) - 2 * s = β - ((d : ℝ) + 2 * s) by ring, Real.rpow_sub hn]
      ring

/-- Local `C²` regularity suffices for absolute integrability of the
symmetric increment at an interior point of a bounded continuous profile. -/
theorem integrable_symmetricKernelIncrement_of_locally_contDiff
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ} (hs : 0 < s) (hs₁ : s < 1)
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (K : Kernel d) (hK : IsEllipticKernel s lower upper K) (t : ℝ)
    (Ω : Set (Space d)) (hΩ : IsOpen Ω) (v : Space d → ℝ)
    (hv : Continuous v) (hv₂ : ContDiffOn ℝ 2 v Ω)
    (M : ℝ) (hBound : ∀ y, |v y| ≤ M)
    (x : Space d) (hx : x ∈ Ω) :
    Integrable (fun y => symmetricKernelIncrement v x y * (K t x y).toReal) := by
  obtain ⟨R₀, hR₀, hSub⟩ := Metric.isOpen_iff.mp hΩ x hx
  let R := R₀ / 2
  have hR : 0 < R := half_pos hR₀
  let B : Set (Space d) := closedBall x R
  have hBΩ : B ⊆ Ω := (closedBall_subset_ball (by dsimp only [R]; linarith)).trans hSub
  obtain ⟨C, hC, hDiff⟩ := exists_norm_secondDifference_le_of_contDiffOn hΩ
    (isCompact_closedBall x R) (convex_closedBall x R) hBΩ v hv₂
  let F (y : Space d) := symmetricKernelIncrement v x y * (K t x y).toReal
  have hvMeas : Measurable (fun y => symmetricKernelIncrement v x y) :=
    (measurable_const.sub (hv.measurable.add
      (hv.measurable.comp (measurable_const.sub (measurable_id.sub measurable_const)))))
  have hKmeas : Measurable (fun y => (K t x y).toReal) :=
    (kernel_toReal_measurable_fixedTime hK t).comp
      (measurable_const.prodMk measurable_id : Measurable fun y : Space d => (x, y))
  have hMeas : Measurable F := hvMeas.mul hKmeas
  have hNear : IntegrableOn F (ball x R) := by
    have hRadExp : -(d : ℝ) < 2 - (d : ℝ) - 2 * s := by linarith only [hs₁]
    have hRad := (integrableOn_norm_rpow_ball hd hRadExp x hR).const_mul (C * upper)
    apply hRad.mono' hMeas.aestronglyMeasurable.restrict
    filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
    by_cases hxy : x = y
    · subst y
      simp only [F, symmetricKernelIncrement, sub_self, sub_zero, zero_mul, norm_zero]
      exact mul_nonneg (mul_nonneg hC.le (hlower.le.trans hupper))
        (Real.rpow_nonneg (by norm_num) _)
    have hyNorm : ‖y - x‖ < R := by simpa only [mem_ball, dist_eq_norm] using hy
    have hX : x ∈ B := mem_closedBall_self hR.le
    have hPlus : x + (y - x) ∈ B := by
      rw [add_sub_cancel]
      exact ball_subset_closedBall hy
    have hMinus : x - (y - x) ∈ B := by
      rw [mem_closedBall, dist_eq_norm, show x - (y - x) - x = -(y - x) by abel, norm_neg]
      exact hyNorm.le
    have hSmall := hDiff x (y - x) hX hPlus hMinus
    have hEq : symmetricKernelIncrement v x y =
        -(v (x + (y - x)) + v (x - (y - x)) - (v x + v x)) := by
      rw [add_sub_cancel]
      dsimp only [symmetricKernelIncrement]
      ring
    have hSmall' : ‖symmetricKernelIncrement v x y‖ ≤ C * ‖y - x‖ ^ 2 := by
      rw [hEq, norm_neg]
      exact hSmall
    rw [show F y = symmetricKernelIncrement v x y * (K t x y).toReal from rfl,
      norm_mul, Real.norm_eq_abs (K t x y).toReal, abs_of_nonneg ENNReal.toReal_nonneg]
    calc
      _ ≤ (C * ‖y - x‖ ^ 2) * (K t x y).toReal :=
        mul_le_mul_of_nonneg_right hSmall' ENNReal.toReal_nonneg
      _ = C * (‖y - x‖ ^ (2 : ℝ) * (K t x y).toReal) := by rw [Real.rpow_two, mul_assoc]
      _ ≤ _ := (mul_le_mul_of_nonneg_left
        (kernel_toReal_mul_rpow_le hK hlower hupper t 2 hxy) hC.le).trans_eq (by rw [mul_assoc])
  have hFar : IntegrableOn F (ball x R)ᶜ := by
    have hInt := (real_kernel_integrableOn_compl_ball hd hs hlower hupper K hK t x hR).const_mul
      (4 * M)
    apply hInt.mono' hMeas.aestronglyMeasurable.restrict
    filter_upwards [] with y
    have hPoint : |symmetricKernelIncrement v x y| ≤ 4 * M := by
      dsimp only [symmetricKernelIncrement]
      calc
        _ ≤ |v x + v x| + |v y + v (x - (y - x))| := abs_sub _ _
        _ ≤ (|v x| + |v x|) + (|v y| + |v (x - (y - x))|) :=
          add_le_add (abs_add_le _ _) (abs_add_le _ _)
        _ ≤ _ := by linarith only [hBound x, hBound y, hBound (x - (y - x))]
    rw [show F y = symmetricKernelIncrement v x y * (K t x y).toReal from rfl,
      norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
    exact mul_le_mul_of_nonneg_right hPoint ENNReal.toReal_nonneg
  exact integrableOn_univ.mp (by
    rw [← union_compl_self (ball x R)]
    exact integrableOn_union.mpr ⟨hNear, hFar⟩)

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic
