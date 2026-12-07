/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Hilbert.TruncatedForms
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.RadialIntegrals
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! A spatial exponential-weight estimate for the short-jump kernel. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

open MeasureTheory
open scoped NNReal
open MathLeanDirichletHeatKernelBounds.Internal
open MathLeanDirichletHeatKernelBounds.Internal.Variational

/-- The exponential of a nonnegative multiple of a real-valued spatial function. -/
def truncatedExponentialWeight {d : ℕ} (κ : ℝ) (φ : Space d → ℝ) : Space d → ℝ :=
  fun x => Real.exp (κ * φ x)

/-- The spatial carré-du-champ integral for the truncated kernel. -/
def truncatedExponentialWeightGamma {d : ℕ} (K : Kernel d) (ρ t κ : ℝ)
    (φ : Space d → ℝ) (x : Space d) : ℝ :=
  ∫ y : Space d,
    (truncatedExponentialWeight κ φ x - truncatedExponentialWeight κ φ y) ^ 2 *
      (jumpTruncatedKernel K ρ t x y).toReal

/-- A structural constant for the exponential-weight estimate. The radius `2` accounts
for domination of the closed truncation ball by an open ball. -/
def truncatedExponentialWeightConstant (d : ℕ) (s upper : ℝ) : ℝ :=
  upper * ((d : ℝ) * (volume : Measure (Space d)).real (Metric.ball 0 1) *
    ((2 : ℝ) ^ (2 - 2 * s) / (2 - 2 * s)))

private theorem exp_abs_sub_bound {a b M : ℝ} (ha : a ≤ M) (hb : b ≤ M) :
    |Real.exp a - Real.exp b| ≤ Real.exp M * |a - b| := by
  have hconv : Convex ℝ (Set.Icc (min a b) (max a b)) := convex_Icc _ _
  have hdiff : ∀ z ∈ Set.Icc (min a b) (max a b),
      DifferentiableAt ℝ Real.exp z := by
    intro z hz
    exact Real.differentiableAt_exp
  have hderiv : ∀ z ∈ Set.Icc (min a b) (max a b),
      ‖deriv Real.exp z‖ ≤ Real.exp M := by
    intro z hz
    rw [Real.deriv_exp, Real.norm_of_nonneg (Real.exp_pos z).le]
    exact Real.exp_le_exp.2 (le_trans hz.2 (max_le_iff.mpr ⟨ha, hb⟩))
  have h := hconv.norm_image_sub_le_of_norm_deriv_le (f := Real.exp)
    hdiff hderiv
    (show b ∈ Set.Icc (min a b) (max a b) from ⟨min_le_right _ _, le_max_right _ _⟩)
    (show a ∈ Set.Icc (min a b) (max a b) from ⟨min_le_left _ _, le_max_left _ _⟩)
  simpa only [Real.norm_eq_abs] using h

private theorem truncatedExponentialWeight_diff_bound {d : ℕ}
    {ρ κ : ℝ} (hρ : 0 < ρ) (hκ : 0 ≤ κ) (φ : Space d → ℝ)
    (hφ : LipschitzWith 1 φ) {x y : Space d}
    (hxy : ‖x - y‖ ≤ ρ) :
    |truncatedExponentialWeight κ φ x - truncatedExponentialWeight κ φ y| ≤
      truncatedExponentialWeight κ φ x * Real.exp (κ * ρ) * κ * ‖x - y‖ := by
  let a : ℝ := κ * φ x
  let b : ℝ := κ * φ y
  let M : ℝ := a + κ * ρ
  have hφdist : |φ x - φ y| ≤ ‖x - y‖ := by
    calc
      |φ x - φ y| = dist (φ x) (φ y) := by rw [Real.dist_eq]
      _ ≤ dist x y := by simpa using hφ.dist_le_mul x y
      _ = ‖x - y‖ := by rw [dist_eq_norm]
  have habs : |a - b| ≤ κ * ‖x - y‖ := by
    calc
      |a - b| = κ * |φ x - φ y| := by
        dsimp [a, b]
        rw [← mul_sub, abs_mul, abs_of_nonneg hκ]
      _ ≤ κ * ‖x - y‖ := mul_le_mul_of_nonneg_left hφdist hκ
  have hkρ : 0 ≤ κ * ρ := mul_nonneg hκ hρ.le
  have haM : a ≤ M := le_add_of_nonneg_right hkρ
  have hbM : b ≤ M := by
    have hbsub : b - a ≤ κ * ‖x - y‖ :=
      (le_abs_self (b - a)).trans ((abs_sub_comm b a).trans_le habs)
    have hdist : κ * ‖x - y‖ ≤ κ * ρ := mul_le_mul_of_nonneg_left hxy hκ
    dsimp [M]
    linarith
  have hexp := exp_abs_sub_bound haM hbM
  calc
    _ ≤ Real.exp M * |a - b| := by simpa only [a, b, truncatedExponentialWeight] using hexp
    _ ≤ Real.exp M * (κ * ‖x - y‖) :=
      mul_le_mul_of_nonneg_left habs (Real.exp_pos M).le
    _ = truncatedExponentialWeight κ φ x * Real.exp (κ * ρ) * κ * ‖x - y‖ := by
      dsimp [M, a, truncatedExponentialWeight]
      rw [Real.exp_add]
      ring

private theorem truncatedExponentialWeight_sub_sq_le {d : ℕ}
    {ρ κ : ℝ} (hρ : 0 < ρ) (hκ : 0 ≤ κ) (φ : Space d → ℝ)
    (hφ : LipschitzWith 1 φ) {x y : Space d} (hxy : ‖x - y‖ ≤ ρ) :
    (truncatedExponentialWeight κ φ x - truncatedExponentialWeight κ φ y) ^ 2 ≤
      (κ ^ 2 * Real.exp (2 * κ * ρ) * truncatedExponentialWeight κ φ x ^ 2) *
        ‖x - y‖ ^ 2 := by
  have hw : 0 ≤ truncatedExponentialWeight κ φ x := (Real.exp_pos (κ * φ x)).le
  have hprod : 0 ≤
      truncatedExponentialWeight κ φ x * Real.exp (κ * ρ) * κ * ‖x - y‖ :=
    mul_nonneg (mul_nonneg (mul_nonneg hw (Real.exp_pos _).le) hκ) (norm_nonneg _)
  have hdiff := truncatedExponentialWeight_diff_bound hρ hκ φ hφ hxy
  have hexp : Real.exp (κ * ρ) ^ 2 = Real.exp (2 * κ * ρ) := by
    rw [pow_two, ← Real.exp_add]
    exact congrArg Real.exp (by ring)
  calc
    _ ≤ (truncatedExponentialWeight κ φ x * Real.exp (κ * ρ) * κ * ‖x - y‖) ^ 2 :=
      sq_le_sq.mpr (by simpa only [abs_of_nonneg hprod] using hdiff)
    _ = (κ ^ 2 * Real.exp (κ * ρ) ^ 2 * truncatedExponentialWeight κ φ x ^ 2) *
          ‖x - y‖ ^ 2 := by ring
    _ = _ := by rw [hexp]

private def truncatedExponentialWeightIntegrand {d : ℕ} (K : Kernel d) (ρ t κ : ℝ)
    (φ : Space d → ℝ) (x : Space d) : Space d → ℝ :=
  fun y => (truncatedExponentialWeight κ φ x - truncatedExponentialWeight κ φ y) ^ 2 *
    (jumpTruncatedKernel K ρ t x y).toReal

private def truncatedExponentialWeightRadial {d : ℕ} (s ρ : ℝ) (x : Space d) :
    Space d → ℝ :=
  (Metric.ball x (2 * ρ)).indicator (fun y => ‖y - x‖ ^ (2 - ((d : ℝ) + 2 * s)))

private def truncatedExponentialWeightCoefficient {d : ℕ} (upper ρ κ : ℝ)
    (φ : Space d → ℝ) (x : Space d) : ℝ :=
  upper * (κ ^ 2 * Real.exp (2 * κ * ρ) * truncatedExponentialWeight κ φ x ^ 2)

private theorem truncatedExponentialWeightRadial_nonneg {d : ℕ} (s ρ : ℝ)
    (x y : Space d) : 0 ≤ truncatedExponentialWeightRadial s ρ x y := by
  unfold truncatedExponentialWeightRadial
  exact Set.indicator_nonneg (fun z _ => Real.rpow_nonneg (norm_nonneg (z - x)) _) y

private theorem sq_mul_le_rpow {δ k B upper r p : ℝ} (hr : 0 < r)
    (hB : 0 ≤ B) (hk : 0 ≤ k) (hδ : δ ^ 2 ≤ B * r ^ 2) (hku : k ≤ upper / r ^ p) :
    δ ^ 2 * k ≤ (upper * B) * r ^ (2 - p) := by
  calc
    δ ^ 2 * k ≤ (B * r ^ 2) * k := mul_le_mul_of_nonneg_right hδ hk
    _ ≤ (B * r ^ 2) * (upper / r ^ p) :=
      mul_le_mul_of_nonneg_left hku (mul_nonneg hB (sq_nonneg r))
    _ = (upper * B) * r ^ (2 - p) := by
      rw [Real.rpow_sub hr, Real.rpow_two]
      ring

private theorem truncatedExponentialWeightIntegrand_le {d : ℕ} {s lower upper : ℝ}
    {K : Kernel d} (hK : IsEllipticKernel s lower upper K)
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    {ρ κ : ℝ} (hρ : 0 < ρ) (hκ : 0 ≤ κ) (φ : Space d → ℝ)
    (hφ : LipschitzWith 1 φ) (t : ℝ) (x y : Space d) :
    truncatedExponentialWeightIntegrand K ρ t κ φ x y ≤
      truncatedExponentialWeightCoefficient upper ρ κ φ x *
        truncatedExponentialWeightRadial s ρ x y := by
  have hB : 0 ≤ κ ^ 2 * Real.exp (2 * κ * ρ) * truncatedExponentialWeight κ φ x ^ 2 :=
    mul_nonneg (mul_nonneg (sq_nonneg κ) (Real.exp_pos _).le) (sq_nonneg _)
  have hradial : 0 ≤ truncatedExponentialWeightCoefficient upper ρ κ φ x *
      truncatedExponentialWeightRadial s ρ x y :=
    mul_nonneg (mul_nonneg (hlower.le.trans hupper) hB)
      (truncatedExponentialWeightRadial_nonneg s ρ x y)
  by_cases hxy : x = y
  · subst y
    rw [truncatedExponentialWeightIntegrand, sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0),
      zero_mul]
    exact hradial
  · by_cases hcut : ‖x - y‖ ≤ ρ
    · have hr : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
      have hball : y ∈ Metric.ball x (2 * ρ) := by
        rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev y x]
        exact hcut.trans_lt (by linarith only [hρ])
      have hk : (K t x y).toReal ≤ upper / ‖x - y‖ ^ ((d : ℝ) + 2 * s) :=
        (kernel_toReal_bounds hK hlower hupper t hxy).2
      rw [truncatedExponentialWeightIntegrand, jumpTruncatedKernel, ite_eq_left hcut,
        truncatedExponentialWeightRadial, Set.indicator_of_mem hball, norm_sub_rev y x,
        truncatedExponentialWeightCoefficient]
      exact sq_mul_le_rpow hr hB ENNReal.toReal_nonneg
        (truncatedExponentialWeight_sub_sq_le hρ hκ φ hφ hcut) hk
    · rw [truncatedExponentialWeightIntegrand, jumpTruncatedKernel, ite_eq_right hcut,
        ENNReal.toReal_zero, mul_zero]
      exact hradial

private theorem truncatedExponentialWeightIntegrand_measurable
    {d : ℕ} {s lower upper : ℝ} {K : Kernel d} (hK : IsEllipticKernel s lower upper K)
    (ρ t κ : ℝ) (φ : Space d → ℝ) (hφ : LipschitzWith 1 φ) (x : Space d) :
    Measurable (truncatedExponentialWeightIntegrand K ρ t κ φ x) := by
  have hκφ : Continuous (fun y : Space d => κ * φ y) :=
    continuous_const.mul hφ.continuous
  have hw : Measurable (truncatedExponentialWeight κ φ) :=
    (Real.continuous_exp.comp hκφ).measurable
  have hpair : Measurable (fun z : Space d × Space d =>
      jumpTruncatedKernel K ρ t z.1 z.2) :=
    Measurable.of_uncurry_left
      (f := fun (τ : ℝ) (z : Space d × Space d) => jumpTruncatedKernel K ρ τ z.1 z.2)
      (jumpTruncatedKernel_measurable hK ρ) (x := t)
  have hsection : Measurable (jumpTruncatedKernel K ρ t x) :=
    Measurable.of_uncurry_left (f := jumpTruncatedKernel K ρ t) hpair (x := x)
  have hdiff := (measurable_const.sub hw :
      Measurable (fun y => truncatedExponentialWeight κ φ x - truncatedExponentialWeight κ φ y))
  exact (hdiff.pow_const (2 : ℕ)).mul (ENNReal.measurable_toReal.comp hsection)

private theorem truncatedExponentialWeightIntegrand_integrable {d : ℕ} {K : Kernel d}
    {ρ t κ : ℝ} {φ : Space d → ℝ} {x : Space d} {g : Space d → ℝ}
    (hg : Integrable g volume)
    (hmeas : Measurable (truncatedExponentialWeightIntegrand K ρ t κ φ x))
    (hle : truncatedExponentialWeightIntegrand K ρ t κ φ x ≤ g) :
    Integrable (truncatedExponentialWeightIntegrand K ρ t κ φ x) volume := by
  refine hg.mono_nonneg hmeas.aestronglyMeasurable (ae_of_all _ ?_) (ae_of_all _ hle)
  intro y
  exact mul_nonneg (sq_nonneg _) ENNReal.toReal_nonneg

private theorem truncatedExponentialWeightRadial_integrable {d : ℕ} (hd : 0 < d)
    {s ρ : ℝ} (hs1 : s < 1) (hρ : 0 < ρ) (x : Space d) :
    Integrable (truncatedExponentialWeightRadial s ρ x) volume := by
  have ha : -(d : ℝ) < 2 - ((d : ℝ) + 2 * s) := by linarith only [hs1]
  have hR : 0 < 2 * ρ := mul_pos (by norm_num) hρ
  unfold truncatedExponentialWeightRadial
  exact (integrableOn_norm_rpow_ball hd ha x hR).integrable_indicator measurableSet_ball

private theorem integral_truncatedExponentialWeightRadial {d : ℕ} (hd : 0 < d)
    {s ρ : ℝ} (hs1 : s < 1) (hρ : 0 < ρ) (x : Space d) :
    (∫ y : Space d, truncatedExponentialWeightRadial s ρ x y) =
      (d : ℝ) * (volume : Measure (Space d)).real (Metric.ball 0 1) *
        ((2 * ρ) ^ (2 - 2 * s) / (2 - 2 * s)) := by
  have ha : -(d : ℝ) < 2 - ((d : ℝ) + 2 * s) := by linarith only [hs1]
  have hR : 0 < 2 * ρ := mul_pos (by norm_num) hρ
  have hda : (d : ℝ) + (2 - ((d : ℝ) + 2 * s)) = 2 - 2 * s := by ring
  rw [truncatedExponentialWeightRadial, integral_indicator measurableSet_ball,
    integral_norm_rpow_ball hd ha x hR, hda]

private theorem integral_mul_truncatedExponentialWeightRadial {d : ℕ} (hd : 0 < d)
    {s ρ : ℝ} (hs1 : s < 1) (hρ : 0 < ρ) (upper κ : ℝ) (φ : Space d → ℝ)
    (x : Space d) :
    (∫ y : Space d, truncatedExponentialWeightCoefficient upper ρ κ φ x *
        truncatedExponentialWeightRadial s ρ x y) =
      truncatedExponentialWeightConstant d s upper *
        ((κ ^ 2 * Real.exp (2 * κ * ρ) * ρ ^ (2 - 2 * s)) *
          truncatedExponentialWeight κ φ x ^ 2) := by
  have hscale : (2 * ρ) ^ (2 - 2 * s) = (2 : ℝ) ^ (2 - 2 * s) * ρ ^ (2 - 2 * s) :=
    Real.mul_rpow (by norm_num) hρ.le
  rw [integral_const_mul, integral_truncatedExponentialWeightRadial hd hs1 hρ x, hscale,
    truncatedExponentialWeightCoefficient, truncatedExponentialWeightConstant]
  ring

/-- Integrability and the exact quantitative short-jump bound for an exponential of a
`1`-Lipschitz function. The constant depends only on dimension, order, and the kernel upper
constant. -/
theorem truncatedExponentialWeightGamma_integrable_and_le
    {d : ℕ} {s lower upper : ℝ} {K : Kernel d}
    (hd : 0 < d) (_hs : 0 < s) (hs1 : s < 1)
    (hK : IsEllipticKernel s lower upper K)
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (ρ κ : ℝ) (hρ : 0 < ρ) (hκ : 0 ≤ κ)
    (φ : Space d → ℝ) (hφ : LipschitzWith 1 φ)
    (t : ℝ) (x : Space d) :
    Integrable
        (fun y : Space d =>
          (truncatedExponentialWeight κ φ x - truncatedExponentialWeight κ φ y) ^ 2 *
            (jumpTruncatedKernel K ρ t x y).toReal)
        (volume : Measure (Space d)) ∧
      truncatedExponentialWeightGamma K ρ t κ φ x ≤
        truncatedExponentialWeightConstant d s upper *
          ((κ ^ 2 * Real.exp (2 * κ * ρ) * ρ ^ (2 - 2 * s)) *
            truncatedExponentialWeight κ φ x ^ 2) := by
  have hmajorant : Integrable
      (fun y : Space d => truncatedExponentialWeightCoefficient upper ρ κ φ x *
        truncatedExponentialWeightRadial s ρ x y) volume :=
    (truncatedExponentialWeightRadial_integrable hd hs1 hρ x).const_mul _
  have hle : truncatedExponentialWeightIntegrand K ρ t κ φ x ≤
      (fun y : Space d => truncatedExponentialWeightCoefficient upper ρ κ φ x *
        truncatedExponentialWeightRadial s ρ x y) :=
    truncatedExponentialWeightIntegrand_le hK hlower hupper hρ hκ φ hφ t x
  have hJ : Integrable (truncatedExponentialWeightIntegrand K ρ t κ φ x) volume :=
    truncatedExponentialWeightIntegrand_integrable hmajorant
      (truncatedExponentialWeightIntegrand_measurable hK ρ t κ φ hφ x) hle
  refine ⟨hJ, ?_⟩
  calc
    truncatedExponentialWeightGamma K ρ t κ φ x =
        ∫ y : Space d, truncatedExponentialWeightIntegrand K ρ t κ φ x y := rfl
    _ ≤ ∫ y : Space d, truncatedExponentialWeightCoefficient upper ρ κ φ x *
        truncatedExponentialWeightRadial s ρ x y :=
      integral_mono hJ hmajorant hle
    _ = _ := integral_mul_truncatedExponentialWeightRadial hd hs1 hρ upper κ φ x

/-- A bounded-above Lipschitz profile gives a bounded Lipschitz squared
exponential weight for the energy-space multiplier. -/
theorem truncatedExponentialWeight_sq_bounded_lipschitz
    {d : ℕ} {κ B : ℝ} (hκ : 0 ≤ κ)
    (φ : Space d → ℝ) (hφ : LipschitzWith 1 φ) (hBound : ∀ x, φ x ≤ B) :
    (∀ x, |truncatedExponentialWeight κ φ x ^ 2| ≤ Real.exp (2 * κ * B)) ∧
      ∃ L : ℝ≥0, LipschitzWith L (fun x => truncatedExponentialWeight κ φ x ^ 2) := by
  let w := truncatedExponentialWeight κ φ
  let Λ := Real.exp (2 * κ * B)
  have hΛ : 0 < Λ := Real.exp_pos _
  have hκ₂ : 0 ≤ 2 * κ := by positivity
  have hExp (x : Space d) : w x ^ 2 = Real.exp (2 * κ * φ x) := by
    dsimp only [w, truncatedExponentialWeight]
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  have hB (x : Space d) : 2 * κ * φ x ≤ 2 * κ * B :=
    mul_le_mul_of_nonneg_left (hBound x) hκ₂
  refine ⟨fun x => ?_, ⟨⟨Λ * (2 * κ), mul_nonneg hΛ.le hκ₂⟩, ?_⟩⟩
  · change |w x ^ 2| ≤ Λ
    rw [abs_of_nonneg (sq_nonneg _), hExp]
    exact Real.exp_le_exp.mpr (hB x)
  · apply LipschitzWith.of_dist_le_mul
    intro x y
    change dist (w x ^ 2) (w y ^ 2) ≤ (Λ * (2 * κ)) * dist x y
    rw [Real.dist_eq, hExp, hExp]
    have hDiff : |φ x - φ y| ≤ dist x y := by
      rw [← Real.dist_eq]
      simpa only [NNReal.coe_one, one_mul] using hφ.dist_le_mul x y
    calc
      _ ≤ Λ * |2 * κ * φ x - 2 * κ * φ y| := exp_abs_sub_bound (hB x) (hB y)
      _ = (Λ * (2 * κ)) * |φ x - φ y| := by
        rw [← mul_sub, abs_mul, abs_of_nonneg hκ₂, mul_assoc]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hDiff (mul_nonneg hΛ.le hκ₂)

end MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

end
