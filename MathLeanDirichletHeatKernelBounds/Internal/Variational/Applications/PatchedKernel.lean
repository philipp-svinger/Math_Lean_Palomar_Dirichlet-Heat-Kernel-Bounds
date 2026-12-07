/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.MeasureBasics
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-! The literal smooth cutoff patch of an elliptic jump kernel. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications

open MeasureTheory Set
open MathLeanDirichletHeatKernelBounds
open scoped ENNReal

variable {d : ℕ}

/-- The bump centered at zero with inner radius `7/9` and outer radius `8/9`. -/
def patchCutoffBump : ContDiffBump (0 : Space d) :=
  ⟨7 / 9, 8 / 9, by norm_num, by norm_num⟩

/-- The literal function underlying `patchCutoffBump`. -/
def patchCutoff : Space d → ℝ := patchCutoffBump

/-- Whole-carrier formula for the chosen Mathlib bump, including its transition
annulus. -/
theorem patchCutoff_eq (x : Space d) :
    patchCutoff x =
      (someContDiffBumpBase (Space d)).toFun
        (((8 : ℝ) / 9) / ((7 : ℝ) / 9))
        (((7 : ℝ) / 9)⁻¹ • (x - (0 : Space d))) := by
  simp only [patchCutoff, ContDiffBump.apply, patchCutoffBump]

theorem patchCutoff_contDiff :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (patchCutoff (d := d)) := by
  simpa only [patchCutoff] using
    ((patchCutoffBump (d := d)).contDiff (n := ⊤))

theorem patchCutoff_mem_Icc (x : Space d) :
    patchCutoff x ∈ Icc (0 : ℝ) 1 := by
  exact ⟨(patchCutoffBump (d := d)).nonneg,
    (patchCutoffBump (d := d)).le_one⟩

theorem patchCutoff_one {x : Space d}
    (hx : x ∈ Metric.closedBall 0 (7 / 9 : ℝ)) : patchCutoff x = 1 := by
  simpa only [patchCutoff] using
    (patchCutoffBump (d := d)).one_of_mem_closedBall hx

theorem patchCutoff_support :
    Function.support (patchCutoff (d := d)) = Metric.ball 0 (8 / 9 : ℝ) := by
  simpa only [patchCutoff, patchCutoffBump] using
    (patchCutoffBump (d := d)).support_eq

theorem patchCutoff_zero_of_not_mem_ball {x : Space d}
    (hx : x ∉ Metric.ball 0 (8 / 9 : ℝ)) : patchCutoff x = 0 := by
  have hx' : x ∉ Function.support (patchCutoff (d := d)) := by
    simpa only [patchCutoff_support] using hx
  change ¬ patchCutoff x ≠ 0 at hx'
  exact Classical.not_not.mp hx'

theorem patchCutoff_hasCompactSupport :
    HasCompactSupport (patchCutoff (d := d)) := by
  simpa only [patchCutoff] using
    (patchCutoffBump (d := d)).hasCompactSupport

/-- The patched kernel, defined also on the diagonal using extended nonnegative real powers. -/
def patchedKernel (K : Kernel d) (s lambda Lambda : ℝ)
    (_hlambda : 0 < lambda) (_hLambda : lambda ≤ Lambda) : Kernel d :=
  fun t x y =>
    ENNReal.ofReal (patchCutoff x * patchCutoff y) * K t x y +
      ENNReal.ofReal ((lambda + Lambda) / 2) *
        ENNReal.ofReal (1 - (patchCutoff x * patchCutoff y)) *
          (ENNReal.ofReal (‖x - y‖)) ^ (-((d : ℝ) + 2 * s))

/-- Full-carrier characterization of `patchedKernel`, including its literal
diagonal values. -/
theorem patchedKernel_eq (K : Kernel d) (s lambda Lambda : ℝ)
    (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda)
    (t : ℝ) (x y : Space d) :
    patchedKernel K s lambda Lambda hlambda hLambda t x y =
      ENNReal.ofReal (patchCutoff x * patchCutoff y) * K t x y +
        ENNReal.ofReal ((lambda + Lambda) / 2) *
          ENNReal.ofReal (1 - (patchCutoff x * patchCutoff y)) *
            (ENNReal.ofReal (‖x - y‖)) ^ (-((d : ℝ) + 2 * s)) := rfl

/-- On the diagonal, the fractional factor is the natural ENNReal infinity
when the standing exponent is positive. The full expression retains the literal
complement coefficient, including zero-times-infinity when it vanishes. -/
theorem patchedKernel_diagonal (K : Kernel d) {s lambda Lambda : ℝ}
    (hs : 0 < s) (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda)
    (t : ℝ) (x : Space d) :
    patchedKernel K s lambda Lambda hlambda hLambda t x x =
      ENNReal.ofReal (patchCutoff x * patchCutoff x) * K t x x +
        ENNReal.ofReal ((lambda + Lambda) / 2) *
          ENNReal.ofReal (1 - (patchCutoff x * patchCutoff x)) * ⊤ := by
  rw [patchedKernel_eq K s lambda Lambda hlambda hLambda t x x]
  have hp : 0 < (d : ℝ) + 2 * s := by positivity
  simp only [sub_self, norm_zero, ENNReal.ofReal_zero,
    ENNReal.zero_rpow_of_neg (neg_lt_zero.mpr hp)]

private theorem patchCutoff_product_mem_Icc (x y : Space d) :
    patchCutoff x * patchCutoff y ∈ Icc (0 : ℝ) 1 := by
  have hx := patchCutoff_mem_Icc (d := d) x
  have hy := patchCutoff_mem_Icc (d := d) y
  refine ⟨mul_nonneg hx.1 hy.1, ?_⟩
  calc
    patchCutoff x * patchCutoff y ≤ 1 * 1 :=
      mul_le_mul hx.2 hy.2 hy.1 zero_le_one
    _ = 1 := by norm_num

private theorem patchCutoff_weight_add_complement (x y : Space d) :
    ENNReal.ofReal (patchCutoff x * patchCutoff y) +
      ENNReal.ofReal (1 - (patchCutoff x * patchCutoff y)) = 1 := by
  have hθ := patchCutoff_product_mem_Icc (d := d) x y
  have hcomp : 0 ≤ 1 - (patchCutoff x * patchCutoff y) := sub_nonneg.mpr hθ.2
  have hsum : patchCutoff x * patchCutoff y +
      (1 - (patchCutoff x * patchCutoff y)) = 1 := by ring
  rw [← ENNReal.ofReal_add hθ.1 hcomp, hsum, ENNReal.ofReal_one]

private theorem patch_ofReal_fraction (a s : ℝ) {x y : Space d}
    (hxy : x ≠ y) :
    ENNReal.ofReal (a / ‖x - y‖ ^ ((d : ℝ) + 2 * s)) =
      ENNReal.ofReal a *
        (ENNReal.ofReal (‖x - y‖)) ^ (-((d : ℝ) + 2 * s)) := by
  have hr : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have hrpow : 0 < ‖x - y‖ ^ ((d : ℝ) + 2 * s) :=
    Real.rpow_pos_of_pos hr _
  calc
    ENNReal.ofReal (a / ‖x - y‖ ^ ((d : ℝ) + 2 * s)) =
        ENNReal.ofReal a / ENNReal.ofReal (‖x - y‖ ^ ((d : ℝ) + 2 * s)) :=
      ENNReal.ofReal_div_of_pos hrpow
    _ = ENNReal.ofReal a *
        (ENNReal.ofReal (‖x - y‖)) ^ (-((d : ℝ) + 2 * s)) := by
      rw [div_eq_mul_inv, ENNReal.rpow_neg, ENNReal.ofReal_rpow_of_pos hr]

private theorem ennreal_weighted_lower {w v a b z : ℝ≥0∞}
    (hwv : w + v = 1) (hza : z ≤ a) (hzb : z ≤ b) :
    z ≤ w * a + v * b := by
  calc
    z = (w + v) * z := by rw [hwv]; simp
    _ = w * z + v * z := add_mul _ _ _
    _ ≤ w * a + v * b :=
      add_le_add (mul_le_mul_right hza w) (mul_le_mul_right hzb v)

private theorem ennreal_weighted_upper {w v a b z : ℝ≥0∞}
    (hwv : w + v = 1) (haz : a ≤ z) (hbz : b ≤ z) :
    w * a + v * b ≤ z := by
  calc
    w * a + v * b ≤ w * z + v * z :=
      add_le_add (mul_le_mul_right haz w) (mul_le_mul_right hbz v)
    _ = (w + v) * z := (add_mul _ _ _).symm
    _ = z := by rw [hwv]; simp

/-- Joint measurability follows from the source kernel and the continuous
cutoff and distance maps. -/
theorem patchedKernel_measurable {s lambda Lambda : ℝ} {K : Kernel d}
    (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda)
    (hK : IsEllipticKernel s lambda Lambda K) :
    Measurable (fun z : ℝ × Space d × Space d =>
      patchedKernel K s lambda Lambda hlambda hLambda z.1 z.2.1 z.2.2) := by
  have hφ : Measurable (patchCutoff (d := d)) :=
    (patchCutoff_contDiff (d := d)).continuous.measurable
  have hφx : Measurable (fun z : ℝ × Space d × Space d => patchCutoff z.2.1) :=
    hφ.comp measurable_snd.fst
  have hφy : Measurable (fun z : ℝ × Space d × Space d => patchCutoff z.2.2) :=
    hφ.comp measurable_snd.snd
  have hθ : Measurable (fun z : ℝ × Space d × Space d =>
      patchCutoff z.2.1 * patchCutoff z.2.2) := hφx.mul hφy
  have hcompReal : Measurable (fun z : ℝ × Space d × Space d =>
      1 - (patchCutoff z.2.1 * patchCutoff z.2.2)) := measurable_const.sub hθ
  have hweight : Measurable (fun z : ℝ × Space d × Space d =>
      ENNReal.ofReal (patchCutoff z.2.1 * patchCutoff z.2.2)) :=
    ENNReal.measurable_ofReal.comp hθ
  have hcomplement : Measurable (fun z : ℝ × Space d × Space d =>
      ENNReal.ofReal (1 - (patchCutoff z.2.1 * patchCutoff z.2.2))) :=
    ENNReal.measurable_ofReal.comp hcompReal
  have hdiff : Continuous (fun z : ℝ × Space d × Space d => z.2.1 - z.2.2) :=
    (continuous_snd.fst).sub continuous_snd.snd
  have hnorm : Measurable (fun z : ℝ × Space d × Space d =>
      ENNReal.ofReal ‖z.2.1 - z.2.2‖) :=
    ENNReal.measurable_ofReal.comp (continuous_norm.comp hdiff).measurable
  have hfrac : Measurable (fun z : ℝ × Space d × Space d =>
      (ENNReal.ofReal ‖z.2.1 - z.2.2‖) ^ (-((d : ℝ) + 2 * s))) :=
    (ENNReal.continuous_rpow_const (y := -((d : ℝ) + 2 * s))).measurable.comp hnorm
  change Measurable (fun z : ℝ × Space d × Space d =>
    ENNReal.ofReal (patchCutoff z.2.1 * patchCutoff z.2.2) *
        K z.1 z.2.1 z.2.2 +
      ENNReal.ofReal ((lambda + Lambda) / 2) *
        ENNReal.ofReal (1 - (patchCutoff z.2.1 * patchCutoff z.2.2)) *
          (ENNReal.ofReal ‖z.2.1 - z.2.2‖) ^ (-((d : ℝ) + 2 * s)))
  exact (hweight.mul hK.1).add ((measurable_const.mul hcomplement).mul hfrac)

/-- Symmetry is preserved because both cutoff multipliers commute and the
fractional factor depends only on the norm of the difference. -/
theorem patchedKernel_symmetric {s lambda Lambda : ℝ} {K : Kernel d}
    (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda)
    (hK : IsEllipticKernel s lambda Lambda K)
    (t : ℝ) (x y : Space d) :
    patchedKernel K s lambda Lambda hlambda hLambda t x y =
      patchedKernel K s lambda Lambda hlambda hLambda t y x := by
  have hθ : patchCutoff x * patchCutoff y = patchCutoff y * patchCutoff x :=
    mul_comm _ _
  have hdist : ‖x - y‖ = ‖y - x‖ := by
    rw [show y - x = -(x - y) by abel, norm_neg]
  change
    ENNReal.ofReal (patchCutoff x * patchCutoff y) * K t x y +
        ENNReal.ofReal ((lambda + Lambda) / 2) *
          ENNReal.ofReal (1 - (patchCutoff x * patchCutoff y)) *
            (ENNReal.ofReal (‖x - y‖)) ^ (-((d : ℝ) + 2 * s)) =
      ENNReal.ofReal (patchCutoff y * patchCutoff x) * K t y x +
        ENNReal.ofReal ((lambda + Lambda) / 2) *
          ENNReal.ofReal (1 - (patchCutoff y * patchCutoff x)) *
            (ENNReal.ofReal (‖y - x‖)) ^ (-((d : ℝ) + 2 * s))
  rw [hθ, hK.2.1 t x y, hdist]

/-- The patched kernel agrees with the original on the entire inner closed
ball in both variables. -/
theorem patchedKernel_eq_original_of_mem_closedBall
    (K : Kernel d) (s lambda Lambda : ℝ)
    (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda)
    (t : ℝ) {x y : Space d}
    (hx : x ∈ Metric.closedBall 0 (7 / 9 : ℝ))
    (hy : y ∈ Metric.closedBall 0 (7 / 9 : ℝ)) :
    patchedKernel K s lambda Lambda hlambda hLambda t x y = K t x y := by
  rw [patchedKernel_eq K s lambda Lambda hlambda hLambda t x y,
    patchCutoff_one hx, patchCutoff_one hy]
  simp only [one_mul, ENNReal.ofReal_one, sub_self, ENNReal.ofReal_zero,
    mul_zero, zero_mul, add_zero]

/-- Outside the support ball in either variable, the patched kernel is exactly
the averaged fractional kernel, on the whole carrier including the diagonal. -/
theorem patchedKernel_eq_fractional_of_not_mem_ball
    (K : Kernel d) (s lambda Lambda : ℝ)
    (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda)
    (t : ℝ) (x y : Space d)
    (hout : x ∉ Metric.ball 0 (8 / 9 : ℝ) ∨
      y ∉ Metric.ball 0 (8 / 9 : ℝ)) :
    patchedKernel K s lambda Lambda hlambda hLambda t x y =
      ENNReal.ofReal ((lambda + Lambda) / 2) *
        (ENNReal.ofReal (‖x - y‖)) ^ (-((d : ℝ) + 2 * s)) := by
  rw [patchedKernel_eq K s lambda Lambda hlambda hLambda t x y]
  rcases hout with hx | hy
  · rw [patchCutoff_zero_of_not_mem_ball hx]
    simp only [zero_mul, ENNReal.ofReal_zero, sub_zero, ENNReal.ofReal_one, mul_one, zero_add]
  · rw [patchCutoff_zero_of_not_mem_ball hy]
    simp only [zero_mul, mul_zero, ENNReal.ofReal_zero, sub_zero,
      ENNReal.ofReal_one, mul_one, zero_add]

/-- The literal cutoff patch has the same ellipticity constants as its source
kernel, on the source parameter range. -/
theorem patchedKernel_isElliptic {s lambda Lambda : ℝ} {K : Kernel d}
    (_hs : 0 < s) (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda)
    (hK : IsEllipticKernel s lambda Lambda K) :
    IsEllipticKernel s lambda Lambda (patchedKernel K s lambda Lambda hlambda hLambda) := by
  refine ⟨patchedKernel_measurable hlambda hLambda hK,
    patchedKernel_symmetric hlambda hLambda hK, ?_⟩
  intro t x y hxy
  let w : ℝ≥0∞ := ENNReal.ofReal (patchCutoff x * patchCutoff y)
  let v : ℝ≥0∞ := ENNReal.ofReal (1 - (patchCutoff x * patchCutoff y))
  let m : ℝ := (lambda + Lambda) / 2
  let J : ℝ≥0∞ := (ENNReal.ofReal (‖x - y‖)) ^ (-((d : ℝ) + 2 * s))
  have hwv : w + v = 1 := by
    dsimp [w, v]
    exact patchCutoff_weight_add_complement (d := d) x y
  have hmidLo : lambda ≤ m := by
    dsimp [m]
    linarith
  have hmidHi : m ≤ Lambda := by
    dsimp [m]
    linarith
  have hbaseLo : ENNReal.ofReal lambda * J ≤ K t x y := by
    dsimp [J]
    rw [← patch_ofReal_fraction lambda s hxy]
    exact (hK.2.2 t x y hxy).1
  have hbaseHi : K t x y ≤ ENNReal.ofReal Lambda * J := by
    dsimp [J]
    rw [← patch_ofReal_fraction Lambda s hxy]
    exact (hK.2.2 t x y hxy).2
  have hmidLo' : ENNReal.ofReal lambda * J ≤ ENNReal.ofReal m * J := by
    simpa only [mul_comm] using mul_le_mul_right (ENNReal.ofReal_le_ofReal hmidLo) J
  have hmidHi' : ENNReal.ofReal m * J ≤ ENNReal.ofReal Lambda * J := by
    simpa only [mul_comm] using mul_le_mul_right (ENNReal.ofReal_le_ofReal hmidHi) J
  have hformula :
      patchedKernel K s lambda Lambda hlambda hLambda t x y =
        w * K t x y + v * (ENNReal.ofReal m * J) := by
    dsimp [patchedKernel, w, v, m, J]
    ac_rfl
  refine ⟨?_, ?_⟩
  · calc
      ENNReal.ofReal (lambda / ‖x - y‖ ^ ((d : ℝ) + 2 * s)) ≤
          w * K t x y + v * (ENNReal.ofReal m * J) := by
        rw [patch_ofReal_fraction lambda s hxy]
        exact ennreal_weighted_lower hwv hbaseLo hmidLo'
      _ = patchedKernel K s lambda Lambda hlambda hLambda t x y := hformula.symm
  · calc
      patchedKernel K s lambda Lambda hlambda hLambda t x y ≤
          ENNReal.ofReal (Lambda / ‖x - y‖ ^ ((d : ℝ) + 2 * s)) := by
        rw [hformula, patch_ofReal_fraction Lambda s hxy]
        exact ennreal_weighted_upper hwv hbaseHi hmidHi'
      _ = ENNReal.ofReal (Lambda / ‖x - y‖ ^ ((d : ℝ) + 2 * s)) := rfl

end MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications
