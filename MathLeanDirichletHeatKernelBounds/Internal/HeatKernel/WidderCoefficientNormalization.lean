/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.KernelBasics

/-! Coefficient and clock conventions in the whole-space estimate of
Liao–Weidner. Their weak spatial form is the double integral without a
prefactor. The manuscript uses half of the double integral. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

open MeasureTheory Metric Set
open scoped ENNReal

/-- The coefficient in the cited, unhalved, double-integral convention
on the elapsed-time clock starting at `a`. -/
def widderShiftedKernel {d : ℕ} (a : ℝ) (K : Kernel d) : Kernel d :=
  fun t x y => ENNReal.ofReal (1 / 2) * K (a + t) x y

/-- The change of convention halves both ellipticity constants. -/
theorem widderShiftedKernel_elliptic {d : ℕ} {s lower upper : ℝ} {K : Kernel d}
    (hK : IsEllipticKernel s lower upper K) (a : ℝ) :
    IsEllipticKernel s (lower / 2) (upper / 2) (widderShiftedKernel a K) := by
  refine ⟨?_, ?_, ?_⟩
  · exact measurable_const.mul (hK.1.comp
      ((measurable_const.add measurable_fst).prodMk measurable_snd))
  · intro t x y
    unfold widderShiftedKernel
    rw [hK.2.1 (a + t) x y]
  · intro t x y hxy
    have hscale (c : ℝ) :
        ENNReal.ofReal (c / 2 / ‖x - y‖ ^ ((d : ℝ) + 2 * s)) =
          ENNReal.ofReal (1 / 2) * ENNReal.ofReal (c / ‖x - y‖ ^ ((d : ℝ) + 2 * s)) := by
      rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      congr 1
      ring
    simpa only [widderShiftedKernel, hscale] using
      And.intro (mul_le_mul_of_nonneg_left (hK.2.2 (a + t) x y hxy).1 zero_le)
        (mul_le_mul_of_nonneg_left (hK.2.2 (a + t) x y hxy).2 zero_le)

/-- The unhalved cited bilinear form is exactly the manuscript's energy
at physical time `a + t`, also for signed tests. -/
theorem widderShiftedKernel_bilinear_form {d : ℕ} (a t : ℝ) (K : Kernel d)
    (v w : Space d → ℝ) :
    (∫ x, ∫ y, (v x - v y) * (w x - w y) * (widderShiftedKernel a K t x y).toReal) =
      energyForm K (a + t) v w := by
  unfold widderShiftedKernel energyForm
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  simp_rw [show ∀ x y : Space d,
    (v x - v y) * (w x - w y) * (1 / 2 * (K (a + t) x y).toReal) =
      1 / 2 * ((v x - v y) * (w x - w y) * (K (a + t) x y).toReal) by intros; ring]
  simp_rw [integral_const_mul]

/-- The cited regional coercivity on each ball follows by integrating the
manuscript's pointwise lower bound. The nonnegative integral version includes
every local fractional Sobolev function. -/
theorem widderShiftedKernel_ball_coercivity {d : ℕ} {s lower upper : ℝ} {K : Kernel d}
    (hK : IsEllipticKernel s lower upper K) (hlower : 0 < lower) (hupper : lower ≤ upper)
    (a t : ℝ) (x₀ : Space d) (R : ℝ) (v : Space d → ℝ) :
    ENNReal.ofReal (lower / 2) *
        (∫⁻ z in ball x₀ R ×ˢ ball x₀ R, ENNReal.ofReal
          ((v z.1 - v z.2) ^ 2 / ‖z.1 - z.2‖ ^ ((d : ℝ) + 2 * s))) ≤
      ∫⁻ z in ball x₀ R ×ˢ ball x₀ R, ENNReal.ofReal
        ((v z.1 - v z.2) ^ 2 * (widderShiftedKernel a K t z.1 z.2).toReal) := by
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro z
  dsimp only
  rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ lower / 2)]
  apply ENNReal.ofReal_le_ofReal
  by_cases heq : z.1 = z.2
  · simp [heq]
  · have hlow := (kernel_toReal_bounds (widderShiftedKernel_elliptic hK a)
        (half_pos hlower) (by linarith only [hupper]) t heq).1
    calc
      _ = (v z.1 - v z.2) ^ 2 * (lower / 2 / ‖z.1 - z.2‖ ^ ((d : ℝ) + 2 * s)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hlow (sq_nonneg _)

end MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

end
