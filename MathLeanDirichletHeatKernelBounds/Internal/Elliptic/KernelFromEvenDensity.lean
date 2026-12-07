/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Interface.Definitions
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Tactic.FunProp

/-! Recovering an elliptic translation-invariant kernel from an even bounded
measurable normalized density. The formulas are explicit; no canonical choice
of a representative is introduced. -/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace MathLeanDirichletHeatKernelBounds.Internal

variable {d : ℕ}

/-- An even measurable density with pointwise bounds produces a kernel with
exactly the interface's measurability, symmetry, and off-diagonal bounds. -/
theorem isEllipticKernel_of_even_bounded_density
    (s a b : ℝ) (ρ : Space d → ℝ) (hρ : Measurable ρ)
    (heven : ∀ h, ρ (-h) = ρ h)
    (hbound : ∀ h, a ≤ ρ h ∧ ρ h ≤ b) :
    IsEllipticKernel s a b
      (fun _ x y => ENNReal.ofReal (ρ (y - x) / ‖y - x‖ ^ ((d : ℝ) + 2 * s))) := by
  refine ⟨?_, ?_, ?_⟩
  · fun_prop
  · intro t x y
    dsimp only
    have he : ρ (x - y) = ρ (y - x) := by
      simpa only [neg_sub] using heven (y - x)
    rw [he, norm_sub_rev y x]
  · intro t x y _hxy
    have hp : 0 ≤ ‖y - x‖ ^ ((d : ℝ) + 2 * s) :=
      Real.rpow_nonneg (norm_nonneg _) _
    rw [norm_sub_rev x y]
    exact ⟨ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (hbound (y - x)).1 hp),
      ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (hbound (y - x)).2 hp)⟩

/-- The density formula is invariant under simultaneous translations. -/
theorem density_kernel_translation_invariant
    (s : ℝ) (ρ : Space d → ℝ) (x y z : Space d) :
    ENNReal.ofReal (ρ ((y + z) - (x + z)) /
      ‖(y + z) - (x + z)‖ ^ ((d : ℝ) + 2 * s)) =
    ENNReal.ofReal (ρ (y - x) / ‖y - x‖ ^ ((d : ℝ) + 2 * s)) := by
  rw [add_sub_add_right_eq_sub]

/-- Off the origin, normalizing the reconstructed kernel recovers its density.
No assertion is needed about the unconstrained diagonal. -/
theorem density_kernel_normalization
    (s : ℝ) (ρ : Space d → ℝ) (hρ : ∀ h, 0 ≤ ρ h)
    (h : Space d) (hh : h ≠ 0) :
    (ENNReal.ofReal (ρ (h - 0) / ‖h - 0‖ ^ ((d : ℝ) + 2 * s))).toReal *
      ‖h‖ ^ ((d : ℝ) + 2 * s) = ρ h := by
  simp only [sub_zero]
  have hp : 0 < ‖h‖ ^ ((d : ℝ) + 2 * s) :=
    Real.rpow_pos_of_pos (norm_pos_iff.mpr hh) _
  rw [ENNReal.toReal_ofReal (div_nonneg (hρ h) hp.le), div_mul_cancel₀ _ hp.ne']

end MathLeanDirichletHeatKernelBounds.Internal
