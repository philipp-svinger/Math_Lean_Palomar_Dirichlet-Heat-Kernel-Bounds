/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.KernelBasics

/-! Reusable mathematical consequences and concrete adapters. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.KernelBasics

open MeasureTheory Set
open MathLeanDirichletHeatKernelBounds.Internal

variable {d : ℕ}

/-- A public kernel with arbitrary off-diagonal values and infinite diagonal values. -/
def diagonalTop (K : Kernel d) : Kernel d :=
  fun t x y ↦ if x = y then ⊤ else K t x y

theorem diagonalTop_isElliptic {s «λ» Λ : ℝ} {K : Kernel d}
    (hK : IsEllipticKernel s «λ» Λ K) :
    IsEllipticKernel s «λ» Λ (diagonalTop K) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold diagonalTop
    apply Measurable.ite
    · change MeasurableSet ((fun z : ℝ × Space d × Space d ↦ z.2) ⁻¹'
        diagonal (Space d))
      exact measurableSet_diagonal.preimage measurable_snd
    · exact measurable_const
    · exact hK.1
  · intro t x y
    by_cases hxy : x = y
    · subst y; rfl
    · simp [diagonalTop, hxy, Ne.symm hxy, hK.2.1 t x y]
  · intro t x y hxy
    simpa [diagonalTop, hxy] using hK.2.2 t x y hxy

end MathLeanDirichletHeatKernelBounds.Internal.KernelBasics
