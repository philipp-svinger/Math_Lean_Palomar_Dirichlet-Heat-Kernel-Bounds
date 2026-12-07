/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import Mathlib.Analysis.InnerProductSpace.LaxMilgram

/-! Lax–Milgram with an arbitrary continuous-dual source. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open scoped RealInnerProductSpace InnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [CompleteSpace V]

/-- The solution operator for a form with an explicit coercivity constant. -/
def coerciveForm_solve (B : V →L[ℝ] V →L[ℝ] ℝ) (α : ℝ)
    (hα : 0 < α) (hB : ∀ v, α * ‖v‖ ^ 2 ≤ B v v) :
    (V →L[ℝ] ℝ) →L[ℝ] V := by
  have hco : IsCoercive B := ⟨α, hα, by
    intro v
    simpa only [pow_two, mul_assoc] using hB v⟩
  exact (hco.continuousLinearEquivOfBilin.symm : V →L[ℝ] V).comp
    (InnerProductSpace.toDual ℝ V).symm.toContinuousLinearEquiv.toContinuousLinearMap

/-- The solved vector satisfies the form equation against every energy test. -/
theorem coerciveForm_solve_spec (B : V →L[ℝ] V →L[ℝ] ℝ) (α : ℝ)
    (hα : 0 < α) (hB : ∀ v, α * ‖v‖ ^ 2 ≤ B v v)
    (F : V →L[ℝ] ℝ) (w : V) :
    B (coerciveForm_solve B α hα hB F) w = F w := by
  have hco : IsCoercive B := ⟨α, hα, by
    intro v
    simpa only [pow_two, mul_assoc] using hB v⟩
  have h := hco.continuousLinearEquivOfBilin_apply
    (coerciveForm_solve B α hα hB F) w
  simpa [coerciveForm_solve, InnerProductSpace.toDual_symm_apply] using h.symm

/-- The form equation determines the solution uniquely. -/
theorem coerciveForm_solve_unique (B : V →L[ℝ] V →L[ℝ] ℝ) (α : ℝ)
    (hα : 0 < α) (hB : ∀ v, α * ‖v‖ ^ 2 ≤ B v v)
    (F : V →L[ℝ] ℝ) {u : V} (hu : ∀ w, B u w = F w) :
    u = coerciveForm_solve B α hα hB F := by
  have hco : IsCoercive B := ⟨α, hα, by
    intro v
    simpa only [pow_two, mul_assoc] using hB v⟩
  have heq : (InnerProductSpace.toDual ℝ V).symm F =
      hco.continuousLinearEquivOfBilin u := by
    apply hco.unique_continuousLinearEquivOfBilin
    intro w
    rw [InnerProductSpace.toDual_symm_apply, hu w]
  apply (hco.continuousLinearEquivOfBilin).injective
  rw [← heq]
  simp [coerciveForm_solve]

/-- The solution has the expected inverse-coercivity bound. -/
theorem coerciveForm_solve_bound (B : V →L[ℝ] V →L[ℝ] ℝ) (α : ℝ)
    (hα : 0 < α) (hB : ∀ v, α * ‖v‖ ^ 2 ≤ B v v)
    (F : V →L[ℝ] ℝ) :
    ‖coerciveForm_solve B α hα hB F‖ ≤ α⁻¹ * ‖F‖ := by
  let u := coerciveForm_solve B α hα hB F
  have h := hB u
  have hF := (F.le_opNorm u)
  have heq := coerciveForm_solve_spec B α hα hB F u
  rw [← heq] at hF
  by_cases hu : ‖u‖ = 0
  · rw [show ‖coerciveForm_solve B α hα hB F‖ = 0 from hu]
    positivity
  · have hup : 0 < ‖u‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hu)
    have hαinv : 0 < α⁻¹ := inv_pos.mpr hα
    have hFn : B u u ≤ ‖F‖ * ‖u‖ := by
      calc
        B u u = F u := coerciveForm_solve_spec B α hα hB F u
        _ ≤ ‖F u‖ := le_trans (le_abs_self _) (by rw [Real.norm_eq_abs])
        _ ≤ ‖F‖ * ‖u‖ := F.le_opNorm u
    have haux : α * ‖u‖ ≤ ‖F‖ := by
      have hmul : α * ‖u‖ * ‖u‖ ≤ ‖F‖ * ‖u‖ := by
        nlinarith [h, hFn]
      exact (mul_le_mul_iff_left₀ hup).mp (by nlinarith [hmul])
    have hbound : ‖u‖ ≤ ‖F‖ / α := (le_div_iff₀ hα).mpr (by nlinarith [haux])
    simpa [u, div_eq_mul_inv, mul_comm] using hbound

end MathLeanDirichletHeatKernelBounds.Internal.Variational
