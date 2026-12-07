/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Hilbert.LaxMilgram
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Hilbert.Forms

/-! An implicit Euler step whose previous value belongs only to the pivot space. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open scoped RealInnerProductSpace InnerProductSpace

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  (T : HilbertTriple V H)

def eulerForm (a : V →L[ℝ] V →L[ℝ] ℝ) (τ : ℝ) :
    V →L[ℝ] V →L[ℝ] ℝ :=
  a + τ⁻¹ • MeasurableEnergyForm.massForm T

def eulerSource (F : V →L[ℝ] ℝ) (h : H) (τ : ℝ) :
    V →L[ℝ] ℝ :=
  F + τ⁻¹ • T.pivot h

theorem eulerForm_coercive (a : V →L[ℝ] V →L[ℝ] ℝ)
    (α τ : ℝ) (_hα : 0 < α) (hτ : 0 < τ)
    (ha : ∀ v, α * ‖v‖ ^ 2 ≤ a v v) :
    ∀ v, α * ‖v‖ ^ 2 ≤ eulerForm T a τ v v := by
  intro v
  have hi : 0 ≤ τ⁻¹ := inv_nonneg.mpr hτ.le
  have hs : 0 ≤ ‖T.inclusion v‖ ^ 2 := sq_nonneg _
  have hv := ha v
  simp only [eulerForm, _root_.add_apply, _root_.smul_apply,
    smul_eq_mul, MeasurableEnergyForm.massForm_apply, real_inner_self_eq_norm_sq]
  nlinarith

/-- One strictly coercive Euler step, linear in its dual source and H-valued previous state. -/
def eulerStep (a : V →L[ℝ] V →L[ℝ] ℝ) (α τ : ℝ)
    (hα : 0 < α) (hτ : 0 < τ)
    (ha : ∀ v, α * ‖v‖ ^ 2 ≤ a v v)
    (F : V →L[ℝ] ℝ) (h : H) : V := by
  letI : CompleteSpace V := T.completeV
  exact coerciveForm_solve (eulerForm T a τ) α hα
    (eulerForm_coercive T a α τ hα hτ ha) (eulerSource T F h τ)

/-- The equation includes the initial datum only through its H-to-dual pivot. -/
theorem eulerStep_spec (a : V →L[ℝ] V →L[ℝ] ℝ) (α τ : ℝ)
    (hα : 0 < α) (hτ : 0 < τ)
    (ha : ∀ v, α * ‖v‖ ^ 2 ≤ a v v)
    (F : V →L[ℝ] ℝ) (h : H) (v : V) :
    τ⁻¹ * ⟪T.inclusion (eulerStep T a α τ hα hτ ha F h), T.inclusion v⟫_ℝ +
      a (eulerStep T a α τ hα hτ ha F h) v =
      F v + τ⁻¹ * ⟪h, T.inclusion v⟫_ℝ := by
  let : CompleteSpace V := T.completeV
  have hs := coerciveForm_solve_spec (eulerForm T a τ) α hα
    (eulerForm_coercive T a α τ hα hτ ha) (eulerSource T F h τ) v
  simpa only [eulerStep, eulerForm, eulerSource, _root_.add_apply,
    _root_.smul_apply, smul_eq_mul, MeasurableEnergyForm.massForm_apply,
    HilbertTriple.pivot_apply, add_comm] using hs

/-- The exact discrete energy estimate, including the jump from the H datum. -/
theorem eulerStep_energy (a : V →L[ℝ] V →L[ℝ] ℝ) (α τ : ℝ)
    (hα : 0 < α) (hτ : 0 < τ)
    (ha : ∀ v, α * ‖v‖ ^ 2 ≤ a v v)
    (F : V →L[ℝ] ℝ) (h : H) :
    ‖T.inclusion (eulerStep T a α τ hα hτ ha F h)‖ ^ 2 +
      ‖T.inclusion (eulerStep T a α τ hα hτ ha F h) - h‖ ^ 2 +
      2 * τ * α * ‖eulerStep T a α τ hα hτ ha F h‖ ^ 2 ≤
      ‖h‖ ^ 2 + 2 * τ * F (eulerStep T a α τ hα hτ ha F h) := by
  let u := eulerStep T a α τ hα hτ ha F h
  have he := eulerStep_spec T a α τ hα hτ ha F h u
  have hc := ha u
  have hp := norm_sub_sq_real (T.inclusion u) h
  have hs := real_inner_self_eq_norm_sq (T.inclusion u)
  have hi := real_inner_comm h (T.inclusion u)
  have ht : τ * τ⁻¹ = 1 := mul_inv_cancel₀ hτ.ne'
  change τ⁻¹ * ⟪T.inclusion u, T.inclusion u⟫_ℝ + a u u =
    F u + τ⁻¹ * ⟪h, T.inclusion u⟫_ℝ at he
  change ‖T.inclusion u‖ ^ 2 + ‖T.inclusion u - h‖ ^ 2 +
    2 * τ * α * ‖u‖ ^ 2 ≤ ‖h‖ ^ 2 + 2 * τ * F u
  nlinarith

/-- Subtracting two steps preserves the same resolvent equation. -/
theorem eulerStep_sub (a : V →L[ℝ] V →L[ℝ] ℝ) (α τ : ℝ)
    (hα : 0 < α) (hτ : 0 < τ)
    (ha : ∀ v, α * ‖v‖ ^ 2 ≤ a v v)
    (F G : V →L[ℝ] ℝ) (h k : H) :
    eulerStep T a α τ hα hτ ha F h - eulerStep T a α τ hα hτ ha G k =
      eulerStep T a α τ hα hτ ha (F - G) (h - k) := by
  let : CompleteSpace V := T.completeV
  unfold eulerStep
  rw [← map_sub]
  congr 1
  have hp : T.pivot (h - k) = T.pivot h - T.pivot k := by
    change T.pivotCLM (h - k) = T.pivotCLM h - T.pivotCLM k
    exact map_sub _ _ _
  simp only [eulerSource, hp, smul_sub]
  abel

/-- Recurrence and difference energy estimate with the exact Euler constants. -/
theorem eulerStep_difference_energy (a : V →L[ℝ] V →L[ℝ] ℝ) (α τ : ℝ)
    (hα : 0 < α) (hτ : 0 < τ)
    (ha : ∀ v, α * ‖v‖ ^ 2 ≤ a v v)
    (F G : V →L[ℝ] ℝ) (h k : H) :
    let u := eulerStep T a α τ hα hτ ha F h -
      eulerStep T a α τ hα hτ ha G k
    ‖T.inclusion u‖ ^ 2 + ‖T.inclusion u - (h - k)‖ ^ 2 +
      2 * τ * α * ‖u‖ ^ 2 ≤
      ‖h - k‖ ^ 2 + 2 * τ * (F - G) u := by
  dsimp only
  rw [eulerStep_sub T a α τ hα hτ ha F G h k]
  exact eulerStep_energy T a α τ hα hτ ha (F - G) (h - k)

/-- Quantitative stability for simultaneous changes of source and H-valued datum. -/
theorem eulerStep_difference_bound (a : V →L[ℝ] V →L[ℝ] ℝ) (α τ : ℝ)
    (hα : 0 < α) (hτ : 0 < τ)
    (ha : ∀ v, α * ‖v‖ ^ 2 ≤ a v v)
    (F G : V →L[ℝ] ℝ) (h k : H) :
    ‖eulerStep T a α τ hα hτ ha F h -
      eulerStep T a α τ hα hτ ha G k‖ ≤
      α⁻¹ * (‖F - G‖ + τ⁻¹ * ‖T.inclusion‖ * ‖h - k‖) := by
  let : CompleteSpace V := T.completeV
  rw [eulerStep_sub T a α τ hα hτ ha F G h k]
  have hsource : ‖eulerSource T (F - G) (h - k) τ‖ ≤
      ‖F - G‖ + τ⁻¹ * ‖T.inclusion‖ * ‖h - k‖ := by
    calc
      ‖eulerSource T (F - G) (h - k) τ‖ ≤
          ‖F - G‖ + ‖τ⁻¹ • T.pivot (h - k)‖ := by
        exact norm_add_le _ _
      _ = ‖F - G‖ + τ⁻¹ * ‖T.pivot (h - k)‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hτ)]
      _ ≤ ‖F - G‖ + τ⁻¹ * ‖T.inclusion‖ * ‖h - k‖ := by
        have hp := T.norm_pivot_le (h - k)
        have ht : 0 ≤ τ⁻¹ := inv_nonneg.mpr hτ.le
        nlinarith
  calc
    ‖eulerStep T a α τ hα hτ ha (F - G) (h - k)‖ ≤
        α⁻¹ * ‖eulerSource T (F - G) (h - k) τ‖ :=
      coerciveForm_solve_bound (eulerForm T a τ) α hα
        (eulerForm_coercive T a α τ hα hτ ha) _
    _ ≤ α⁻¹ * (‖F - G‖ + τ⁻¹ * ‖T.inclusion‖ * ‖h - k‖) :=
      mul_le_mul_of_nonneg_left hsource (inv_nonneg.mpr hα.le)

/-- Absorbing the dual forcing gives the recurrence used to sum Euler steps.
The constant is independent of the previous datum and the source. -/
theorem eulerStep_energy_bound (a : V →L[ℝ] V →L[ℝ] ℝ) (α τ : ℝ)
    (hα : 0 < α) (hτ : 0 < τ)
    (ha : ∀ v, α * ‖v‖ ^ 2 ≤ a v v)
    (F : V →L[ℝ] ℝ) (h : H) :
    let u := eulerStep T a α τ hα hτ ha F h
    ‖T.inclusion u‖ ^ 2 + ‖T.inclusion u - h‖ ^ 2 +
      τ * α * ‖u‖ ^ 2 ≤ ‖h‖ ^ 2 + τ * α⁻¹ * ‖F‖ ^ 2 := by
  let u := eulerStep T a α τ hα hτ ha F h
  have he := eulerStep_energy T a α τ hα hτ ha F h
  have hf : F u ≤ ‖F‖ * ‖u‖ :=
    (le_abs_self (F u)).trans (by simpa only [Real.norm_eq_abs] using F.le_opNorm u)
  have hy : 2 * F u ≤ α * ‖u‖ ^ 2 + α⁻¹ * ‖F‖ ^ 2 := by
    have hi : α * α⁻¹ = 1 := mul_inv_cancel₀ hα.ne'
    have hs := sq_nonneg (α * ‖u‖ - ‖F‖)
    have hm : α * (2 * F u) ≤ α * (α * ‖u‖ ^ 2 + α⁻¹ * ‖F‖ ^ 2) := by
      nlinarith [mul_le_mul_of_nonneg_left hf hα.le]
    exact (mul_le_mul_iff_right₀ hα).mp hm
  have ht := mul_le_mul_of_nonneg_left hy hτ.le
  change ‖T.inclusion u‖ ^ 2 + ‖T.inclusion u - h‖ ^ 2 +
    τ * α * ‖u‖ ^ 2 ≤ ‖h‖ ^ 2 + τ * α⁻¹ * ‖F‖ ^ 2
  change ‖T.inclusion u‖ ^ 2 + ‖T.inclusion u - h‖ ^ 2 +
    2 * τ * α * ‖u‖ ^ 2 ≤ ‖h‖ ^ 2 + 2 * τ * F u at he
  nlinarith

/-- Stability in the pivot norm and energy norm, with the jump term retained. -/
theorem eulerStep_difference_energy_bound (a : V →L[ℝ] V →L[ℝ] ℝ) (α τ : ℝ)
    (hα : 0 < α) (hτ : 0 < τ)
    (ha : ∀ v, α * ‖v‖ ^ 2 ≤ a v v)
    (F G : V →L[ℝ] ℝ) (h k : H) :
    let u := eulerStep T a α τ hα hτ ha F h -
      eulerStep T a α τ hα hτ ha G k
    ‖T.inclusion u‖ ^ 2 + ‖T.inclusion u - (h - k)‖ ^ 2 +
      τ * α * ‖u‖ ^ 2 ≤ ‖h - k‖ ^ 2 + τ * α⁻¹ * ‖F - G‖ ^ 2 := by
  dsimp only
  rw [eulerStep_sub T a α τ hα hτ ha F G h k]
  exact eulerStep_energy_bound T a α τ hα hτ ha (F - G) (h - k)

end MathLeanDirichletHeatKernelBounds.Internal.Variational
