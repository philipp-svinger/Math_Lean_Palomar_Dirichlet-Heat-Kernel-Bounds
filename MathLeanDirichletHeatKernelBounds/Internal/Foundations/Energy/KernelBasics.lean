/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.MeasureBasics

/-! Conversion of elliptic ENNReal kernels to faithful real kernels off the diagonal. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open MeasureTheory Set

variable {d : ℕ} {s «λ» Λ : ℝ} {K : Kernel d}

/-- Ellipticity forces finiteness only away from the spatial diagonal. -/
theorem kernel_ne_top_offDiagonal (hK : IsEllipticKernel s «λ» Λ K)
    (t : ℝ) {x y : Space d} (hxy : x ≠ y) : K t x y ≠ ⊤ := by
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hK.2.2 t x y hxy).2

/-- Real ellipticity inequalities, obtained after establishing off-diagonal finiteness. -/
theorem kernel_toReal_bounds (hK : IsEllipticKernel s «λ» Λ K)
    (hlambda : 0 < «λ») (hLambda : «λ» ≤ Λ)
    (t : ℝ) {x y : Space d} (hxy : x ≠ y) :
    «λ» / ‖x - y‖ ^ ((d : ℝ) + 2 * s) ≤ (K t x y).toReal ∧
      (K t x y).toReal ≤ Λ / ‖x - y‖ ^ ((d : ℝ) + 2 * s) := by
  have hd : 0 < ‖x - y‖ ^ ((d : ℝ) + 2 * s) := by
    apply Real.rpow_pos_of_pos
    exact norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have hl := (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top
    (kernel_ne_top_offDiagonal hK t hxy)).2 (hK.2.2 t x y hxy).1
  have hu := (ENNReal.toReal_le_toReal
    (kernel_ne_top_offDiagonal hK t hxy) ENNReal.ofReal_ne_top).2
    (hK.2.2 t x y hxy).2
  simpa [ENNReal.toReal_ofReal (div_nonneg hlambda.le hd.le),
    ENNReal.toReal_ofReal (div_nonneg (le_trans hlambda.le hLambda) hd.le)]
    using And.intro hl hu

/-- The real conversion inherits symmetry, including at infinite diagonal values. -/
theorem kernel_toReal_symm (hK : IsEllipticKernel s «λ» Λ K)
    (t : ℝ) (x y : Space d) : (K t x y).toReal = (K t y x).toReal :=
  congrArg ENNReal.toReal (hK.2.1 t x y)

/-- The real conversion is nonnegative even where the ENNReal kernel is infinite. -/
theorem kernel_toReal_nonneg (t : ℝ) (x y : Space d) :
    0 ≤ (K t x y).toReal := ENNReal.toReal_nonneg

/-- Fixed-time spatial pair sections of an elliptic kernel are measurable. -/
theorem kernel_measurable_fixedTime (hK : IsEllipticKernel s «λ» Λ K) (t : ℝ) :
    Measurable (fun z : Space d × Space d ↦ K t z.1 z.2) := by
  exact hK.1.comp (measurable_const.prodMk measurable_id)

/-- Fixed-time sections of the real conversion are measurable. -/
theorem kernel_toReal_measurable_fixedTime (hK : IsEllipticKernel s «λ» Λ K)
    (t : ℝ) : Measurable (fun z : Space d × Space d ↦ (K t z.1 z.2).toReal) := by
  exact ENNReal.measurable_toReal.comp (kernel_measurable_fixedTime hK t)

/-- A real representative whose diagonal is explicitly zero. -/
def realKernel (K : Kernel d) (t : ℝ) (x y : Space d) : ℝ :=
  if x = y then 0 else (K t x y).toReal

theorem realKernel_eq_offDiagonal (t : ℝ) {x y : Space d} (hxy : x ≠ y) :
    realKernel K t x y = (K t x y).toReal := by simp [realKernel, hxy]

theorem realKernel_ae_eq (hd : 0 < d) (t : ℝ) :
    (fun z : Space d × Space d ↦ realKernel K t z.1 z.2) =ᵐ[volume]
      (fun z ↦ (K t z.1 z.2).toReal) := by
  have h : ∀ᵐ z ∂(volume : Measure (Space d × Space d)), z.1 ≠ z.2 := by
    rw [ae_iff]
    simpa [diagonal] using volume_diagonal_eq_zero hd
  filter_upwards [h] with z hz
  exact realKernel_eq_offDiagonal t hz

/-- The zero-diagonal representative retains both ellipticity inequalities off diagonal. -/
theorem realKernel_bounds (hK : IsEllipticKernel s «λ» Λ K)
    (hlambda : 0 < «λ») (hLambda : «λ» ≤ Λ)
    (t : ℝ) {x y : Space d} (hxy : x ≠ y) :
    «λ» / ‖x - y‖ ^ ((d : ℝ) + 2 * s) ≤ realKernel K t x y ∧
      realKernel K t x y ≤ Λ / ‖x - y‖ ^ ((d : ℝ) + 2 * s) := by
  rw [realKernel_eq_offDiagonal t hxy]
  exact kernel_toReal_bounds hK hlambda hLambda t hxy

theorem realKernel_symm (hK : IsEllipticKernel s «λ» Λ K)
    (t : ℝ) (x y : Space d) : realKernel K t x y = realKernel K t y x := by
  by_cases hxy : x = y
  · subst y; rfl
  rw [realKernel_eq_offDiagonal t hxy,
    realKernel_eq_offDiagonal t (Ne.symm hxy)]
  exact kernel_toReal_symm hK t x y

theorem realKernel_nonneg (t : ℝ) (x y : Space d) : 0 ≤ realKernel K t x y := by
  by_cases hxy : x = y
  · simp [realKernel, hxy]
  · rw [realKernel_eq_offDiagonal t hxy]
    exact kernel_toReal_nonneg t x y

theorem realKernel_measurable_fixedTime (hK : IsEllipticKernel s «λ» Λ K)
    (t : ℝ) : Measurable (fun z : Space d × Space d ↦ realKernel K t z.1 z.2) := by
  unfold realKernel
  apply Measurable.ite
  · change MeasurableSet (diagonal (Space d))
    exact measurableSet_diagonal
  · exact measurable_const
  · exact kernel_toReal_measurable_fixedTime hK t

/-- Replacing only diagonal values preserves the public iterated bilinear form. -/
theorem realKernel_preserves_energyForm (hd : 0 < d) (t : ℝ)
    (v w : Space d → ℝ) :
    (1 / 2 : ℝ) * ∫ x, ∫ y,
      (v x - v y) * (w x - w y) * realKernel K t x y =
      energyForm K t v w := by
  have h := realKernel_ae_eq (K := K) hd t
  rw [space_pair_volume_eq_prod] at h
  have hs := Measure.ae_ae_of_ae_prod h
  unfold energyForm
  congr 1
  apply integral_congr_ae
  filter_upwards [hs] with x hx
  apply integral_congr_ae
  filter_upwards [hx] with y hxy
  rw [hxy]

/-- Real signed perturbations use subtraction in `ℝ`, never ENNReal subtraction. -/
def realKernelDifference (K₁ K₂ : Kernel d) (t : ℝ) (x y : Space d) : ℝ :=
  realKernel K₁ t x y - realKernel K₂ t x y

theorem realKernelDifference_eq_offDiagonal (K₁ K₂ : Kernel d) (t : ℝ)
    {x y : Space d} (hxy : x ≠ y) :
    realKernelDifference K₁ K₂ t x y =
      (K₁ t x y).toReal - (K₂ t x y).toReal := by
  simp [realKernelDifference, realKernel_eq_offDiagonal t hxy]

/-- Signed perturbations agree a.e. with the difference of the public real conversions.
This uses nullity of the diagonal, with no finiteness assumption there. -/
theorem realKernelDifference_ae_eq (K₁ K₂ : Kernel d) (hd : 0 < d) (t : ℝ) :
    (fun z : Space d × Space d ↦ realKernelDifference K₁ K₂ t z.1 z.2) =ᵐ[volume]
      (fun z ↦ (K₁ t z.1 z.2).toReal - (K₂ t z.1 z.2).toReal) := by
  filter_upwards [realKernel_ae_eq (K := K₁) hd t,
    realKernel_ae_eq (K := K₂) hd t] with z h₁ h₂
  exact congrArg₂ (fun a b : ℝ ↦ a - b) h₁ h₂

/-- The signed real expression for kernel perturbations has measurable spatial sections. -/
theorem realKernelDifference_measurable_fixedTime {K₁ K₂ : Kernel d}
    (hK₁ : IsEllipticKernel s «λ» Λ K₁) (hK₂ : IsEllipticKernel s «λ» Λ K₂)
    (t : ℝ) :
    Measurable (fun z : Space d × Space d ↦ realKernelDifference K₁ K₂ t z.1 z.2) :=
  (realKernel_measurable_fixedTime hK₁ t).sub (realKernel_measurable_fixedTime hK₂ t)

end MathLeanDirichletHeatKernelBounds.Internal
