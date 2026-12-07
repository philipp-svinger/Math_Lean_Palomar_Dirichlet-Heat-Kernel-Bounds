/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.CylinderAverages
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.MeasureBasics

/-! Spatial section oscillations about the genuine spacetime mean. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open Filter MeasureTheory Set
open scoped ENNReal

/-- A uniform bound for the sections controls the deviation of their
actual spacetime mean from the reference constant. -/
theorem spatial_measure_mul_abs_spacetime_average_sub_le_of_sections
    {d : ℕ} (I : Set ℝ) (D : Set (Space d))
    (hIp : (volume : Measure ℝ) I ≠ 0) (hIf : (volume : Measure ℝ) I ≠ ∞)
    (hDp : (volume : Measure (Space d)) D ≠ 0) (hDf : (volume : Measure (Space d)) D ≠ ∞)
    (u : SpaceTime d → ℝ) (hu : IntegrableOn u (I ×ˢ D) volume) (c H : ℝ)
    (hSection : ∀ᵐ t ∂(volume : Measure ℝ).restrict I, (∫ x in D, |u (t, x) - c|) ≤ H) :
    let a := ⨍ z in I ×ˢ D, u z ∂volume
    (volume : Measure (Space d)).real D * |a - c| ≤ H := by
  intro a
  let μt := (volume : Measure ℝ).restrict I
  let μx := (volume : Measure (Space d)).restrict D
  let μ := (volume : Measure (SpaceTime d)).restrict (I ×ˢ D)
  have hProd : μ = μt.prod μx := spacetime_restrict_eq_prod I D
  have hT : μt univ = volume I := Measure.restrict_apply_univ _
  have hX : μx univ = volume D := Measure.restrict_apply_univ _
  let : IsFiniteMeasure μt := isFiniteMeasure_restrict.mpr hIf
  let : IsFiniteMeasure μx := isFiniteMeasure_restrict.mpr hDf
  have hMu : μ univ = volume I * volume D := by
    rw [hProd, ← univ_prod_univ, Measure.prod_prod, hT, hX]
  let : IsFiniteMeasure μ := ⟨hMu ▸ ENNReal.mul_lt_top hIf.lt_top hDf.lt_top⟩
  let : NeZero μ := ⟨fun he => (mul_ne_zero hIp hDp) (by
    rw [he] at hMu
    simpa using hMu.symm)⟩
  have hVT : 0 < μt.real univ := by
    rw [measureReal_def, hT]
    exact ENNReal.toReal_pos hIp hIf
  have hVol : μ.real univ = μt.real univ * μx.real univ := by
    simp only [measureReal_def, hMu, hT, hX, ENNReal.toReal_mul]
  have hU : Integrable u μ := hu
  have hAbs : Integrable (fun z => |u z - c|) μ := (hU.sub (integrable_const c)).abs
  have hErr : μ.real univ * |a - c| ≤ ∫ z, |u z - c| ∂μ := by
    have hh := abs_average_sub_le_average_abs μ u hU c
    exact (mul_le_mul_of_nonneg_left hh measureReal_nonneg).trans_eq
      (by simpa only [smul_eq_mul] using measure_smul_average μ (fun z => |u z - c|))
  have hAbsProd : Integrable (fun z => |u z - c|) (μt.prod μx) := hProd ▸ hAbs
  have hMean : μx.real univ * |a - c| ≤ H := by
    apply le_of_mul_le_mul_left _ hVT
    calc
      _ = μ.real univ * |a - c| := by rw [hVol]; ring
      _ ≤ ∫ z, |u z - c| ∂μ := hErr
      _ = ∫ t, (∫ x, |u (t, x) - c| ∂μx) ∂μt := by rw [hProd]; exact integral_prod _ hAbsProd
      _ ≤ ∫ _t, H ∂μt :=
        integral_mono_ae hAbsProd.integral_prod_left (integrable_const H) hSection
      _ = _ := by rw [integral_const, smul_eq_mul]
  simpa only [μx, measureReal_def, Measure.restrict_apply_univ] using hMean

/-- A uniform spatial section error about a constant bounds the spatial
section error about the actual spacetime mean by twice the same amount. -/
theorem ae_integral_abs_sub_spacetime_average_le_twice_section_error
    {d : ℕ} (I : Set ℝ) (D : Set (Space d))
    (hIp : (volume : Measure ℝ) I ≠ 0) (hIf : (volume : Measure ℝ) I ≠ ∞)
    (hDp : (volume : Measure (Space d)) D ≠ 0) (hDf : (volume : Measure (Space d)) D ≠ ∞)
    (u : SpaceTime d → ℝ) (hu : IntegrableOn u (I ×ˢ D) volume) (c H : ℝ)
    (hSection : ∀ᵐ t ∂(volume : Measure ℝ).restrict I, (∫ x in D, |u (t, x) - c|) ≤ H) :
    let a := ⨍ z in I ×ˢ D, u z ∂volume
    ∀ᵐ t ∂(volume : Measure ℝ).restrict I, (∫ x in D, |u (t, x) - a|) ≤ 2 * H := by
  intro a
  let μt := (volume : Measure ℝ).restrict I
  let μx := (volume : Measure (Space d)).restrict D
  have hProd : (volume : Measure (SpaceTime d)).restrict (I ×ˢ D) = μt.prod μx :=
    spacetime_restrict_eq_prod I D
  let : IsFiniteMeasure μt := isFiniteMeasure_restrict.mpr hIf
  let : IsFiniteMeasure μx := isFiniteMeasure_restrict.mpr hDf
  have huProd : Integrable u (μt.prod μx) := hProd ▸ hu
  have hAbsProd : Integrable (fun z => |u z - c|) (μt.prod μx) :=
    (huProd.sub (integrable_const c)).abs
  have hMean : μx.real univ * |a - c| ≤ H := by
    simpa only [μx, measureReal_def, Measure.restrict_apply_univ] using
      spatial_measure_mul_abs_spacetime_average_sub_le_of_sections I D hIp hIf hDp hDf
        u hu c H hSection
  have hSections : ∀ᵐ t ∂μt, Integrable (fun x => |u (t, x) - c|) μx :=
    hAbsProd.prod_right_ae
  filter_upwards [hSections, huProd.prod_right_ae, hSection] with t ht hut hbound
  have hL : Integrable (fun x => |u (t, x) - a|) μx := (hut.sub (integrable_const a)).abs
  change (∫ x, |u (t, x) - a| ∂μx) ≤ _
  calc
    _ ≤ ∫ x, |u (t, x) - c| + |a - c| ∂μx := by
      apply integral_mono hL (ht.add (integrable_const _))
      intro x
      rw [abs_sub_comm a c]
      exact abs_sub_le _ _ _
    _ = (∫ x, |u (t, x) - c| ∂μx) + μx.real univ * |a - c| := by
      rw [integral_add ht (integrable_const _), integral_const, smul_eq_mul]
    _ ≤ H + H := add_le_add hbound hMean
    _ = _ := by ring

/-- Restrict the larger section bound to a smaller product and recenter at
the smaller product's own spacetime mean. -/
theorem ae_integral_abs_sub_spacetime_average_le_twice_of_subset
    {d : ℕ} {I J : Set ℝ} {D E : Set (Space d)}
    (hI : I ⊆ J) (hD : D ⊆ E)
    (hIp : (volume : Measure ℝ) I ≠ 0) (hIf : (volume : Measure ℝ) I ≠ ∞)
    (hDp : (volume : Measure (Space d)) D ≠ 0) (hEf : (volume : Measure (Space d)) E ≠ ∞)
    (u : SpaceTime d → ℝ) (hu : IntegrableOn u (J ×ˢ E) volume) (c H : ℝ)
    (hBound : ∀ᵐ t ∂(volume : Measure ℝ).restrict J, (∫ x in E, |u (t, x) - c|) ≤ H) :
    let a := ⨍ z in I ×ˢ D, u z ∂volume
    ∀ᵐ t ∂(volume : Measure ℝ).restrict I, (∫ x in D, |u (t, x) - a|) ≤ 2 * H := by
  intro a
  have hDf : (volume : Measure (Space d)) D ≠ ∞ :=
    ((measure_mono hD).trans_lt hEf.lt_top).ne
  have huD : IntegrableOn u (I ×ˢ D) volume := hu.mono_set (prod_mono hI hD)
  apply ae_integral_abs_sub_spacetime_average_le_twice_section_error I D hIp hIf hDp hDf u huD c H
  have huProd : Integrable u ((volume.restrict J).prod (volume.restrict E)) :=
    spacetime_restrict_eq_prod J E ▸ hu
  let : IsFiniteMeasure ((volume : Measure (Space d)).restrict E) :=
    isFiniteMeasure_restrict.mpr hEf
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hI huProd.prod_right_ae,
    ae_restrict_of_ae_restrict_of_subset hI hBound] with t ht hB
  have hInt : IntegrableOn (fun x => |u (t, x) - c|) E volume :=
    (ht.sub (integrable_const c)).abs
  exact (setIntegral_mono_set hInt (Eventually.of_forall fun _ => abs_nonneg _)
    (Eventually.of_forall hD)).trans hB

end MathLeanDirichletHeatKernelBounds.Internal
