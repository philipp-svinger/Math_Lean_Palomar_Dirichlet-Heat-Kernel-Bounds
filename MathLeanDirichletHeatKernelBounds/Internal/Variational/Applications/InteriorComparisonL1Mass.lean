/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications.FrozenMorreyTailData
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.MeasureBasics
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-! Local L¹ mass paid for by the comparison height and correction sections. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications

open Filter MeasureTheory Metric Set
open scoped ENNReal

/-- A sectionwise L² bound controls the actual L¹ mass on the cylinder
at the smaller radius. -/
theorem correction_l1_mass_on_cylinder_le
    {d : ℕ} (hd : 0 < d) {s t₀ R ρ A : ℝ} (hρ : 0 < ρ) (hρR : ρ ≤ R) (hA : 0 ≤ A)
    (x₀ : Space d) (w : SpaceTime d → ℝ) :
    let I := backwardInterval s t₀ ρ
    let Q := I ×ˢ ball x₀ ρ
    let V := (volume : Measure (Space d)).real (ball 0 1)
    AEStronglyMeasurable w (volume.restrict Q) →
    (∀ᵐ t ∂(volume : Measure ℝ).restrict I,
      eLpNorm (fun x => w (t, x)) 2 (volume.restrict (ball x₀ R)) ≤ ENNReal.ofReal A) →
    eLpNorm w 1 (volume.restrict Q) ≤
      ENNReal.ofReal (ρ ^ (2 * s) * (V ^ (1 / 2 : ℝ) * ρ ^ ((d : ℝ) / 2) * A)) := by
  intro I Q V hw hTwo
  have hVol : (volume : Measure ℝ) I = ENNReal.ofReal (ρ ^ (2 * s)) := by
    rw [show I = Ioo (t₀ - ρ ^ (2 * s)) t₀ from rfl, Real.volume_Ioo, sub_sub_cancel]
  have hSections : ∀ᵐ t ∂(volume : Measure ℝ).restrict I,
      (∫⁻ x in ball x₀ ρ, ENNReal.ofReal |w (t, x)|) ≤
        ENNReal.ofReal (V ^ (1 / 2 : ℝ) * ρ ^ ((d : ℝ) / 2) * A) := by
    filter_upwards [hTwo] with t ht
    exact spatial_abs_mass_le_section_two hd hρ hA x₀ (fun x => w (t, x))
      ((eLpNorm_mono_measure _ (Measure.restrict_mono_set _ (ball_subset_ball hρR))).trans ht)
  have hw' : AEMeasurable (fun z => ENNReal.ofReal |w z|) (volume.restrict Q) :=
    (continuous_abs.measurable.comp_aemeasurable hw.aemeasurable).ennreal_ofReal
  rw [eLpNorm_one_eq_lintegral_eNorm hw]
  simp only [Real.eNorm_eq_ofReal_abs]
  change (∫⁻ z in I ×ˢ ball x₀ ρ, ENNReal.ofReal |w z|) ≤ _
  have hwProd : AEMeasurable (fun z => ENNReal.ofReal |w z|)
      (((volume : Measure ℝ).restrict I).prod ((volume : Measure (Space d)).restrict
        (ball x₀ ρ))) := by
    rw [← spacetime_restrict_eq_prod]
    exact hw'
  rw [spacetime_restrict_eq_prod, lintegral_prod _ hwProd]
  refine (lintegral_mono_ae hSections).trans_eq ?_
  rw [lintegral_const, Measure.restrict_apply_univ, hVol, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

/-- The actual centered mass on a child cylinder uses the Hölder comparison
through its height bound and the same correction through its L² sections. -/
theorem interior_comparison_centered_l1_mass_le
    {d : ℕ} (hd : 0 < d) {s t₀ R ρ A H : ℝ} (hρ : 0 < ρ) (hρR : ρ ≤ R)
    (hA : 0 ≤ A) (hH : 0 ≤ H) (x₀ : Space d) (u w : SpaceTime d → ℝ) (c : ℝ) :
    let I := backwardInterval s t₀ ρ
    let Q := I ×ˢ ball x₀ ρ
    let V := (volume : Measure (Space d)).real (ball 0 1)
    AEStronglyMeasurable u (volume.restrict Q) → AEStronglyMeasurable w (volume.restrict Q) →
    (∀ᵐ t ∂(volume : Measure ℝ).restrict I,
      eLpNorm (fun x => w (t, x)) 2 (volume.restrict (ball x₀ R)) ≤ ENNReal.ofReal A) →
    (∀ᵐ z ∂volume.restrict Q, |u z - w z - c| ≤ H) →
    eLpNorm (fun z => u z - c) 1 (volume.restrict Q) ≤
      ENNReal.ofReal (ρ ^ ((d : ℝ) + 2 * s) *
        (V * H + V ^ (1 / 2 : ℝ) * ρ ^ (-(d : ℝ) / 2) * A)) := by
  intro I Q V hu hw hTwo hHeight
  let μ := (volume : Measure (SpaceTime d)).restrict Q
  let v (z : SpaceTime d) := u z - w z - c
  have hv : AEStronglyMeasurable v μ := (hu.sub hw).sub aestronglyMeasurable_const
  have hV : 0 ≤ V := ENNReal.toReal_nonneg
  have hVol : μ univ = ENNReal.ofReal (ρ ^ (2 * s) * (ρ ^ d * V)) := by
    change ((volume : Measure (SpaceTime d)).restrict (I ×ˢ ball x₀ ρ)) univ = _
    rw [spacetime_restrict_eq_prod, ← univ_prod_univ, Measure.prod_prod,
      Measure.restrict_apply_univ,
      Measure.restrict_apply_univ, show I = Ioo (t₀ - ρ ^ (2 * s)) t₀ from rfl,
      Real.volume_Ioo, sub_sub_cancel, ball_volume_eq_radius_pow hd x₀ hρ,
      ← ENNReal.ofReal_toReal (measure_ball_lt_top (μ := (volume : Measure (Space d)))
        (x := 0) (r := 1)).ne, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul
          (by positivity)]
    rfl
  have hMassV : eLpNorm v 1 μ ≤ ENNReal.ofReal (ρ ^ (2 * s) * (ρ ^ d * V) * H) := by
    simpa only [Real.norm_eq_abs, ENNReal.toReal_one, inv_one, ENNReal.rpow_one, hVol,
      ← ENNReal.ofReal_mul (show 0 ≤ ρ ^ (2 * s) * (ρ ^ d * V) by positivity)] using
      (eLpNorm_le_of_ae_bound (p := (1 : ℝ≥0∞)) hv hHeight)
  have hMassW := correction_l1_mass_on_cylinder_le hd hρ hρR hA x₀ w hw hTwo
  have hEq : (fun z => u z - c) = v + w := by ext z; simp only [v, Pi.add_apply]; ring
  rw [hEq]
  refine ((eLpNorm_add_le (p := (1 : ℝ≥0∞)) (f := v) (g := w) le_rfl).trans
    (add_le_add hMassV hMassW)).trans_eq ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  have hScale : ρ ^ ((d : ℝ) + 2 * s) * ρ ^ (-(d : ℝ) / 2) =
      ρ ^ (2 * s) * ρ ^ ((d : ℝ) / 2) := by
    rw [← Real.rpow_add hρ, ← Real.rpow_add hρ]
    congr 1
    ring
  have hPow : ρ ^ ((d : ℝ) + 2 * s) = ρ ^ d * ρ ^ (2 * s) := by
    rw [Real.rpow_add hρ, Real.rpow_natCast]
  calc
    _ = ρ ^ ((d : ℝ) + 2 * s) * (V * H) +
        (ρ ^ ((d : ℝ) + 2 * s) * ρ ^ (-(d : ℝ) / 2)) * (V ^ (1 / 2 : ℝ) * A) := by
      rw [hScale, hPow]
      ring
    _ = _ := by ring

end MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications
