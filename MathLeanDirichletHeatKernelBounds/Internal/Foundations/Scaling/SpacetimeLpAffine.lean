/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.ParabolicChangeOfVariables
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-! Generic joint spacetime `eLpNorm` transport under the actual parabolic affine map. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open MeasureTheory
open scoped ENNReal

/-- Transport actual `MemLp` and the joint spacetime norm through the parabolic affine map. -/
theorem spacetime_eLpNorm_affine_of_memLp
    {d : ℕ} (t₀ : ℝ) (x₀ : Space d) (R s : ℝ) (hR : 0 < R)
    (O : Space d ≃ₗᵢ[ℝ] Space d) (A : Set (SpaceTime d)) (hA : MeasurableSet A)
    (f : SpaceTime d → ℝ) (q : ℝ≥0∞)
    (hmem : MemLp (fun z => f (spacetimeAffine t₀ x₀ R s hR O z)) q
      ((volume : Measure (SpaceTime d)).restrict
        (spacetimeAffine t₀ x₀ R s hR O ⁻¹' A))) :
    MemLp f q ((volume : Measure (SpaceTime d)).restrict A) ∧
      eLpNorm (fun z => f (spacetimeAffine t₀ x₀ R s hR O z)) q
        ((volume : Measure (SpaceTime d)).restrict
          (spacetimeAffine t₀ x₀ R s hR O ⁻¹' A)) =
        ENNReal.ofReal ((R ^ ((d : ℝ) + 2 * s))⁻¹) ^ invExponent q *
          eLpNorm f q ((volume : Measure (SpaceTime d)).restrict A) := by
  let P := spacetimeAffine t₀ x₀ R s hR O
  let μR := (volume : Measure (SpaceTime d)).restrict (P ⁻¹' A)
  let μ := (volume : Measure (SpaceTime d)).restrict A
  let c : ℝ≥0∞ := ENNReal.ofReal ((R ^ ((d : ℝ) + 2 * s))⁻¹)
  let fm : SpaceTime d → ℝ := hmem.aestronglyMeasurable.mk
  have hfm : Measurable fm := hmem.aestronglyMeasurable.measurable_mk
  have hmodel : (fun z => f (P z)) =ᵐ[μR] fm :=
    hmem.aestronglyMeasurable.ae_eq_mk
  let g : SpaceTime d → ℝ := fun z => fm (P.symm z)
  have hg : Measurable g := hfm.comp P.symm.continuous.measurable
  have hpush := spacetimeAffine_ae_push t₀ x₀ R s hR O A hmodel
  have hfeq : f =ᵐ[μ] g := by
    filter_upwards [hpush] with z hz
    change f z = fm (P.symm z)
    calc
      f z = f (P (P.symm z)) := by rw [P.apply_symm_apply]
      _ = fm (P.symm z) := hz
  have hc : c ≠ 0 := by
    dsimp [c]
    exact (ENNReal.ofReal_pos.mpr
      (inv_pos.mpr (Real.rpow_pos_of_pos hR _))).ne'
  have hcTop : c ≠ ∞ := ENNReal.ofReal_ne_top
  have hmap : Measure.map P μR = c • μ := by
    simpa only [P, μR, μ, c] using
      spacetimeAffine_map_restrict t₀ x₀ R s hR O A hA
  have hnorm : eLpNorm (fun z => f (P z)) q μR =
      c ^ invExponent q * eLpNorm f q μ := by
    calc
      eLpNorm (fun z => f (P z)) q μR = eLpNorm fm q μR :=
        eLpNorm_congr_ae hmodel
      _ = eLpNorm (fun z => g (P z)) q μR := by
        apply eLpNorm_congr_ae
        filter_upwards [] with z
        simp [g]
      _ = eLpNorm g q (Measure.map P μR) := by
        symm
        exact eLpNorm_map_measure hg.aestronglyMeasurable
          P.continuous.measurable.aemeasurable
      _ = eLpNorm g q (c • μ) := by rw [hmap]
      _ = c ^ invExponent q * eLpNorm g q μ := by
        rw [eLpNorm_smul_measure_of_ne_zero hc]
        simp [invExponent, smul_eq_mul, one_div]
      _ = c ^ invExponent q * eLpNorm f q μ := by
        rw [(eLpNorm_congr_ae hfeq).symm]
  have hgm : MemLp (g ∘ P) q μR := by
    simpa [Function.comp_def, g] using hmem.ae_eq hmodel
  have hgMap : MemLp g q (Measure.map P μR) :=
    (memLp_map_measure_iff hg.aestronglyMeasurable P.continuous.measurable.aemeasurable).2 hgm
  rw [hmap] at hgMap
  have hgPhysical := hgMap.smul_measure (c := c⁻¹) (ENNReal.inv_ne_top.mpr hc)
  rw [smul_smul, ENNReal.inv_mul_cancel hc hcTop, one_smul] at hgPhysical
  exact ⟨hgPhysical.ae_eq hfeq.symm, hnorm⟩

/-- Transport the actual joint norm using measurability on the physical set. -/
theorem spacetime_eLpNorm_affine_of_aestronglyMeasurable
    {d : ℕ} (t₀ : ℝ) (x₀ : Space d) {R s : ℝ} (hR : 0 < R)
    (O : Space d ≃ₗᵢ[ℝ] Space d) {A : Set (SpaceTime d)} (hA : MeasurableSet A)
    {f : SpaceTime d → ℝ} (hf : AEStronglyMeasurable f (volume.restrict A)) (q : ℝ≥0∞) :
    eLpNorm (fun z => f (spacetimeAffine t₀ x₀ R s hR O z)) q
      (volume.restrict (spacetimeAffine t₀ x₀ R s hR O ⁻¹' A)) =
      ENNReal.ofReal ((R ^ ((d : ℝ) + 2 * s))⁻¹) ^ invExponent q *
        eLpNorm f q (volume.restrict A) := by
  let P := spacetimeAffine t₀ x₀ R s hR O
  let μR := (volume : Measure (SpaceTime d)).restrict (P ⁻¹' A)
  let c := ENNReal.ofReal ((R ^ ((d : ℝ) + 2 * s))⁻¹)
  have hc : c ≠ 0 := (ENNReal.ofReal_pos.mpr (inv_pos.mpr (Real.rpow_pos_of_pos hR _))).ne'
  have hMap : Measure.map P μR = c • volume.restrict A :=
    spacetimeAffine_map_restrict t₀ x₀ R s hR O A hA
  have hfMap : AEStronglyMeasurable f (Measure.map P μR) := by
    rw [hMap]
    exact hf.mono_ac Measure.smul_absolutelyContinuous
  calc
    _ = eLpNorm f q (Measure.map P μR) :=
      (eLpNorm_map_measure hfMap P.continuous.measurable.aemeasurable).symm
    _ = _ := by
      rw [hMap, eLpNorm_smul_measure_of_ne_zero hc]
      simp [c, invExponent, smul_eq_mul, one_div]

/-- Transport the actual joint L² norm, using measurability on the physical set. -/
theorem spacetime_eLpNorm_two_affine
    {d : ℕ} (t₀ : ℝ) (x₀ : Space d) {R s : ℝ} (hR : 0 < R)
    (O : Space d ≃ₗᵢ[ℝ] Space d) {A : Set (SpaceTime d)} (hA : MeasurableSet A)
    {f : SpaceTime d → ℝ} (hf : AEStronglyMeasurable f (volume.restrict A)) :
    eLpNorm (fun z => f (spacetimeAffine t₀ x₀ R s hR O z)) 2
      (volume.restrict (spacetimeAffine t₀ x₀ R s hR O ⁻¹' A)) =
      ENNReal.ofReal (R ^ (-(d : ℝ) / 2 - s)) * eLpNorm f 2 (volume.restrict A) := by
  have h := spacetime_eLpNorm_affine_of_aestronglyMeasurable t₀ x₀ (s := s) hR O hA hf 2
  rw [invExponent_two, ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
    ← Real.rpow_neg hR.le, ← Real.rpow_mul hR.le,
    show -((d : ℝ) + 2 * s) * (1 / 2) = -(d : ℝ) / 2 - s by ring] at h
  exact h

theorem spacetimeAffine_integral_restrict_of_aestronglyMeasurable
    {d : ℕ} (t₀ : ℝ) (x₀ : Space d) {R s : ℝ} (hR : 0 < R)
    (O : Space d ≃ₗᵢ[ℝ] Space d) {A : Set (SpaceTime d)} (hA : MeasurableSet A)
    {f : SpaceTime d → ℝ} (hf : AEStronglyMeasurable f (volume.restrict A)) :
    (∫ z in spacetimeAffine t₀ x₀ R s hR O ⁻¹' A, f (spacetimeAffine t₀ x₀ R s hR O z)) =
      (R ^ ((d : ℝ) + 2 * s))⁻¹ * ∫ z in A, f z := by
  let P := spacetimeAffine t₀ x₀ R s hR O
  have hmap := spacetimeAffine_map_restrict t₀ x₀ R s hR O A hA
  have hfmap : AEStronglyMeasurable f (Measure.map P (volume.restrict (P ⁻¹' A))) := by
    rw [hmap]
    exact hf.mono_ac Measure.smul_absolutelyContinuous
  rw [← integral_map P.continuous.measurable.aemeasurable hfmap, hmap, integral_smul_measure]
  simp [ENNReal.toReal_ofReal, inv_nonneg.mpr (Real.rpow_nonneg hR.le _)]

/-- Raise the affine norm identity to a positive finite real exponent. -/
theorem spacetime_eLpNorm_power_affine
    {d : ℕ} (t₀ : ℝ) (x₀ : Space d) (R s p : ℝ) (hR : 0 < R) (hp : 0 < p)
    (O : Space d ≃ₗᵢ[ℝ] Space d) (A : Set (SpaceTime d)) (hA : MeasurableSet A)
    (f : SpaceTime d → ℝ)
    (hmem : MemLp (fun z => f (spacetimeAffine t₀ x₀ R s hR O z))
      (ENNReal.ofReal p) ((volume : Measure (SpaceTime d)).restrict
        (spacetimeAffine t₀ x₀ R s hR O ⁻¹' A))) :
    MemLp f (ENNReal.ofReal p) ((volume : Measure (SpaceTime d)).restrict A) ∧
      eLpNorm (fun z => f (spacetimeAffine t₀ x₀ R s hR O z)) (ENNReal.ofReal p)
        ((volume : Measure (SpaceTime d)).restrict
          (spacetimeAffine t₀ x₀ R s hR O ⁻¹' A)) ^ p =
        ENNReal.ofReal ((R ^ ((d : ℝ) + 2 * s))⁻¹) *
          eLpNorm f (ENNReal.ofReal p) ((volume : Measure (SpaceTime d)).restrict A) ^ p := by
  rcases spacetime_eLpNorm_affine_of_memLp t₀ x₀ R s hR O A hA f
      (ENNReal.ofReal p) hmem with ⟨hphysical, hnorm⟩
  have hInv : invExponent (ENNReal.ofReal p) = 1 / p := by
    dsimp [invExponent]
    rw [← ENNReal.ofReal_inv_of_pos hp,
      ENNReal.toReal_ofReal (inv_nonneg.mpr hp.le)]
    exact (one_div p).symm
  let c : ℝ≥0∞ := ENNReal.ofReal ((R ^ ((d : ℝ) + 2 * s))⁻¹)
  refine ⟨hphysical, ?_⟩
  calc
    _ = (c ^ invExponent (ENNReal.ofReal p) *
        eLpNorm f (ENNReal.ofReal p) ((volume : Measure (SpaceTime d)).restrict A)) ^ p := by
          rw [hnorm]
    _ = (c ^ invExponent (ENNReal.ofReal p)) ^ p *
        eLpNorm f (ENNReal.ofReal p) ((volume : Measure (SpaceTime d)).restrict A) ^ p := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le]
    _ = c ^ (invExponent (ENNReal.ofReal p) * p) *
        eLpNorm f (ENNReal.ofReal p) ((volume : Measure (SpaceTime d)).restrict A) ^ p := by
          rw [← ENNReal.rpow_mul]
    _ = c * eLpNorm f (ENNReal.ofReal p)
        ((volume : Measure (SpaceTime d)).restrict A) ^ p := by
          rw [hInv, one_div_mul_cancel hp.ne', ENNReal.rpow_one]
    _ = _ := rfl

/-- Convert a unit-cylinder power bound into its physical-cylinder form. -/
theorem spacetime_eLpNorm_power_physical_bound
    {d : ℕ} (t₀ : ℝ) (x₀ : Space d) (R s p A₀ : ℝ)
    (hR : 0 < R) (hp : 0 < p) (hA₀ : 0 ≤ A₀)
    (O : Space d ≃ₗᵢ[ℝ] Space d) (A : Set (SpaceTime d)) (hA : MeasurableSet A)
    (f : SpaceTime d → ℝ)
    (hmem : MemLp (fun z => f (spacetimeAffine t₀ x₀ R s hR O z))
      (ENNReal.ofReal p) ((volume : Measure (SpaceTime d)).restrict
        (spacetimeAffine t₀ x₀ R s hR O ⁻¹' A)))
    (hbound : eLpNorm (fun z => f (spacetimeAffine t₀ x₀ R s hR O z))
      (ENNReal.ofReal p) ((volume : Measure (SpaceTime d)).restrict
        (spacetimeAffine t₀ x₀ R s hR O ⁻¹' A)) ^ p ≤ ENNReal.ofReal A₀) :
    MemLp f (ENNReal.ofReal p) ((volume : Measure (SpaceTime d)).restrict A) ∧
      eLpNorm f (ENNReal.ofReal p) ((volume : Measure (SpaceTime d)).restrict A) ^ p ≤
        ENNReal.ofReal (R ^ ((d : ℝ) + 2 * s) * A₀) := by
  rcases spacetime_eLpNorm_power_affine t₀ x₀ R s p hR hp O A hA f hmem with
    ⟨hphysical, hpower⟩
  let J : ℝ := R ^ ((d : ℝ) + 2 * s)
  have hJpos : 0 < J := by
    dsimp [J]
    exact Real.rpow_pos_of_pos hR _
  have hcancel : ENNReal.ofReal J * ENNReal.ofReal (J⁻¹) = 1 := by
    rw [← ENNReal.ofReal_mul hJpos.le, mul_inv_cancel₀ hJpos.ne']
    simp
  have hboundScaled : ENNReal.ofReal (J⁻¹) *
      eLpNorm f (ENNReal.ofReal p) ((volume : Measure (SpaceTime d)).restrict A) ^ p ≤
        ENNReal.ofReal A₀ := by
    rw [← hpower]
    exact hbound
  refine ⟨hphysical, ?_⟩
  calc
    _ = (ENNReal.ofReal J * ENNReal.ofReal (J⁻¹)) *
        eLpNorm f (ENNReal.ofReal p) ((volume : Measure (SpaceTime d)).restrict A) ^ p := by
          rw [hcancel, one_mul]
    _ = ENNReal.ofReal J * (ENNReal.ofReal (J⁻¹) *
        eLpNorm f (ENNReal.ofReal p) ((volume : Measure (SpaceTime d)).restrict A) ^ p) := by
          rw [mul_assoc]
    _ ≤ ENNReal.ofReal J * ENNReal.ofReal A₀ := mul_le_mul_of_nonneg_left hboundScaled bot_le
    _ = ENNReal.ofReal (J * A₀) := (ENNReal.ofReal_mul' hA₀).symm

end MathLeanDirichletHeatKernelBounds.Internal
