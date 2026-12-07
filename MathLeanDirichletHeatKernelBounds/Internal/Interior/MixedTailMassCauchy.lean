/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.MixedNorms
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Prod

/-! Generic actual spatial-mass control from a finite mixed `L∞ₜL²ₓ` norm.

This file contains no equation, weak-solution predicate, tail estimate, or
pre-supplied spatial bound.  The input `T` in the weighted result is only an
integrable nonnegative time function.
-/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open MeasureTheory
open scoped ENNReal

private theorem mixedTailSpatialL1Mass_aestronglyMeasurable
    {d : ℕ} {I : Set ℝ} {D : Set (Space d)}
    (_hDfinite : (volume : Measure (Space d)) D < ∞)
    (u : SpaceTime d → ℝ)
    (hu : AEStronglyMeasurable u
      ((volume : Measure (SpaceTime d)).restrict (I ×ˢ D))) :
    AEStronglyMeasurable (fun t : ℝ => ∫ x : Space d in D, |u (t, x)|)
      ((volume : Measure ℝ).restrict I) := by
  let μD : Measure (Space d) := (volume : Measure (Space d)).restrict D
  have huProd : AEStronglyMeasurable u
      (((volume : Measure ℝ).restrict I).prod
        ((volume : Measure (Space d)).restrict D)) := by
    rw [← spacetime_restrict_eq_prod I D]
    exact hu
  have hmass : AEStronglyMeasurable
      (fun t : ℝ => ∫ x : Space d, ‖u (t, x)‖ ∂μD)
      ((volume : Measure ℝ).restrict I) :=
    huProd.norm.integral_prod_right'
  change AEStronglyMeasurable (fun t : ℝ => ∫ x : Space d, |u (t, x)| ∂μD) _
  simpa only [Real.norm_eq_abs] using hmass

/-- A finite actual mixed `L∞ₜL²ₓ` norm gives actual `L²` spatial sections and
the sharp spatial Cauchy bound for the actual `L¹` mass, for almost every time.
No finiteness assumption on the time measure is needed. -/
theorem mixedTailMass_spatialL1_bound
    {d : ℕ} {I : Set ℝ} {D : Set (Space d)}
    (_hI : MeasurableSet I) (_hD : MeasurableSet D)
    (hDfinite : (volume : Measure (Space d)) D < ∞)
    (u : SpaceTime d → ℝ)
    (hu : AEStronglyMeasurable u
      ((volume : Measure (SpaceTime d)).restrict (I ×ˢ D)))
    (hN : mixedLpNorm ∞ 2 I D u < ∞) :
    ∀ᵐ t ∂(volume : Measure ℝ).restrict I,
      MemLp (fun x : Space d => u (t, x)) 2
          ((volume : Measure (Space d)).restrict D) ∧
        (∫ x : Space d in D, |u (t, x)|) ≤
          Real.sqrt ((volume : Measure (Space d)) D).toReal *
            (mixedLpNorm ∞ 2 I D u).toReal := by
  let μI : Measure ℝ := (volume : Measure ℝ).restrict I
  let μD : Measure (Space d) := (volume : Measure (Space d)).restrict D
  let μcyl : Measure (SpaceTime d) :=
    (volume : Measure (SpaceTime d)).restrict (I ×ˢ D)
  let : IsFiniteMeasure μD :=
    MeasureTheory.isFiniteMeasure_restrict.mpr (ne_of_lt hDfinite)
  have hμDfinite : μD Set.univ < ∞ := by
    simpa only [μD, Measure.restrict_apply_univ] using hDfinite
  have hvolpow : (μD Set.univ) ^ (1 / 2 : ℝ) < ∞ :=
    ENNReal.rpow_lt_top_of_nonneg (by norm_num) hμDfinite.ne
  let huAE : AEMeasurable u μcyl := hu.aemeasurable
  let uModel : SpaceTime d → ℝ := huAE.mk u
  have huModelMeas : Measurable uModel := huAE.measurable_mk
  have huModelEq : u =ᵐ[μcyl] uModel := huAE.ae_eq_mk
  have huSlices : ∀ᵐ t ∂μI,
      (fun x : Space d => u (t, x)) =ᵐ[μD]
        (fun x => uModel (t, x)) := by
    simpa only [μI, μD, μcyl, Filter.EventuallyEq] using
      (ae_slices_of_ae_spacetime_restrict (I := I) (D := D) huModelEq)
  let F : ℝ → ℝ≥0∞ := fun t =>
    eLpNorm (fun x : Space d => uModel (t, x)) 2 μD
  have hFmeas : Measurable F := by
    dsimp [F, μD]
    exact measurable_spatial_eLpNorm_two D uModel huModelMeas
  have hFstrongVol : AEStronglyMeasurable F (volume : Measure ℝ) :=
    hFmeas.aestronglyMeasurable
  have hFstrong : AEStronglyMeasurable F μI :=
    hFstrongVol.mono_measure Measure.restrict_le_self
  have hnormModel : mixedLpNorm ∞ 2 I D uModel = mixedLpNorm ∞ 2 I D u :=
    (mixedLpNorm_congr_ae ∞ 2 I D huModelEq).symm
  have hessModel : eLpNormEssSup F μI = mixedLpNorm ∞ 2 I D uModel := by
    calc
      eLpNormEssSup F μI = eLpNorm F ∞ μI :=
        (eLpNorm_exponent_top hFstrong).symm
      _ = mixedLpNorm ∞ 2 I D uModel := by rfl
  have hess : eLpNormEssSup F μI = mixedLpNorm ∞ 2 I D u :=
    hessModel.trans hnormModel
  have hFbound : ∀ᵐ t ∂μI, F t ≤ mixedLpNorm ∞ 2 I D u := by
    filter_upwards [eNorm_ae_le_eLpNormEssSup F μI] with t ht
    simpa only [eNorm_eq_self, hess] using ht
  filter_upwards [hFbound, huSlices] with t ht hslice
  have hFfinite : F t < ∞ := lt_of_le_of_lt ht hN
  have hmodelMem : MemLp (fun x : Space d => uModel (t, x)) 2 μD :=
    (memLp_iff_eLpNorm_of_ne_zero (by norm_num)).2 hFfinite
  have hactualMem : MemLp (fun x : Space d => u (t, x)) 2 μD :=
    (memLp_congr_ae hslice).mpr hmodelMem
  have hactualNorm : eLpNorm (fun x : Space d => u (t, x)) 2 μD = F t := by
    dsimp [F]
    exact eLpNorm_congr_ae hslice
  have hactualNormFinite : eLpNorm (fun x : Space d => u (t, x)) 2 μD < ∞ := by
    rw [hactualNorm]
    exact hFfinite
  have hcmp : eLpNorm (fun x : Space d => u (t, x)) 1 μD ≤
      eLpNorm (fun x : Space d => u (t, x)) 2 μD *
        (μD Set.univ) ^ (1 / 2 : ℝ) := by
    convert eLpNorm_le_eLpNorm_mul_rpow_measure_univ
        (p := (1 : ℝ≥0∞)) (q := (2 : ℝ≥0∞)) (by norm_num)
        hactualMem.aestronglyMeasurable using 1; norm_num
  have hcmpRHSfinite :
      eLpNorm (fun x : Space d => u (t, x)) 2 μD *
        (μD Set.univ) ^ (1 / 2 : ℝ) < ∞ :=
    ENNReal.mul_lt_top hactualNormFinite hvolpow
  have hL1finite : eLpNorm (fun x : Space d => u (t, x)) 1 μD < ∞ :=
    lt_of_le_of_lt hcmp hcmpRHSfinite
  have hL1 : MemLp (fun x : Space d => u (t, x)) 1 μD :=
    (memLp_iff_eLpNorm_of_ne_zero (by norm_num)).2 hL1finite
  have hmassNorm :
      (eLpNorm (fun x : Space d => u (t, x)) 1 μD).toReal =
        (∫ x : Space d in D, |u (t, x)|) := by
    rw [toReal_eLpNorm, lpNorm_one_eq_integral_norm hL1.aestronglyMeasurable]
    simp only [Real.norm_eq_abs, μD]
  have hrealCmp :
      (eLpNorm (fun x : Space d => u (t, x)) 1 μD).toReal ≤
        (eLpNorm (fun x : Space d => u (t, x)) 2 μD).toReal *
          Real.sqrt (μD Set.univ).toReal := by
    have h := ENNReal.toReal_mono hcmpRHSfinite.ne hcmp
    simpa only [ENNReal.toReal_mul, ← ENNReal.toReal_rpow,
      ← Real.sqrt_eq_rpow] using h
  have hμD_univ : μD Set.univ = (volume : Measure (Space d)) D := by
    simp only [μD, Measure.restrict_apply_univ]
  have hrealCmpVolume :
      (eLpNorm (fun x : Space d => u (t, x)) 1 μD).toReal ≤
        (eLpNorm (fun x : Space d => u (t, x)) 2 μD).toReal *
          Real.sqrt ((volume : Measure (Space d)) D).toReal := by
    simpa only [hμD_univ] using hrealCmp
  have hnormLe :
      eLpNorm (fun x : Space d => u (t, x)) 2 μD ≤ mixedLpNorm ∞ 2 I D u := by
    rw [hactualNorm]
    exact ht
  have hnormLeReal :
      (eLpNorm (fun x : Space d => u (t, x)) 2 μD).toReal ≤
        (mixedLpNorm ∞ 2 I D u).toReal :=
    ENNReal.toReal_mono hN.ne hnormLe
  refine ⟨hactualMem, ?_⟩
  calc
    (∫ x : Space d in D, |u (t, x)|) =
        (eLpNorm (fun x : Space d => u (t, x)) 1 μD).toReal := hmassNorm.symm
    _ ≤ (eLpNorm (fun x : Space d => u (t, x)) 2 μD).toReal *
          Real.sqrt ((volume : Measure (Space d)) D).toReal := hrealCmpVolume
    _ ≤ (mixedLpNorm ∞ 2 I D u).toReal *
          Real.sqrt ((volume : Measure (Space d)) D).toReal :=
      mul_le_mul_of_nonneg_right hnormLeReal (Real.sqrt_nonneg _)
    _ = Real.sqrt ((volume : Measure (Space d)) D).toReal *
          (mixedLpNorm ∞ 2 I D u).toReal := by ring

/-- The actual spatial `L¹` mass times any integrable nonnegative time weight
is integrable, with its integral controlled by the actual mixed norm and the
`L¹` norm of the weight. -/
theorem mixedTailMass_weighted_integrable_bound
    {d : ℕ} {I : Set ℝ} {D : Set (Space d)}
    (_hI : MeasurableSet I) (_hD : MeasurableSet D)
    (hDfinite : (volume : Measure (Space d)) D < ∞)
    (u : SpaceTime d → ℝ)
    (hu : AEStronglyMeasurable u
      ((volume : Measure (SpaceTime d)).restrict (I ×ˢ D)))
    (hN : mixedLpNorm ∞ 2 I D u < ∞)
    (T : ℝ → ℝ)
    (hT : Integrable T ((volume : Measure ℝ).restrict I))
    (hTnonneg : ∀ᵐ t ∂(volume : Measure ℝ).restrict I, 0 ≤ T t) :
    Integrable (fun t => (∫ x : Space d in D, |u (t, x)|) * T t)
        ((volume : Measure ℝ).restrict I) ∧
      (∫ t, (∫ x : Space d in D, |u (t, x)|) * T t
          ∂(volume : Measure ℝ).restrict I) ≤
        Real.sqrt ((volume : Measure (Space d)) D).toReal *
          (mixedLpNorm ∞ 2 I D u).toReal *
            (∫ t, T t ∂(volume : Measure ℝ).restrict I) := by
  let μI : Measure ℝ := (volume : Measure ℝ).restrict I
  let C : ℝ :=
    Real.sqrt ((volume : Measure (Space d)) D).toReal *
      (mixedLpNorm ∞ 2 I D u).toReal
  have hCnonneg : 0 ≤ C := by
    dsimp [C]
    exact mul_nonneg (Real.sqrt_nonneg _) ENNReal.toReal_nonneg
  have hMass := mixedTailMass_spatialL1_bound _hI _hD hDfinite u hu hN
  have hMassStrong : AEStronglyMeasurable (fun t : ℝ => ∫ x : Space d in D, |u (t, x)|) μI := by
    simpa only [μI] using
      mixedTailSpatialL1Mass_aestronglyMeasurable hDfinite u hu
  have hTStrong : AEStronglyMeasurable T μI := by
    simpa only [μI] using hT.aestronglyMeasurable
  have hweightedStrong : AEStronglyMeasurable
      (fun t => (∫ x : Space d in D, |u (t, x)|) * T t) μI :=
    hMassStrong.mul hTStrong
  have hmajor : Integrable (fun t => C * T t) μI := by
    simpa only [μI] using hT.const_mul C
  have hmassNonneg : ∀ t, 0 ≤ (∫ x : Space d in D, |u (t, x)|) := by
    intro t
    exact integral_nonneg (fun x => abs_nonneg (u (t, x)))
  have hpoint : ∀ᵐ t ∂μI,
      (∫ x : Space d in D, |u (t, x)|) * T t ≤ C * T t := by
    filter_upwards [hMass, hTnonneg] with t hMt hTt
    dsimp [C]
    exact mul_le_mul_of_nonneg_right hMt.2 hTt
  have hnormpoint : ∀ᵐ t ∂μI,
      ‖(∫ x : Space d in D, |u (t, x)|) * T t‖ ≤ ‖C * T t‖ := by
    filter_upwards [hpoint, Filter.Eventually.of_forall hmassNonneg, hTnonneg] with t hpt hm ht
    calc
      ‖(∫ x : Space d in D, |u (t, x)|) * T t‖ =
          (∫ x : Space d in D, |u (t, x)|) * T t := by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hm ht)]
      _ ≤ C * T t := hpt
      _ = ‖C * T t‖ := by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hCnonneg ht)]
  have hweighted : Integrable
      (fun t => (∫ x : Space d in D, |u (t, x)|) * T t) μI :=
    hmajor.mono hweightedStrong hnormpoint
  refine ⟨?_, ?_⟩
  · simpa only [μI] using hweighted
  · calc
      (∫ t, (∫ x : Space d in D, |u (t, x)|) * T t ∂μI) ≤
          ∫ t, C * T t ∂μI := integral_mono_ae hweighted hmajor hpoint
      _ = C * (∫ t, T t ∂μI) := by rw [integral_const_mul]
      _ = Real.sqrt ((volume : Measure (Space d)) D).toReal *
            (mixedLpNorm ∞ 2 I D u).toReal *
              (∫ t, T t ∂μI) := by rfl

end MathLeanDirichletHeatKernelBounds.Internal.Interior
