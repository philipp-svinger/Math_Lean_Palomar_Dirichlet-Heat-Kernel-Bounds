/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.NormScaling
public import Mathlib.MeasureTheory.Function.LpSpace.Basic

/-! Pullback of canonical domain `L²` sections through spatial affine charts. -/

public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

open MeasureTheory
open scoped ENNReal

private def affineL2TargetMeasure {d : ℕ} (D : Set (Space d)) : Measure (Space d) :=
  (volume : Measure (Space d)).restrict D

private def affineL2SourceMeasure {d : ℕ} (D : Set (Space d))
    (x₀ : Space d) (R : ℝ) (hR : 0 < R) (O : Space d ≃ₗᵢ[ℝ] Space d) :
    Measure (Space d) :=
  (volume : Measure (Space d)).restrict (spatialAffine x₀ R hR O ⁻¹' D)

private def affineL2Jacobian (d : ℕ) (R : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((R ^ d)⁻¹)

private theorem affineL2Pullback_measurePreserving
    {d : ℕ} (D : Set (Space d)) (hD : MeasurableSet D)
    (x₀ : Space d) (R : ℝ) (hR : 0 < R)
    (O : Space d ≃ₗᵢ[ℝ] Space d) :
    MeasurePreserving (spatialAffine x₀ R hR O)
      (affineL2SourceMeasure D x₀ R hR O)
      (affineL2Jacobian d R • affineL2TargetMeasure D) := by
  refine ⟨(spatialAffine x₀ R hR O).continuous.measurable, ?_⟩
  change Measure.map (spatialAffine x₀ R hR O)
      ((volume : Measure (Space d)).restrict (spatialAffine x₀ R hR O ⁻¹' D)) =
    ENNReal.ofReal ((R ^ d)⁻¹) •
      ((volume : Measure (Space d)).restrict D)
  exact spatialAffine_map_restrict x₀ R hR O D hD

/-- Changing a measure by a finite scalar leaves `L²` data unchanged as an
a.e. class, while retaining the changed norm. -/
private def l2_smul_measure_linear {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (c : ℝ≥0∞) (hcTop : c ≠ ∞) :
    Lp ℝ 2 μ →ₗ[ℝ] Lp ℝ 2 (c • μ) where
  toFun f := ((Lp.memLp f).smul_measure hcTop).toLp f
  map_add' f g := by
    apply Lp.ext
    have hMeasure : c • μ ≪ μ := Measure.smul_absolutelyContinuous
    have hsum : (↑(f + g) : α → ℝ) =ᵐ[c • μ] (fun x => f x + g x) :=
      hMeasure.ae_le (Lp.coeFn_add f g)
    have hsumOut := Lp.coeFn_add
      (((Lp.memLp f).smul_measure hcTop).toLp f)
      (((Lp.memLp g).smul_measure hcTop).toLp g)
    filter_upwards [
      (((Lp.memLp (f + g)).smul_measure hcTop).coeFn_toLp),
      (((Lp.memLp f).smul_measure hcTop).coeFn_toLp),
      (((Lp.memLp g).smul_measure hcTop).coeFn_toLp), hsum, hsumOut]
      with x hfg hf hg hfg' hsumOut'
    calc
      (((Lp.memLp (f + g)).smul_measure hcTop).toLp (⇑(f + g) : α → ℝ) : Lp ℝ 2 (c • μ)) x =
          (f + g) x := hfg
      _ = f x + g x := hfg'
      _ = (((Lp.memLp f).smul_measure hcTop).toLp f : Lp ℝ 2 (c • μ)) x +
          (((Lp.memLp g).smul_measure hcTop).toLp g : Lp ℝ 2 (c • μ)) x := by
        rw [hf, hg]
      _ = ((((Lp.memLp f).smul_measure hcTop).toLp f) +
          (((Lp.memLp g).smul_measure hcTop).toLp g) : Lp ℝ 2 (c • μ)) x :=
        hsumOut'.symm
  map_smul' a f := by
    apply Lp.ext
    have hMeasure : c • μ ≪ μ := Measure.smul_absolutelyContinuous
    have hsmul : (↑(a • f) : α → ℝ) =ᵐ[c • μ] (fun x => a • f x) :=
      hMeasure.ae_le (Lp.coeFn_smul a f)
    have hsmulOut := Lp.coeFn_smul a (((Lp.memLp f).smul_measure hcTop).toLp f)
    filter_upwards [
      (((Lp.memLp (a • f)).smul_measure hcTop).coeFn_toLp),
      (((Lp.memLp f).smul_measure hcTop).coeFn_toLp), hsmul, hsmulOut]
      with x haf hf haf' hsmulOut'
    calc
      (((Lp.memLp (a • f)).smul_measure hcTop).toLp (⇑(a • f) : α → ℝ) : Lp ℝ 2 (c • μ)) x =
          (a • f) x := haf
      _ = a • f x := haf'
      _ = a • (((Lp.memLp f).smul_measure hcTop).toLp f : Lp ℝ 2 (c • μ)) x := by
        rw [hf]
      _ = (a • (((Lp.memLp f).smul_measure hcTop).toLp f :
          Lp ℝ 2 (c • μ))) x := hsmulOut'.symm

private def affineL2PullbackLinearMap
    {d : ℕ} (D : Set (Space d)) (hD : MeasurableSet D)
    (x₀ : Space d) (R : ℝ) (hR : 0 < R)
    (O : Space d ≃ₗᵢ[ℝ] Space d) :
    Lp ℝ 2 (affineL2TargetMeasure D) →ₗ[ℝ]
      Lp ℝ 2 (affineL2SourceMeasure D x₀ R hR O) := by
  let c := affineL2Jacobian d R
  have hcTop : c ≠ ∞ := by
    dsimp [c, affineL2Jacobian]
    exact ENNReal.ofReal_ne_top
  exact (Lp.compMeasurePreservingₗ ℝ (spatialAffine x₀ R hR O)
      (affineL2Pullback_measurePreserving D hD x₀ R hR O)).comp
    (l2_smul_measure_linear (affineL2TargetMeasure D) c hcTop)

private theorem affineL2PullbackLinearMap_ae
    {d : ℕ} (D : Set (Space d)) (hD : MeasurableSet D)
    (x₀ : Space d) (R : ℝ) (hR : 0 < R)
    (O : Space d ≃ₗᵢ[ℝ] Space d)
    (f : Lp ℝ 2 (affineL2TargetMeasure D)) :
    (affineL2PullbackLinearMap D hD x₀ R hR O f : Space d → ℝ) =ᵐ[
      affineL2SourceMeasure D x₀ R hR O]
      (fun x => f (spatialAffine x₀ R hR O x)) := by
  let c := affineL2Jacobian d R
  have hcTop : c ≠ ∞ := by
    dsimp [c, affineL2Jacobian]
    exact ENNReal.ofReal_ne_top
  let A := l2_smul_measure_linear (affineL2TargetMeasure D) c hcTop
  have hscaled : (A f : Space d → ℝ) =ᵐ[c • affineL2TargetMeasure D] f := by
    change ((((Lp.memLp f).smul_measure hcTop).toLp f :
      Lp ℝ 2 (c • affineL2TargetMeasure D)) : Space d → ℝ) =ᵐ[
        c • affineL2TargetMeasure D] f
    exact ((Lp.memLp f).smul_measure hcTop).coeFn_toLp
  have hpres := affineL2Pullback_measurePreserving D hD x₀ R hR O
  change (Lp.compMeasurePreserving (spatialAffine x₀ R hR O) hpres (A f) :
      Space d → ℝ) =ᵐ[affineL2SourceMeasure D x₀ R hR O] _
  exact (Lp.coeFn_compMeasurePreserving (A f) hpres).trans
    (hpres.quasiMeasurePreserving.ae_eq_comp hscaled)

/-- The pullback has the exact `R^(-d/2)` norm on each `L²` vector. The
measurable representative in the proof is only used to invoke the checked
restricted `eLpNorm` scaling identity. -/
private theorem affineL2PullbackLinearMap_norm
    {d : ℕ} (D : Set (Space d)) (hD : MeasurableSet D)
    (x₀ : Space d) (R : ℝ) (hR : 0 < R)
    (O : Space d ≃ₗᵢ[ℝ] Space d)
    (f : Lp ℝ 2 (affineL2TargetMeasure D)) :
    ‖affineL2PullbackLinearMap D hD x₀ R hR O f‖ =
      R ^ (-(d : ℝ) / 2) * ‖f‖ := by
  let v : Space d → ℝ := (Lp.aestronglyMeasurable f).mk
  have hv : Measurable v := (Lp.aestronglyMeasurable f).measurable_mk
  have hfv : (f : Space d → ℝ) =ᵐ[affineL2TargetMeasure D] v :=
    (Lp.aestronglyMeasurable f).ae_eq_mk
  have hScaledAbsolutelyContinuous :
      affineL2Jacobian d R • affineL2TargetMeasure D ≪ affineL2TargetMeasure D :=
    Measure.smul_absolutelyContinuous
  have hfvScaled : (f : Space d → ℝ) =ᵐ[
      affineL2Jacobian d R • affineL2TargetMeasure D] v :=
    hScaledAbsolutelyContinuous.ae_le hfv
  have hQ := (affineL2Pullback_measurePreserving D hD x₀ R hR O).quasiMeasurePreserving
  have hTae := (affineL2PullbackLinearMap_ae D hD x₀ R hR O f).trans (hQ.ae_eq_comp hfvScaled)
  have hFactor :
      ENNReal.ofReal ((R ^ d)⁻¹) ^ invExponent (2 : ℝ≥0∞) =
        ENNReal.ofReal (R ^ (-(d : ℝ) / 2)) := by
    rw [spatialNormFactor_eq_rpow (2 : ℝ≥0∞) R hR]
    rw [show invExponent (2 : ℝ≥0∞) = 1 / 2 by norm_num [invExponent]]
    apply congrArg ENNReal.ofReal
    congr 1; ring
  calc
    ‖affineL2PullbackLinearMap D hD x₀ R hR O f‖ =
        ENNReal.toReal (eLpNorm (fun x => v (spatialAffine x₀ R hR O x)) 2
          (affineL2SourceMeasure D x₀ R hR O)) := by
      rw [Lp.norm_def, eLpNorm_congr_ae hTae]
      rfl
    _ = ENNReal.toReal
        (ENNReal.ofReal ((R ^ d)⁻¹) ^ invExponent (2 : ℝ≥0∞) *
          eLpNorm v 2 (affineL2TargetMeasure D)) := by
      simp only [affineL2SourceMeasure, affineL2TargetMeasure,
        spatial_eLpNorm_affine (2 : ℝ≥0∞) D hD v hv x₀ R hR O]
    _ = ENNReal.toReal
        (ENNReal.ofReal (R ^ (-(d : ℝ) / 2)) *
          eLpNorm v 2 (affineL2TargetMeasure D)) := by
      rw [hFactor]
    _ = R ^ (-(d : ℝ) / 2) *
        ENNReal.toReal (eLpNorm v 2 (affineL2TargetMeasure D)) := by
      rw [ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (Real.rpow_pos_of_pos hR _).le]
    _ = R ^ (-(d : ℝ) / 2) *
        ENNReal.toReal (eLpNorm (f : Space d → ℝ) 2 (affineL2TargetMeasure D)) := by
      rw [eLpNorm_congr_ae hfv]
    _ = R ^ (-(d : ℝ) / 2) * ‖f‖ := by
      rw [Lp.norm_def]

/-- Bounded linear pullback of domain `L²` data through a positive spatial
affine chart. Its vector norm is scaled exactly by `R^(-d/2)`. -/
def spatialAffine_l2_pullback
    {d : ℕ} (D : Set (Space d)) (hD : MeasurableSet D)
    (x₀ : Space d) (R : ℝ) (hR : 0 < R)
    (O : Space d ≃ₗᵢ[ℝ] Space d) :
    Lp ℝ 2 ((volume : Measure (Space d)).restrict D) →L[ℝ]
      Lp ℝ 2 ((volume : Measure (Space d)).restrict
        (spatialAffine x₀ R hR O ⁻¹' D)) := by
  exact (affineL2PullbackLinearMap D hD x₀ R hR O).mkContinuous
    (R ^ (-(d : ℝ) / 2)) (by
      intro f
      rw [affineL2PullbackLinearMap_norm D hD x₀ R hR O f])

/-- Exact `L²` norm scaling for the affine pullback. -/
theorem spatialAffine_l2_pullback_norm
    {d : ℕ} (D : Set (Space d)) (hD : MeasurableSet D)
    (x₀ : Space d) (R : ℝ) (hR : 0 < R)
    (O : Space d ≃ₗᵢ[ℝ] Space d)
    (f : Lp ℝ 2 ((volume : Measure (Space d)).restrict D)) :
    ‖spatialAffine_l2_pullback D hD x₀ R hR O f‖ =
      R ^ (-(d : ℝ) / 2) * ‖f‖ := by
  change ‖affineL2PullbackLinearMap D hD x₀ R hR O f‖ = _
  exact affineL2PullbackLinearMap_norm D hD x₀ R hR O f

/-- The pullback represents the exact AE composition of the original data
with the affine chart, on the pulled-back domain. -/
theorem spatialAffine_l2_pullback_ae
    {d : ℕ} (D : Set (Space d)) (hD : MeasurableSet D)
    (x₀ : Space d) (R : ℝ) (hR : 0 < R)
    (O : Space d ≃ₗᵢ[ℝ] Space d)
    (f : Lp ℝ 2 ((volume : Measure (Space d)).restrict D)) :
    (spatialAffine_l2_pullback D hD x₀ R hR O f : Space d → ℝ) =ᵐ[
      (volume : Measure (Space d)).restrict (spatialAffine x₀ R hR O ⁻¹' D)]
      (fun x => f (spatialAffine x₀ R hR O x)) := by
  change (affineL2PullbackLinearMap D hD x₀ R hR O f : Space d → ℝ) =ᵐ[
    affineL2SourceMeasure D x₀ R hR O] _
  exact affineL2PullbackLinearMap_ae D hD x₀ R hR O f

end MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

end
