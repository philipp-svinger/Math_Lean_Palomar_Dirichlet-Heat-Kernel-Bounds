/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.BoundaryUpperTail
public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.BoundaryUpperDonor
public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.WholeSpaceProfileMass
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.WeakExteriorCutoff
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.MixedNorms
import MathLeanDirichletHeatKernelBounds.Internal.Interior.BufferedTailTimeNorm
import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.BoundaryElapsedGeometry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The smooth spatial cutoff and its exterior source on the fitted upper-bound
donor window. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

open MeasureTheory Metric Set Filter
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ENNReal

/-- The profile mass constant, enlarged to dominate both one and the exact
whole-space profile mass. -/
def boundaryUpperProfileMassCoefficient (d : ℕ) (s : ℝ) : ℝ :=
  max 1 ((volume : Measure (Space d)).real (ball 0 1) +
    (d : ℝ) * (volume : Measure (Space d)).real (ball 0 1) / (2 * s))

/-- The checked donor comparison constant for spatial points in the support
of the smooth cutoff with outer radius `2 * R`. -/
def boundaryUpperProfileDonorCoefficient (d : ℕ) (s : ℝ) : ℝ :=
  (2 * 2 ^ (1 / (2 * s)) + 1) ^ ((d : ℝ) + 2 * s)

/-- The structural source coefficient after converting the profile bound into
the section mass required by the scalar exterior-tail estimate. -/
def boundaryUpperCutoffSourceCoefficient (d : ℕ) (s Λ η : ℝ) : ℝ :=
  boundaryUpperTailCoefficient d s Λ η * boundaryUpperProfileMassCoefficient d s

private theorem boundaryUpper_profile_section_integrable_mass
    {d : ℕ} (hd : 0 < d) {s τ A : ℝ} (hs : 0 < s) (hτ : 0 < τ)
    (hA : 0 ≤ A) (y : Space d) (u : Space d → ℝ)
    (hu : Measurable u) (hu0 : ∀ x, 0 ≤ u x)
    (hprofile : ∀ x, u x ≤ A * wholeSpaceHeatKernelProfile s τ x y) :
    Integrable u volume ∧
      (∫ x, u x) ≤ A * boundaryUpperProfileMassCoefficient d s := by
  let M : ℝ := (volume : Measure (Space d)).real (ball 0 1) +
    (d : ℝ) * (volume : Measure (Space d)).real (ball 0 1) / (2 * s)
  have hP := wholeSpaceHeatKernelProfile_integrable_and_mass_eq hd hs hτ y
  have hmajor : Integrable (fun x => A * wholeSpaceHeatKernelProfile s τ x y) volume :=
    hP.1.const_mul A
  have hU : Integrable u volume := by
    apply Integrable.mono' hmajor hu.aestronglyMeasurable
    filter_upwards [] with x
    rw [Real.norm_eq_abs, abs_of_nonneg (hu0 x)]
    exact hprofile x
  have hmass : (∫ x, u x) ≤ A * (∫ x, wholeSpaceHeatKernelProfile s τ x y) := by
    calc
      _ ≤ ∫ x, A * wholeSpaceHeatKernelProfile s τ x y :=
        integral_mono_ae hU hmajor (Filter.Eventually.of_forall hprofile)
      _ = _ := by rw [integral_const_mul]
  have hMle : M ≤ boundaryUpperProfileMassCoefficient d s := by
    dsimp [M, boundaryUpperProfileMassCoefficient]
    exact le_max_right _ _
  refine ⟨hU, ?_⟩
  calc
    _ ≤ A * (∫ x, wholeSpaceHeatKernelProfile s τ x y) := hmass
    _ = A * M := by rw [hP.2]
    _ ≤ A * boundaryUpperProfileMassCoefficient d s :=
      mul_le_mul_of_nonneg_left hMle hA

private theorem boundaryUpper_tail_le_of_section_mass
    {d : ℕ} {s R M : ℝ} (hs : 0 < s) (hR : 0 < R)
    (x₀ : Space d) (u : SpaceTime d → ℝ) (t : ℝ)
    (hu : Integrable (fun x => u (t, x)) volume)
    (hu0 : ∀ x, 0 ≤ u (t, x))
    (hMass : (∫ x, u (t, x)) ≤ M) :
    tail s R x₀ u t ≤ ENNReal.ofReal (M * R ^ (-(d : ℝ))) := by
  let q : ℝ := (d : ℝ) + 2 * s
  let E : Set (Space d) := (ball x₀ R)ᶜ
  have hq : 0 < q := by
    dsimp [q]
    positivity
  have hAbsInt : Integrable (fun x => |u (t, x)|) volume :=
    hu.abs
  have hAbsEq : (∫ x, |u (t, x)|) = ∫ x, u (t, x) := by
    apply integral_congr_ae
    filter_upwards [] with x
    exact abs_of_nonneg (hu0 x)
  have hAbsMass : (∫ x, |u (t, x)|) ≤ M := by
    rw [hAbsEq]
    exact hMass
  have hAbsIntegralEq :
      ENNReal.ofReal (∫ x, |u (t, x)|) =
        ∫⁻ x, ENNReal.ofReal |u (t, x)| :=
    ofReal_integral_eq_lintegral_ofReal hAbsInt
      (Filter.Eventually.of_forall fun x => abs_nonneg (u (t, x)))
  have hExterior :
      (∫⁻ x in E, ENNReal.ofReal
        (|u (t, x)| / ‖x - x₀‖ ^ q)) ≤
        ENNReal.ofReal (R ^ (-q)) *
          (∫⁻ x in E, ENNReal.ofReal |u (t, x)|) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_mono_ae
    have hmem : ∀ᵐ x ∂(volume : Measure (Space d)).restrict E, x ∈ E :=
      ae_restrict_mem measurableSet_ball.compl
    filter_upwards [hmem] with x hx
    have hdist : R ≤ ‖x - x₀‖ := by
      have hnot : x ∉ ball x₀ R := hx
      have hdist' : R ≤ dist x x₀ :=
        le_of_not_gt (fun h => hnot (Metric.mem_ball.mpr h))
      simpa only [dist_eq_norm] using hdist'
    have hdistpos : 0 < ‖x - x₀‖ := hR.trans_le hdist
    have hpow : ‖x - x₀‖ ^ (-q) ≤ R ^ (-q) :=
      Real.rpow_le_rpow_of_nonpos hR hdist (neg_nonpos.mpr hq.le)
    have hreal : |u (t, x)| / ‖x - x₀‖ ^ q ≤
        R ^ (-q) * |u (t, x)| := by
      calc
        _ = |u (t, x)| * ‖x - x₀‖ ^ (-q) := by
          rw [div_eq_mul_inv, ← Real.rpow_neg hdistpos.le]
        _ ≤ |u (t, x)| * R ^ (-q) :=
          mul_le_mul_of_nonneg_left hpow (abs_nonneg _)
        _ = _ := by ring
    calc
      _ ≤ ENNReal.ofReal (R ^ (-q) * |u (t, x)|) :=
        ENNReal.ofReal_le_ofReal hreal
      _ = ENNReal.ofReal (R ^ (-q)) * ENNReal.ofReal |u (t, x)| :=
        ENNReal.ofReal_mul (Real.rpow_nonneg hR.le _)
  have hExteriorGlobal :
      (∫⁻ x in E, ENNReal.ofReal
        (|u (t, x)| / ‖x - x₀‖ ^ q)) ≤
        ENNReal.ofReal (R ^ (-q)) * ENNReal.ofReal (∫ x, |u (t, x)|) := by
    calc
      _ ≤ ENNReal.ofReal (R ^ (-q)) *
          (∫⁻ x in E, ENNReal.ofReal |u (t, x)|) := hExterior
      _ ≤ ENNReal.ofReal (R ^ (-q)) *
          (∫⁻ x, ENNReal.ofReal |u (t, x)|) :=
        mul_le_mul_of_nonneg_left
          (setLIntegral_le_lintegral E (fun x => ENNReal.ofReal |u (t, x)|))
          (by simp)
      _ = _ := by rw [← hAbsIntegralEq]
  have hRpow : R ^ (2 * s) * R ^ (-q) = R ^ (-(d : ℝ)) := by
    calc
      _ = R ^ (2 * s + (-q)) := (Real.rpow_add hR _ _).symm
      _ = _ := by
        rw [show 2 * s + (-q) = -(d : ℝ) by dsimp only [q]; ring]
  unfold tail
  calc
    _ ≤ ENNReal.ofReal (R ^ (2 * s)) *
        (ENNReal.ofReal (R ^ (-q)) *
          ENNReal.ofReal (∫ x, |u (t, x)|)) :=
      mul_le_mul_of_nonneg_left hExteriorGlobal (by simp)
    _ = ENNReal.ofReal (R ^ (2 * s) * R ^ (-q)) *
        ENNReal.ofReal (∫ x, |u (t, x)|) := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hR.le _)]
    _ = ENNReal.ofReal (R ^ (-(d : ℝ))) *
        ENNReal.ofReal (∫ x, |u (t, x)|) := by rw [hRpow]
    _ = ENNReal.ofReal
        (R ^ (-(d : ℝ)) * (∫ x, |u (t, x)|)) :=
      (ENNReal.ofReal_mul (Real.rpow_nonneg hR.le _)).symm
    _ ≤ ENNReal.ofReal (M * R ^ (-(d : ℝ))) := by
      apply ENNReal.ofReal_le_ofReal
      rw [mul_comm M (R ^ (-(d : ℝ)))]
      exact mul_le_mul_of_nonneg_left hAbsMass (Real.rpow_nonneg hR.le _)

private theorem boundaryUpper_exterior_source_nonneg_le
    {d : ℕ} {s «λ» Λ ell η A R : ℝ} {K : Kernel d}
    (hd : 0 < d) (hs : 0 < s ∧ s < 1)
    (hK : IsEllipticKernel s «λ» Λ K)
    (hlambda : 0 < «λ») (hLambda : «λ» ≤ Λ)
    (hell : 0 < ell) (hη : 0 < η) (hη₁ : η ≤ 1) (hA : 0 ≤ A)
    (hR : 0 < R)
    (hRscale : R = η * ell ^ (1 / (2 * s)))
    {x₀ z y x : Space d} {u : SpaceTime d → ℝ} {t τ : ℝ}
    (hTime : ell / 2 ≤ τ ∧ τ ≤ ell)
    (hx₀z : dist x₀ z ≤ R / 4) (hx : x ∈ ball z (R / 2))
    (huMeas : Measurable (fun w => u (t, w)))
    (huNonneg : ∀ w, 0 ≤ u (t, w))
    (huProfile : ∀ w,
      u (t, w) ≤ A * wholeSpaceHeatKernelProfile s τ w y) :
    0 ≤ exteriorCutoffSource K (ball z R)
        (ballCutoff z (2 * R) (by positivity : 0 < 2 * R)) u t x ∧
      exteriorCutoffSource K (ball z R)
        (ballCutoff z (2 * R) (by positivity : 0 < 2 * R)) u t x ≤
        boundaryUpperCutoffSourceCoefficient d s Λ η * A * R ^ (-2 * s) *
          wholeSpaceHeatKernelProfile s ell x₀ y := by
  let χ : Space d → ℝ := ballCutoff z (2 * R) (by positivity : 0 < 2 * R)
  let Cmass := boundaryUpperProfileMassCoefficient d s
  let A' := A * Cmass
  have hCmassOne : 1 ≤ Cmass := by
    dsimp [Cmass, boundaryUpperProfileMassCoefficient]
    exact le_max_left _ _
  have hA' : 0 ≤ A' := mul_nonneg hA (le_trans zero_le_one hCmassOne)
  have hAleA' : A ≤ A' := by
    dsimp [A']
    calc
      A = A * 1 := by ring
      _ ≤ A * Cmass := mul_le_mul_of_nonneg_left hCmassOne hA
  have hsection := boundaryUpper_profile_section_integrable_mass
    hd hs.1 (lt_of_lt_of_le (half_pos hell) hTime.1) hA y
    (fun w => u (t, w)) huMeas huNonneg huProfile
  let Kt : Kernel d := fun _ a b => K t a b
  have hKtMeas : Measurable (fun w => Kt τ x w) := by
    change Measurable (fun w => K t x w)
    exact (kernel_measurable_fixedTime hK t).comp
      (measurable_const.prodMk measurable_id)
  have hKtBound : ∀ w, x ≠ w →
      (Kt τ x w).toReal ≤ Λ * ‖x - w‖ ^ (-(d : ℝ) - 2 * s) := by
    intro w hxw
    change (K t x w).toReal ≤ _
    have hupper := (kernel_toReal_bounds hK hlambda hLambda t hxw).2
    have hnorm : 0 < ‖x - w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxw)
    calc
      _ ≤ Λ / ‖x - w‖ ^ ((d : ℝ) + 2 * s) := hupper
      _ = Λ * ‖x - w‖ ^ (-(d : ℝ) - 2 * s) := by
        rw [show -(d : ℝ) - 2 * s = -((d : ℝ) + 2 * s) by ring,
          Real.rpow_neg hnorm.le, div_eq_mul_inv]
  have hProfileAdjusted : ∀ᵐ w : Space d ∂volume,
      u (t, w) ≤ A' * wholeSpaceHeatKernelProfile s τ w y := by
    filter_upwards [] with w
    calc
      u (t, w) ≤ A * wholeSpaceHeatKernelProfile s τ w y := huProfile w
      _ ≤ A' * wholeSpaceHeatKernelProfile s τ w y :=
        mul_le_mul_of_nonneg_right hAleA'
          (le_of_lt (wholeSpaceHeatKernelProfile_pos hs.1
            (lt_of_lt_of_le (half_pos hell) hTime.1) w y))
  have hScalar := scalar_boundary_upper_tail hd hs hη hη₁
    (le_trans hlambda.le hLambda) hell
    (show ell ^ (1 / (2 * s)) = ell ^ (1 / (2 * s)) by rfl)
    hRscale hA' hTime hx₀z hx Kt (fun w => u (t, w)) hKtMeas hKtBound
    huMeas (hsection.1) (Filter.Eventually.of_forall huNonneg)
    hsection.2 hProfileAdjusted
  have hχmeas : Measurable χ := by
    dsimp [χ]
    exact (ballCutoff_contDiff z (2 * R) (by positivity)).continuous.measurable
  have hkernelMeas : Measurable (fun w => (K t x w).toReal) := by
    exact ENNReal.measurable_toReal.comp hKtMeas
  have hGInt : IntegrableOn
      (fun w => u (t, w) * (K t x w).toReal) (ball z R)ᶜ volume := by
    simpa only [Kt] using hScalar.1
  have hGNonneg (w : Space d) : 0 ≤ u (t, w) * (K t x w).toReal :=
    mul_nonneg (huNonneg w) ENNReal.toReal_nonneg
  have hFNonneg (w : Space d) :
      0 ≤ (1 - χ w) * u (t, w) * (K t x w).toReal := by
    have hχ := ballCutoff_mem_Icc z (2 * R) (by positivity) w
    exact mul_nonneg (mul_nonneg (by linarith [hχ.1, hχ.2]) (huNonneg w))
      ENNReal.toReal_nonneg
  have hFleG (w : Space d) :
      (1 - χ w) * u (t, w) * (K t x w).toReal ≤
        u (t, w) * (K t x w).toReal := by
    have hχ := ballCutoff_mem_Icc z (2 * R) (by positivity) w
    have hfac : 1 - χ w ≤ 1 := by linarith [hχ.1]
    calc
      (1 - χ w) * u (t, w) * (K t x w).toReal =
          (1 - χ w) * (u (t, w) * (K t x w).toReal) := by ring
      _ ≤ 1 * (u (t, w) * (K t x w).toReal) :=
        mul_le_mul_of_nonneg_right hfac (hGNonneg w)
      _ = _ := by ring
  have hFMeas : Measurable
      (fun w => (1 - χ w) * u (t, w) * (K t x w).toReal) := by
    exact ((measurable_const.sub hχmeas).mul huMeas).mul hkernelMeas
  have hFInt : IntegrableOn
      (fun w => (1 - χ w) * u (t, w) * (K t x w).toReal)
      (ball z R)ᶜ volume := by
    change Integrable
      (fun w => (1 - χ w) * u (t, w) * (K t x w).toReal)
      (volume.restrict (ball z R)ᶜ)
    apply hGInt.integrable.mono' hFMeas.aestronglyMeasurable
    filter_upwards [] with w
    rw [Real.norm_eq_abs, abs_of_nonneg (hFNonneg w)]
    exact hFleG w
  have hFleGAE : ∀ᵐ w ∂(volume : Measure (Space d)).restrict (ball z R)ᶜ,
      (1 - χ w) * u (t, w) * (K t x w).toReal ≤
        u (t, w) * (K t x w).toReal :=
    Filter.Eventually.of_forall hFleG
  have hIntegralLe :
      (∫ w in (ball z R)ᶜ,
        (1 - χ w) * u (t, w) * (K t x w).toReal) ≤
        ∫ w in (ball z R)ᶜ, u (t, w) * (K t x w).toReal :=
    integral_mono_ae hFInt.integrable hGInt.integrable hFleGAE
  have hIntegralNonneg :
      0 ≤ ∫ w in (ball z R)ᶜ,
        (1 - χ w) * u (t, w) * (K t x w).toReal :=
    integral_nonneg_of_ae (Filter.Eventually.of_forall hFNonneg)
  have hSourceLe :
      exteriorCutoffSource K (ball z R) χ u t x ≤
        boundaryUpperTailCoefficient d s Λ η * A' * R ^ (-2 * s) *
          wholeSpaceHeatKernelProfile s ell x₀ y := by
    calc
      _ = ∫ w in (ball z R)ᶜ,
          (1 - χ w) * u (t, w) * (K t x w).toReal := rfl
      _ ≤ ∫ w in (ball z R)ᶜ,
          u (t, w) * (K t x w).toReal := hIntegralLe
      _ ≤ boundaryUpperTailCoefficient d s Λ η * A' * R ^ (-2 * s) *
          wholeSpaceHeatKernelProfile s ell x₀ y := by
        simpa only [Kt] using hScalar.2
  have hCoeff : boundaryUpperTailCoefficient d s Λ η * A' * R ^ (-2 * s) *
        wholeSpaceHeatKernelProfile s ell x₀ y =
      boundaryUpperCutoffSourceCoefficient d s Λ η * A * R ^ (-2 * s) *
        wholeSpaceHeatKernelProfile s ell x₀ y := by
    dsimp [A', Cmass, boundaryUpperCutoffSourceCoefficient]
    ring
  refine ⟨?_, ?_⟩
  · change 0 ≤ ∫ w in (ball z R)ᶜ,
      (1 - χ w) * u (t, w) * (K t x w).toReal
    exact hIntegralNonneg
  · calc
      _ = exteriorCutoffSource K (ball z R) χ u t x := rfl
      _ ≤ boundaryUpperTailCoefficient d s Λ η * A' * R ^ (-2 * s) *
          wholeSpaceHeatKernelProfile s ell x₀ y := hSourceLe
      _ = boundaryUpperCutoffSourceCoefficient d s Λ η * A * R ^ (-2 * s) *
          wholeSpaceHeatKernelProfile s ell x₀ y := hCoeff

private theorem mixedLpNorm_top_top_le_of_actual_bound
    {d : ℕ} (I : Set ℝ) (hI : MeasurableSet I)
    (u : SpaceTime d → ℝ)
    (hu : AEStronglyMeasurable u
      ((volume : Measure (SpaceTime d)).restrict (I ×ˢ Set.univ)))
    (M : ℝ)
    (hbound : ∀ t ∈ I, ∀ x, |u (t, x)| ≤ M) :
    mixedLpNorm ∞ ∞ I Set.univ u ≤ ENNReal.ofReal M := by
  let μI : Measure ℝ := (volume : Measure ℝ).restrict I
  let U : SpaceTime d → ℝ := hu.aemeasurable.mk u
  have hU : Measurable U := hu.aemeasurable.measurable_mk
  have hSlices : ∀ᵐ t ∂μI,
      (fun x : Space d => u (t, x)) =ᵐ[volume]
        (fun x => U (t, x)) := by
    simpa only [μI, Measure.restrict_univ, Filter.EventuallyEq] using
      (ae_slices_of_ae_spacetime_restrict (D := Set.univ)
        hu.aemeasurable.ae_eq_mk)
  have hInnerMeas : Measurable (fun t : ℝ =>
      eLpNorm (fun x : Space d => U (t, x)) ∞
        ((volume : Measure (Space d)).restrict Set.univ)) :=
    measurable_spatial_eLpNorm ∞ Set.univ U hU
  have hInnerBound : ∀ᵐ t ∂μI,
      eLpNorm (fun x : Space d => U (t, x)) ∞
        ((volume : Measure (Space d)).restrict Set.univ) ≤ ENNReal.ofReal M := by
    filter_upwards [hSlices, ae_restrict_mem hI] with t htSlice htI
    have hSectionStrong : AEStronglyMeasurable (fun x : Space d => U (t, x))
        ((volume : Measure (Space d)).restrict Set.univ) :=
      (hU.comp (Measurable.prodMk measurable_const measurable_id)).aestronglyMeasurable
    have hSectionBound : ∀ᵐ x ∂(volume : Measure (Space d)).restrict Set.univ,
        ‖U (t, x)‖ₑ ≤ ENNReal.ofReal M := by
      have hSectionBoundVolume : ∀ᵐ x ∂(volume : Measure (Space d)),
          ‖U (t, x)‖ₑ ≤ ENNReal.ofReal M := by
        filter_upwards [htSlice] with x hx
        rw [Real.eNorm_eq_ofReal_abs, ← hx]
        exact ENNReal.ofReal_le_ofReal (hbound t htI x)
      simpa only [Measure.restrict_univ] using hSectionBoundVolume
    rw [eLpNorm_exponent_top hSectionStrong]
    exact eLpNormEssSup_le_of_ae_eNorm_bound hSectionBound
  have hOuterStrong : AEStronglyMeasurable
      (fun t : ℝ => eLpNorm (fun x : Space d => U (t, x)) ∞
        ((volume : Measure (Space d)).restrict Set.univ)) μI :=
    hInnerMeas.aestronglyMeasurable.restrict
  have hEq := mixedLpNorm_congr_ae ∞ ∞ I Set.univ hu.aemeasurable.ae_eq_mk
  rw [hEq]
  unfold mixedLpNorm
  rw [eLpNorm_exponent_top hOuterStrong]
  apply eLpNormEssSup_le_of_ae_eNorm_bound
  filter_upwards [hInnerBound] with t ht
  simpa only [eNorm_eq_self] using ht

/-- The actual smooth cutoff used in the two boundary steps. On the open cap
`Ω ∩ B(z,R/2)`, the cutoff weak solution has its literal exterior source;
that source and the global cutoff have the stated structural profile bounds. -/
theorem boundaryUpper_smooth_cutoff
    {d : ℕ} {s «λ» Λ ell η A R : ℝ} {K : Kernel d}
    {I : Set ℝ} {Ω : Set (Space d)} {u : SpaceTime d → ℝ}
    (hd : 0 < d) (hs : 0 < s ∧ s < 1)
    (hK : IsEllipticKernel s «λ» Λ K)
    (hlambda : 0 < «λ») (hLambda : «λ» ≤ Λ)
    (hsol : IsWeakSolution s K I Ω u (fun _ => 0))
    (hzero : u =ᵐ[(volume : Measure (SpaceTime d)).restrict
      (I ×ˢ Ωᶜ)] 0)
    (a : ℝ) (hell : 0 < ell) (hη : 0 < η) (hη₁ : η ≤ 1)
    (hA : 0 ≤ A) (hR : R = η * ell ^ (1 / (2 * s)))
    {z x₀ y : Space d} (hx₀z : dist x₀ z ≤ R / 4)
    (hElapsed : ∀ t ∈ I, ell / 2 ≤ t - a ∧ t - a ≤ ell)
    (hSectionMeas : ∀ t ∈ I, Measurable (fun x => u (t, x)))
    (hSectionNonneg : ∀ t ∈ I, ∀ x, 0 ≤ u (t, x))
    (hSectionProfile : ∀ t ∈ I, ∀ x,
      u (t, x) ≤ A * wholeSpaceHeatKernelProfile s (t - a) x y) :
    let D : Set (Space d) := Ω ∩ ball z (R / 2)
    let χ : Space d → ℝ := ballCutoff z (2 * R) (by rw [hR]; positivity)
    let w : SpaceTime d → ℝ := fun p => χ p.2 * u p
    let F : SpaceTime d → ℝ := fun p =>
      exteriorCutoffSource K (ball z R) χ u p.1 p.2
    0 < R ∧
      IsWeakSolution s K I D w F ∧
      w =ᵐ[(volume : Measure (SpaceTime d)).restrict (I ×ˢ Ωᶜ)] 0 ∧
      (∀ t ∈ I, ∀ x ∈ D, 0 ≤ F (t, x) ∧
        F (t, x) ≤ boundaryUpperCutoffSourceCoefficient d s Λ η * A *
          R ^ (-2 * s) * wholeSpaceHeatKernelProfile s ell x₀ y) ∧
      (∀ t ∈ I, ∀ x,
        |w (t, x)| ≤ boundaryUpperProfileDonorCoefficient d s * A *
          wholeSpaceHeatKernelProfile s ell x₀ y) ∧
      mixedLpNorm ∞ ∞ I Set.univ w ≤
        ENNReal.ofReal (boundaryUpperProfileDonorCoefficient d s * A *
          wholeSpaceHeatKernelProfile s ell x₀ y) := by
  have hLpos : 0 < ell ^ (1 / (2 * s)) := Real.rpow_pos_of_pos hell _
  have hRpos : 0 < R := by
    rw [hR]
    exact mul_pos hη hLpos
  have hRleL : R ≤ ell ^ (1 / (2 * s)) := by
    rw [hR]
    exact mul_le_of_le_one_left hLpos.le hη₁
  let D : Set (Space d) := Ω ∩ ball z (R / 2)
  let χ : Space d → ℝ := ballCutoff z (2 * R) (by positivity)
  let w : SpaceTime d → ℝ := fun p => χ p.2 * u p
  let F : SpaceTime d → ℝ := fun p =>
    exteriorCutoffSource K (ball z R) χ u p.1 p.2
  have hIfin : (volume : Measure ℝ) I < ∞ := by
    have hIrange : I ⊆ Ioo (a + ell / 2 - 1) (a + ell + 1) := by
      intro t ht
      have ht' := hElapsed t ht
      constructor <;> linarith
    calc
      (volume : Measure ℝ) I ≤ (volume : Measure ℝ)
          (Ioo (a + ell / 2 - 1) (a + ell + 1)) := measure_mono hIrange
      _ < ∞ := measure_Ioo_lt_top
  let Cmass := boundaryUpperProfileMassCoefficient d s
  let A' := A * Cmass
  have hCmassOne : 1 ≤ Cmass := by
    dsimp [Cmass, boundaryUpperProfileMassCoefficient]
    exact le_max_left _ _
  have hA' : 0 ≤ A' := mul_nonneg hA (le_trans zero_le_one hCmassOne)
  have hTailPoint (t : ℝ) (ht : t ∈ I) :
      tail s R z u t ≤ ENNReal.ofReal (A' * R ^ (-(d : ℝ))) := by
    have ht' := hElapsed t ht
    have hsection := boundaryUpper_profile_section_integrable_mass hd hs.1
      (lt_of_lt_of_le (half_pos hell) ht'.1) hA y
      (fun x => u (t, x)) (hSectionMeas t ht) (hSectionNonneg t ht)
      (hSectionProfile t ht)
    exact boundaryUpper_tail_le_of_section_mass hs.1 hRpos z u t
      hsection.1 (hSectionNonneg t ht) hsection.2
  have hTailAE : ∀ᵐ t ∂(volume : Measure ℝ).restrict I,
      tail s R z u t ≤ ENNReal.ofReal (A' * R ^ (-(d : ℝ))) := by
    filter_upwards [ae_restrict_mem hsol.1.measurableSet] with t ht
    exact hTailPoint t ht
  have hTailSup :=
    MathLeanDirichletHeatKernelBounds.Internal.Interior.ordinaryTailTimeNorm_top_le_of_ae_bound
      I s R z u hsol.2.2.2.1 (A' * R ^ (-(d : ℝ)))
      (by positivity) hTailAE
  have htail : eLpNorm (fun t => tail s R z u t) ∞
      ((volume : Measure ℝ).restrict I) < ∞ := by
    exact hTailSup.trans_lt ENNReal.ofReal_lt_top
  have h2R : 0 < 2 * R := by positivity
  have hcutoffTailRadius : (2 * R) / 2 = R := by ring
  have htailCutoff : eLpNorm (fun t => tail s ((2 * R) / 2) z u t) ∞
      ((volume : Measure ℝ).restrict I) < ∞ := by
    simpa only [hcutoffTailRadius] using htail
  have hDopen : IsOpen D := hsol.2.1.inter isOpen_ball
  have hDD₀ : D ⊆ Ω := Set.inter_subset_left
  have hDball : D ⊆ ball z ((2 * R) / 4) := by
    intro x hx
    simpa only [show (2 * R) / 4 = R / 2 by ring] using hx.2
  have hweakRaw := IsWeakSolution.exteriorCutoff_subdomain hd hs.1 hK
    hlambda hLambda (∞ : ℝ≥0∞) (by simp) I hIfin Ω u (fun _ => 0)
    hsol z (2 * R) h2R D hDopen hDD₀ hDball htailCutoff
  have hweak : IsWeakSolution s K I D w F := by
    simpa [D, χ, w, F, zero_add, hcutoffTailRadius] using hweakRaw
  have hzeroW : w =ᵐ[(volume : Measure (SpaceTime d)).restrict
      (I ×ˢ Ωᶜ)] 0 := by
    filter_upwards [hzero] with p hp
    change u p = 0 at hp
    change χ p.2 * u p = 0
    rw [hp, mul_zero]
  have hSourceBound : ∀ t ∈ I, ∀ x ∈ D,
      0 ≤ F (t, x) ∧ F (t, x) ≤
        boundaryUpperCutoffSourceCoefficient d s Λ η * A * R ^ (-2 * s) *
          wholeSpaceHeatKernelProfile s ell x₀ y := by
    intro t ht x hx
    exact boundaryUpper_exterior_source_nonneg_le hd hs hK hlambda hLambda
      hell hη hη₁ hA hRpos hR (hElapsed t ht) hx₀z hx.2
      (hSectionMeas t ht) (hSectionNonneg t ht) (hSectionProfile t ht)
  have hGlobal : ∀ t ∈ I, ∀ x,
      |w (t, x)| ≤ boundaryUpperProfileDonorCoefficient d s * A *
        wholeSpaceHeatKernelProfile s ell x₀ y := by
    intro t ht x
    have hElapsed' := hElapsed t ht
    have hχrange := ballCutoff_mem_Icc z (2 * R) h2R x
    have hProfileNonneg :
        0 ≤ wholeSpaceHeatKernelProfile s ell x₀ y :=
      le_of_lt (wholeSpaceHeatKernelProfile_pos hs.1 hell x₀ y)
    have hboundNonneg : 0 ≤ boundaryUpperProfileDonorCoefficient d s * A *
        wholeSpaceHeatKernelProfile s ell x₀ y := by
      dsimp [boundaryUpperProfileDonorCoefficient]
      positivity
    by_cases hχ : χ x = 0
    · simp [w, hχ, hboundNonneg]
    · have hsupp : x ∈ Function.support χ := hχ
      rw [ballCutoff_support] at hsupp
      have hdist : dist z x < 3 * (2 * R) / 4 := by
        rw [dist_comm z x]
        exact Metric.mem_ball.mp hsupp
      have hmove : dist x₀ x ≤ 2 * ell ^ (1 / (2 * s)) := by
        have htri := dist_triangle x₀ z x
        calc
          dist x₀ x ≤ dist x₀ z + dist z x := htri
          _ ≤ R / 4 + 3 * (2 * R) / 4 := by
            exact add_le_add hx₀z hdist.le
          _ ≤ 2 * ell ^ (1 / (2 * s)) := by nlinarith [hRleL]
      have hDonor := wholeSpace_heat_kernel_profile_boundary_donor_upper
        hs.1 hell hElapsed' (y := y) hmove
      have hu0 := hSectionNonneg t ht x
      have huP := hSectionProfile t ht x
      have hχ0 : 0 ≤ χ x := hχrange.1
      have hχ1 : χ x ≤ 1 := hχrange.2
      have hsource : 0 ≤ χ x * u (t, x) := mul_nonneg hχ0 hu0
      change |χ x * u (t, x)| ≤ _
      rw [abs_of_nonneg hsource]
      calc
        χ x * u (t, x) ≤ u (t, x) := by
          calc
            χ x * u (t, x) ≤ 1 * u (t, x) :=
              mul_le_mul_of_nonneg_right hχ1 hu0
            _ = _ := by ring
        _ ≤ A * wholeSpaceHeatKernelProfile s (t - a) x y := huP
        _ ≤ A * (boundaryUpperProfileDonorCoefficient d s *
            wholeSpaceHeatKernelProfile s ell x₀ y) :=
          mul_le_mul_of_nonneg_left hDonor hA
        _ = boundaryUpperProfileDonorCoefficient d s * A *
            wholeSpaceHeatKernelProfile s ell x₀ y := by ring
  have hχJoint : Measurable (fun p : SpaceTime d => χ p.2) := by
    exact (ballCutoff_contDiff z (2 * R) h2R).continuous.measurable.comp
      measurable_snd
  have hwStrong : AEStronglyMeasurable w
      ((volume : Measure (SpaceTime d)).restrict (I ×ˢ Set.univ)) := by
    exact hχJoint.aestronglyMeasurable.mul hsol.2.2.2.1
  have hGlobalMixed := mixedLpNorm_top_top_le_of_actual_bound
    I hsol.1.measurableSet w hwStrong
    (boundaryUpperProfileDonorCoefficient d s * A *
      wholeSpaceHeatKernelProfile s ell x₀ y)
    hGlobal
  refine ⟨hRpos, hweak, hzeroW, hSourceBound, hGlobal, hGlobalMixed⟩

end MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

end
