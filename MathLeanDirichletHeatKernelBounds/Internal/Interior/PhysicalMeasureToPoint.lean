/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Interior.FiniteLpMeasureToPoint
import MathLeanDirichletHeatKernelBounds.Internal.Interior.AffineTailAE
import MathLeanDirichletHeatKernelBounds.Internal.Interior.AffineLowSetMeasure
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.KernelScaling
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.ParabolicChangeOfVariables
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.WeakSolutionTransport
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.MeasureBasics
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

/-! Physical-coordinate finite extended-tail small-measure-to-point adapter. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open MeasureTheory Set
open MathLeanDirichletHeatKernelBounds.Internal
open MathLeanDirichletHeatKernelBounds.Internal.Variational
open scoped ENNReal

private theorem timeAffine_preimage_delta_interval
    (t₀ R s delta : ℝ) (hR : 0 < R) :
    timeAffine t₀ R s hR ⁻¹' Ioo (t₀ - delta * R ^ (2 * s)) t₀ =
      Ioo (-delta) 0 := by
  rw [timeAffine_preimage_Ioo]
  have hRpow : 0 < R ^ (2 * s) := Real.rpow_pos_of_pos hR _
  have hleft :
      (timeAffine t₀ R s hR).symm (t₀ - delta * R ^ (2 * s)) = -delta := by
    rw [timeAffine_symm_apply]
    field_simp [hRpow.ne']; ring
  have hright : (timeAffine t₀ R s hR).symm t₀ = 0 := by
    simp [timeAffine_symm_apply]
  rw [hleft, hright]

/-- The actual weak solution on a physical cylinder satisfies the same
small-measure-to-point conclusion after exact parabolic normalization. The
constants depend only on the equation data and are chosen before p and all
physical solution data. -/
theorem publicWeak_physical_finiteLp_tail_measure_to_point_exists
    {d : ℕ} (hd : 0 < d) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (lambda Lambda : ℝ) (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda) :
    ∃ nu c : ℝ, 0 < nu ∧ nu < 1 ∧ 0 < c ∧ c < 1 ∧ 1 < 1 / nu ∧
      ∀ p : ℝ≥0∞, 2 ≤ p →
      ∀ delta : ℝ, 0 < delta → delta ≤ 1 →
      ∀ t₀ : ℝ, ∀ x₀ : Space d, ∀ R : ℝ, 0 < R →
      ∀ (K : Kernel d), IsEllipticKernel s lambda Lambda K →
      ∀ u : SpaceTime d → ℝ,
        IsWeakSolution s K
          (Ioo (t₀ - delta * R ^ (2 * s)) t₀)
          (Metric.ball x₀ R) u (fun _ => 0) →
        tailTimeNorm p
          (Ioo (t₀ - delta * R ^ (2 * s)) t₀) s (R / 2) x₀ u < ∞ →
        (∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict
          (Ioo (t₀ - delta * R ^ (2 * s)) t₀ ×ˢ Metric.ball x₀ R),
          0 ≤ u z) →
        ∀ M : ℝ, 0 < M →
        (∀ᵐ t ∂(volume : Measure ℝ).restrict
            (Ioo (t₀ - delta * R ^ (2 * s)) t₀),
          tail s (R / 2) x₀ (fun z => negativePart (u z)) t ≤
            ENNReal.ofReal M) →
        (((volume : Measure (SpaceTime d)).restrict
          (Ioo (t₀ - delta * R ^ (2 * s)) t₀ ×ˢ Metric.ball x₀ R))
            {z | u z < M}).toReal /
            (delta * R ^ ((d : ℝ) + 2 * s)) ≤ c * delta ^ (1 / nu) →
        ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict
          (Ioo (t₀ - delta * (R / 2) ^ (2 * s)) t₀ ×ˢ
            Metric.ball x₀ (R / 2)),
          M / 2 ≤ u z := by
  obtain ⟨nu, c, hnu, hnu1, hc, hc1, hExponent, hUnit⟩ :=
    publicWeak_finiteLp_tail_unit_measure_to_point_exists hd hs0 hs1
      lambda Lambda hlambda hLambda
  refine ⟨nu, c, hnu, hnu1, hc, hc1, hExponent, ?_⟩
  intro p hp delta hdelta hdelta1 t₀ x₀ R hR K hK u hweak htail hnonneg
    M hM htailMinus hInitial
  let I : Set ℝ := Ioo (t₀ - delta * R ^ (2 * s)) t₀
  let B : Set (Space d) := Metric.ball x₀ R
  let Q : Set (SpaceTime d) := I ×ˢ B
  let Iunit : Set ℝ := Ioo (-delta) 0
  let Bunit : Set (Space d) := Metric.ball (0 : Space d) 1
  let Qunit : Set (SpaceTime d) := Iunit ×ˢ Bunit
  let IinnerUnit : Set ℝ := Ioo (-delta * (1 / 2 : ℝ) ^ (2 * s)) 0
  let BinnerUnit : Set (Space d) := Metric.ball (0 : Space d) (1 / 2)
  let QinnerUnit : Set (SpaceTime d) := IinnerUnit ×ˢ BinnerUnit
  let Iinner : Set ℝ := Ioo (t₀ - delta * (R / 2) ^ (2 * s)) t₀
  let Binner : Set (Space d) := Metric.ball x₀ (R / 2)
  let Qinner : Set (SpaceTime d) := Iinner ×ˢ Binner
  let O : Space d ≃ₗᵢ[ℝ] Space d := LinearIsometryEquiv.refl ℝ (Space d)
  let T : ℝ ≃ₜ ℝ := timeAffine t₀ R s hR
  let S : Space d ≃ₜ Space d := spatialAffine x₀ R hR O
  let P : SpaceTime d ≃ₜ SpaceTime d := spacetimeAffine t₀ x₀ R s hR O
  let uUnit : SpaceTime d → ℝ := fun z => u (P z)
  let μQ : Measure (SpaceTime d) := (volume : Measure (SpaceTime d)).restrict Q
  let μUnit : Measure (SpaceTime d) :=
    (volume : Measure (SpaceTime d)).restrict Qunit
  have hIpre : T ⁻¹' I = Iunit := timeAffine_preimage_delta_interval t₀ R s delta hR
  have hcenter : spatialAffine x₀ R hR O (0 : Space d) = x₀ := by simp [spatialAffine_apply]
  have hBpre : S ⁻¹' B = Bunit := by
    simpa only [hcenter, mul_one] using spatialAffine_preimage_ball x₀ R hR O (0 : Space d) 1
  have hpreProd (J : Set ℝ) (E : Set (Space d)) :
      P ⁻¹' (J ×ˢ E) = (T ⁻¹' J) ×ˢ (S ⁻¹' E) := by
    ext z
    rcases z with ⟨t, x⟩
    rfl
  have hpreDomain : P ⁻¹' Q = Qunit := by
    calc
      P ⁻¹' Q = (T ⁻¹' I) ×ˢ (S ⁻¹' B) := hpreProd I B
      _ = Qunit := by rw [hIpre, hBpre]
  have hImeas : MeasurableSet I := measurableSet_Ioo
  have hQmeas : MeasurableSet Q := hImeas.prod Metric.isOpen_ball.measurableSet
  have hweakMeas : AEStronglyMeasurable u (volume.restrict (I ×ˢ univ)) := hweak.2.2.2.1
  have huQ : AEStronglyMeasurable u μQ := hweakMeas.mono_measure
    (Measure.restrict_mono (prod_mono_right (subset_univ B)) le_rfl)
  have hlowScale := spacetimeAffine_lowSet_measure Q hQmeas u huQ M t₀ x₀ R s hR O
  rw [hpreDomain] at hlowScale
  have hlowFormula : μUnit {z | uUnit z < M} =
      ENNReal.ofReal ((R ^ ((d : ℝ) + 2 * s))⁻¹) * μQ {z | u z < M} := hlowScale
  have hInitialUnit :
      (μUnit {z | uUnit z < M}).toReal / delta ≤ c * delta ^ (1 / nu) := by
    have hRpow : 0 < R ^ ((d : ℝ) + 2 * s) := Real.rpow_pos_of_pos hR _
    rw [hlowFormula, ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_nonneg.mpr hRpow.le)]
    calc
      _ = (μQ {z | u z < M}).toReal / (delta * R ^ ((d : ℝ) + 2 * s)) := by
        field_simp [hdelta.ne', hRpow.ne']
      _ ≤ _ := hInitial
  have hrescaled := IsWeakSolution.rescale hd s hs0 K I B u
    (fun _ => 0) hweak t₀ x₀ R 1 hR (by norm_num) O
  have hunitWeak : IsWeakSolution s (rescaleKernel K s t₀ x₀ R hR O)
      Iunit Bunit uUnit (fun _ => 0) := by
    change IsWeakSolution s (rescaleKernel K s t₀ x₀ R hR O)
      (T ⁻¹' I) (S ⁻¹' B)
      (fun z => (1 : ℝ)⁻¹ * u (P z))
      (fun z => (R ^ (2 * s) / 1) * (fun _ => (0 : ℝ)) (P z)) at hrescaled
    rw [hIpre, hBpre] at hrescaled
    simpa only [uUnit, inv_one, one_mul, div_one, Pi.zero_apply, mul_zero] using hrescaled
  have hKunit : IsEllipticKernel s lambda Lambda
      (rescaleKernel K s t₀ x₀ R hR O) :=
    IsEllipticKernel.rescale hK t₀ x₀ R hR O
  have hnonnegUnit : ∀ᵐ z ∂μUnit, 0 ≤ uUnit z := by
    have hpull := spacetimeAffine_ae_pull t₀ x₀ R s hR O Q hnonneg
    rw [hpreDomain] at hpull
    filter_upwards [hpull] with z hz
    simpa only [uUnit, P] using hz
  have hhalf : R * (1 / 2 : ℝ) = R / 2 := by ring
  have htailAffine := tailTimeNorm_spacetimeAffine_of_ae_eq_measurable
    hd hs0 p I hImeas u (hweakMeas.mk u) hweakMeas.ae_eq_mk
    hweakMeas.measurable_mk t₀ x₀ R hR O (0 : Space d) (1 / 2 : ℝ) (by norm_num)
  have hunitTail : tailTimeNorm p Iunit s (1 / 2 : ℝ) (0 : Space d) uUnit < ∞ := by
    rw [← hIpre]
    change tailTimeNorm p (timeAffine t₀ R s hR ⁻¹' I) s
      (1 / 2 : ℝ) (0 : Space d) (fun z => u (P z)) < ∞
    rw [htailAffine.2]
    apply ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    simpa only [hhalf, hcenter] using htail
  let uNeg : SpaceTime d → ℝ := fun z => negativePart (u z)
  let vNeg : SpaceTime d → ℝ := fun z => negativePart ((hweakMeas.mk u) z)
  have huNeg : uNeg =ᵐ[(volume : Measure (SpaceTime d)).restrict
      (I ×ˢ (Set.univ : Set (Space d)))] vNeg := by
    filter_upwards [hweakMeas.ae_eq_mk] with z hz
    simp only [uNeg, vNeg, hz]
  have hvNeg : Measurable vNeg := by
    simpa only [vNeg, negativePart, Pi.neg_apply] using
      (hweakMeas.measurable_mk.neg.max measurable_const)
  have hnegAffine := tailTimeNorm_spacetimeAffine_of_ae_eq_measurable
    hd hs0 p I hImeas uNeg vNeg huNeg hvNeg
    t₀ x₀ R hR O (0 : Space d) (1 / 2 : ℝ) (by norm_num)
  have htailMinusUnit : ∀ᵐ t ∂(volume : Measure ℝ).restrict Iunit,
      tail s (1 / 2 : ℝ) (0 : Space d)
          (fun z => negativePart (uUnit z)) t ≤ ENNReal.ofReal M := by
    have hpoint := hnegAffine.1
    rw [hIpre] at hpoint
    have hboundPull := timeAffine_ae_pull t₀ R s hR I htailMinus
    rw [hIpre] at hboundPull
    filter_upwards [hpoint, hboundPull] with t hscaled hbound
    have hscaled' :
        tail s (1 / 2 : ℝ) (0 : Space d)
            (fun z => negativePart (uUnit z)) t =
          tail s (R / 2) x₀ uNeg (T t) := by
      simpa only [uNeg, uUnit, P, T, hhalf, hcenter] using hscaled
    rw [hscaled']
    exact hbound
  have hInitialUnit' :
      (((volume : Measure (SpaceTime d)).restrict
        (Iunit ×ˢ Bunit)) {z | uUnit z < M}).toReal / delta ≤
          c * delta ^ (1 / nu) := by
    simpa only [μUnit, Qunit] using hInitialUnit
  have hunitConclusion := hUnit p hp delta hdelta hdelta1
    (rescaleKernel K s t₀ x₀ R hR O) hKunit uUnit hunitWeak hunitTail
    hnonnegUnit M hM htailMinusUnit hInitialUnit'
  have hhalfPow : (R / 2) ^ (2 * s) = R ^ (2 * s) * (1 / 2 : ℝ) ^ (2 * s) := by
    rw [← hhalf, Real.mul_rpow hR.le (by norm_num)]
  have hinnerTimePre : T ⁻¹' Iinner = IinnerUnit := by
    dsimp only [Iinner]
    rw [hhalfPow]
    simpa only [T, IinnerUnit, mul_assoc, mul_left_comm, mul_comm, neg_mul] using
      timeAffine_preimage_delta_interval t₀ R s (delta * (1 / 2 : ℝ) ^ (2 * s)) hR
  have hinnerBallPre : S ⁻¹' Binner = BinnerUnit := by
    simpa only [hcenter, hhalf] using
      spatialAffine_preimage_ball x₀ R hR O (0 : Space d) (1 / 2 : ℝ)
  have hpreInner : P ⁻¹' Qinner = QinnerUnit := by
    calc
      P ⁻¹' Qinner = (T ⁻¹' Iinner) ×ˢ (S ⁻¹' Binner) :=
        hpreProd Iinner Binner
      _ = QinnerUnit := by rw [hinnerTimePre, hinnerBallPre]
  have hunitConclusionPre :
      ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict (P ⁻¹' Qinner),
        M / 2 ≤ uUnit z := by
    simpa only [hpreInner] using hunitConclusion
  have hpush := spacetimeAffine_ae_push t₀ x₀ R s hR O Qinner
    hunitConclusionPre
  filter_upwards [hpush] with z hz
  change M / 2 ≤ u (P (P.symm z)) at hz
  rw [P.apply_symm_apply] at hz
  exact hz

end MathLeanDirichletHeatKernelBounds.Internal.Interior
