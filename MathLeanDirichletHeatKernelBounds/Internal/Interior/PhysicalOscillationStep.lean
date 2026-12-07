/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Interior.UnitOscillationStep
import MathLeanDirichletHeatKernelBounds.Internal.Interior.AffineTailAE
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.KernelScaling
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.ParabolicChangeOfVariables
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.WeakSolutionTransport
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Physical-coordinate transport of the conditional normalized oscillation
step. The two signed negative-tail bounds remain inputs. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open MeasureTheory Set
open MathLeanDirichletHeatKernelBounds.Internal
open MathLeanDirichletHeatKernelBounds.Internal.Variational
open scoped ENNReal Topology

private theorem timeAffine_preimage_scaled_interval
    (t₀ R s a : ℝ) (hR : 0 < R) :
    timeAffine t₀ R s hR ⁻¹' Ioo (t₀ - a * R ^ (2 * s)) t₀ =
      Ioo (-a) 0 := by
  rw [timeAffine_preimage_Ioo]
  have hRpow : 0 < R ^ (2 * s) := Real.rpow_pos_of_pos hR _
  have hleft :
      (timeAffine t₀ R s hR).symm (t₀ - a * R ^ (2 * s)) = -a := by
    rw [timeAffine_symm_apply]
    field_simp [hRpow.ne']
    ring
  have hright : (timeAffine t₀ R s hR).symm t₀ = 0 := by
    simp [timeAffine_symm_apply]
  rw [hleft, hright]

private theorem affine_tail_bound_of_measurable_transform
    {d : ℕ} (hd : 0 < d) {s : ℝ} (hs0 : 0 < s) (p : ℝ≥0∞)
    (t₀ : ℝ) (x₀ : Space d) (R : ℝ) (hR : 0 < R) (O : Space d ≃ₗᵢ[ℝ] Space d)
    {I Iunit : Set ℝ} (hI : MeasurableSet I) (hIpre : timeAffine t₀ R s hR ⁻¹' I = Iunit)
    (u : SpaceTime d → ℝ)
    (hu : AEStronglyMeasurable u (volume.restrict (I ×ˢ univ)))
    (f : ℝ → ℝ) (hf : Measurable f) {c : ℝ≥0∞}
    (hbound : ∀ᵐ t ∂volume.restrict I, tail s R x₀ (fun z => f (u z)) t ≤ c) :
    ∀ᵐ t ∂volume.restrict Iunit,
      tail s 1 (0 : Space d) (fun z => f (u (spacetimeAffine t₀ x₀ R s hR O z))) t ≤ c := by
  have hEq := hu.ae_eq_mk.fun_comp f
  have hAffine := tailTimeNorm_spacetimeAffine_of_ae_eq_measurable
    hd hs0 p I hI (fun z => f (u z)) (fun z => f (hu.mk u z)) hEq
    (hf.comp hu.measurable_mk) t₀ x₀ R hR O (0 : Space d) 1 (by norm_num)
  have hPoint := hAffine.1
  have hPull := timeAffine_ae_pull t₀ R s hR I hbound
  rw [hIpre] at hPoint hPull
  have hcenter : spatialAffine x₀ R hR O (0 : Space d) = x₀ := by
    simp [spatialAffine_apply]
  filter_upwards [hPoint, hPull] with t ht hb
  have ht' : tail s 1 (0 : Space d) (fun z => f (u (spacetimeAffine t₀ x₀ R s hR O z))) t =
      tail s R x₀ (fun z => f (u z)) (timeAffine t₀ R s hR t) := by
    simpa only [mul_one, hcenter] using ht
  exact ht'.le.trans hb

/-- Physical parabolic scaling of the actual conditional normalized
oscillation step. The constants precede p and the physical data; the weak
solution supplies the measurable representative used for its tails. -/
theorem publicWeak_physical_normalized_oscillation_step_exists
    {d : ℕ} (hd : 0 < d) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (lambda Lambda : ℝ) (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda) :
    ∃ delta eta : ℝ,
      0 < delta ∧ delta < 1 ∧ 0 < eta ∧ eta < 1 ∧
      ∀ p : ℝ≥0∞, 2 ≤ p →
      ∀ t₀ : ℝ, ∀ x₀ : Space d, ∀ R : ℝ, 0 < R →
      ∀ K : Kernel d, IsEllipticKernel s lambda Lambda K →
      ∀ u : SpaceTime d → ℝ,
        IsWeakSolution s K
          (Ioo (t₀ - delta * R ^ (2 * s)) t₀)
          (Metric.ball x₀ (2 * R)) u (fun _ => 0) →
      ∀ m omega : ℝ, 0 < omega →
        (∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict
          (Ioo (t₀ - delta * R ^ (2 * s)) t₀ ×ˢ
            Metric.ball x₀ (2 * R)),
          m ≤ u z ∧ u z ≤ m + omega) →
        tailTimeNorm p
          (Ioo (t₀ - delta * R ^ (2 * s)) t₀) s R x₀ u < ∞ →
        (∀ᵐ t ∂(volume : Measure ℝ).restrict
            (Ioo (t₀ - delta * R ^ (2 * s)) t₀),
          tail s R x₀ (fun z => negativePart (u z - m)) t ≤
            ENNReal.ofReal (eta * (omega / 4))) →
        (∀ᵐ t ∂(volume : Measure ℝ).restrict
            (Ioo (t₀ - delta * R ^ (2 * s)) t₀),
          tail s R x₀ (fun z => negativePart (m + omega - u z)) t ≤
            ENNReal.ofReal (eta * (omega / 4))) →
        ∃ mNew : ℝ, m ≤ mNew ∧ mNew ≤ m + (eta / 4) * omega ∧
          ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict
            (Ioo (t₀ - (delta / 2) * R ^ (2 * s)) t₀ ×ˢ
              Metric.ball x₀ (R / 2)),
            mNew ≤ u z ∧
              u z ≤ mNew + (1 - eta / 4) * omega := by
  obtain ⟨delta, eta, hdeltaPos, hdeltaLt, hetaPos, hetaLt, hUnit⟩ :=
    publicWeak_unit_normalized_oscillation_step_exists
      hd hs0 hs1 lambda Lambda hlambda hLambda
  refine ⟨delta, eta, hdeltaPos, hdeltaLt, hetaPos, hetaLt, ?_⟩
  intro p hp t₀ x₀ R hR K hK u hweak m omega hOmega hRange hTailNorm
    hNegativeTailV hNegativeTailW
  let I : Set ℝ := Ioo (t₀ - delta * R ^ (2 * s)) t₀
  let B : Set (Space d) := Metric.ball x₀ (2 * R)
  let Q : Set (SpaceTime d) := I ×ˢ B
  let Iunit : Set ℝ := Ioo (-delta) 0
  let Bunit : Set (Space d) := Metric.ball (0 : Space d) 2
  let Qunit : Set (SpaceTime d) := Iunit ×ˢ Bunit
  let Iinner : Set ℝ := Ioo (t₀ - (delta / 2) * R ^ (2 * s)) t₀
  let Binner : Set (Space d) := Metric.ball x₀ (R / 2)
  let Qinner : Set (SpaceTime d) := Iinner ×ˢ Binner
  let IinnerUnit : Set ℝ := Ioo (-delta / 2) 0
  let BinnerUnit : Set (Space d) := Metric.ball (0 : Space d) (1 / 2)
  let QinnerUnit : Set (SpaceTime d) := IinnerUnit ×ˢ BinnerUnit
  let O : Space d ≃ₗᵢ[ℝ] Space d := LinearIsometryEquiv.refl ℝ (Space d)
  let T : ℝ ≃ₜ ℝ := timeAffine t₀ R s hR
  let S : Space d ≃ₜ Space d := spatialAffine x₀ R hR O
  let P : SpaceTime d ≃ₜ SpaceTime d := spacetimeAffine t₀ x₀ R s hR O
  let uUnit : SpaceTime d → ℝ := fun z => u (P z)
  have hImeas : MeasurableSet I := by
    dsimp only [I]
    exact measurableSet_Ioo
  have hIpre : T ⁻¹' I = Iunit := by
    change timeAffine t₀ R s hR ⁻¹'
      Ioo (t₀ - delta * R ^ (2 * s)) t₀ = Ioo (-delta) 0
    exact timeAffine_preimage_scaled_interval t₀ R s delta hR
  have hcenter : spatialAffine x₀ R hR O (0 : Space d) = x₀ := by
    simp [spatialAffine_apply]
  have hBpre : S ⁻¹' B = Bunit := by
    change spatialAffine x₀ R hR O ⁻¹'
      Metric.ball x₀ (2 * R) = Metric.ball (0 : Space d) 2
    have h := spatialAffine_preimage_ball x₀ R hR O (0 : Space d) 2
    rw [hcenter, show R * 2 = 2 * R by ring] at h
    exact h
  have hpreProd (J : Set ℝ) (E : Set (Space d)) :
      P ⁻¹' (J ×ˢ E) = (T ⁻¹' J) ×ˢ (S ⁻¹' E) := by
    ext z
    rcases z with ⟨t, x⟩
    rfl
  have hpreQ : P ⁻¹' Q = Qunit := by
    calc
      P ⁻¹' Q = (T ⁻¹' I) ×ˢ (S ⁻¹' B) := hpreProd I B
      _ = Qunit := by rw [hIpre, hBpre]
  have hinnerTimePre : T ⁻¹' Iinner = IinnerUnit := by
    calc
      T ⁻¹' Iinner = Ioo (-(delta / 2)) 0 := by
        change timeAffine t₀ R s hR ⁻¹'
          Ioo (t₀ - (delta / 2) * R ^ (2 * s)) t₀ =
            Ioo (-(delta / 2)) 0
        exact timeAffine_preimage_scaled_interval t₀ R s (delta / 2) hR
      _ = IinnerUnit := by
        change Ioo (-(delta / 2)) 0 = Ioo (-delta / 2) 0
        congr 1
        ring
  have hinnerBallPre : S ⁻¹' Binner = BinnerUnit := by
    change spatialAffine x₀ R hR O ⁻¹'
      Metric.ball x₀ (R / 2) = Metric.ball (0 : Space d) (1 / 2)
    have h := spatialAffine_preimage_ball x₀ R hR O
      (0 : Space d) (1 / 2 : ℝ)
    rw [hcenter, show R * (1 / 2 : ℝ) = R / 2 by ring] at h
    exact h
  have hpreInner : P ⁻¹' Qinner = QinnerUnit := by
    calc
      P ⁻¹' Qinner = (T ⁻¹' Iinner) ×ˢ (S ⁻¹' Binner) :=
        hpreProd Iinner Binner
      _ = QinnerUnit := by rw [hinnerTimePre, hinnerBallPre]
  have hweakMeas : AEStronglyMeasurable u
      ((volume : Measure (SpaceTime d)).restrict
        (I ×ˢ (Set.univ : Set (Space d)))) := hweak.2.2.2.1
  have hrescaled := IsWeakSolution.rescale hd s hs0 K I B u
    (fun _ => 0) hweak t₀ x₀ R 1 hR (by norm_num) O
  have hUnitWeak : IsWeakSolution s (rescaleKernel K s t₀ x₀ R hR O)
      Iunit Bunit uUnit (fun _ => 0) := by
    change IsWeakSolution s (rescaleKernel K s t₀ x₀ R hR O)
      (T ⁻¹' I) (S ⁻¹' B)
      (fun z => (1 : ℝ)⁻¹ * u (P z))
      (fun z => (R ^ (2 * s) / 1) * (fun _ => (0 : ℝ)) (P z)) at hrescaled
    rw [hIpre, hBpre] at hrescaled
    simpa only [uUnit, inv_one, one_mul, div_one, Pi.zero_apply, mul_zero]
      using hrescaled
  have hKunit : IsEllipticKernel s lambda Lambda
      (rescaleKernel K s t₀ x₀ R hR O) :=
    IsEllipticKernel.rescale hK t₀ x₀ R hR O
  have hRangePull := spacetimeAffine_ae_pull t₀ x₀ R s hR O Q hRange
  rw [hpreQ] at hRangePull
  have hUnitRange : ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict Qunit,
      m ≤ uUnit z ∧ uUnit z ≤ m + omega := by
    filter_upwards [hRangePull] with z hz
    simpa only [uUnit, P] using hz
  have hTailAffine := tailTimeNorm_spacetimeAffine_of_ae_eq_measurable
    hd hs0 p I hImeas u (hweakMeas.mk u)
    hweakMeas.ae_eq_mk hweakMeas.measurable_mk
    t₀ x₀ R hR O (0 : Space d) (1 : ℝ) (by norm_num)
  have hUnitTailNorm : tailTimeNorm p Iunit s 1 (0 : Space d) uUnit < ∞ := by
    rw [← hIpre]
    change tailTimeNorm p (timeAffine t₀ R s hR ⁻¹' I)
      s 1 (0 : Space d) (fun z => u (spacetimeAffine t₀ x₀ R s hR O z)) < ∞
    rw [hTailAffine.2]
    apply ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    simpa only [mul_one, hcenter] using hTailNorm
  have hUnitNegativeTailV := affine_tail_bound_of_measurable_transform
    hd hs0 p t₀ x₀ R hR O hImeas hIpre u hweakMeas
    (fun y => negativePart (y - m))
    ((measurable_id.sub measurable_const).neg.max measurable_const) hNegativeTailV
  have hUnitNegativeTailW := affine_tail_bound_of_measurable_transform
    hd hs0 p t₀ x₀ R hR O hImeas hIpre u hweakMeas
    (fun y => negativePart (m + omega - y))
    ((measurable_const.sub measurable_id).neg.max measurable_const) hNegativeTailW
  obtain ⟨mNew, hmNewLower, hmNewUpper, hUnitConclusion⟩ :=
    hUnit p hp (rescaleKernel K s t₀ x₀ R hR O) hKunit uUnit hUnitWeak
      m omega hOmega hUnitRange hUnitTailNorm
      hUnitNegativeTailV hUnitNegativeTailW
  have hUnitConclusionPre :
      ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict (P ⁻¹' Qinner),
        mNew ≤ uUnit z ∧
          uUnit z ≤ mNew + (1 - eta / 4) * omega := by
    simpa only [hpreInner] using hUnitConclusion
  have hpush := spacetimeAffine_ae_push t₀ x₀ R s hR O Qinner
    hUnitConclusionPre
  refine ⟨mNew, hmNewLower, hmNewUpper, ?_⟩
  filter_upwards [hpush] with z hz
  change mNew ≤ u (P (P.symm z)) ∧
    u (P (P.symm z)) ≤ mNew + (1 - eta / 4) * omega at hz
  rw [P.apply_symm_apply] at hz
  exact hz

end MathLeanDirichletHeatKernelBounds.Internal.Interior
