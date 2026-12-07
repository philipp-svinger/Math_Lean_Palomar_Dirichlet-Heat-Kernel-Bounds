/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Interior.UnitWeakHarnack
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.KernelScaling
import MathLeanDirichletHeatKernelBounds.Internal.Interior.PhysicalHarnackAffine
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.WeakSolutionTransport
import MathLeanDirichletHeatKernelBounds.Internal.Interior.AffineTailAE
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Actual physical-radius rescaling of the checked unit weak Harnack estimate.
-/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open MeasureTheory Set Metric
open MathLeanDirichletHeatKernelBounds.Internal
open MathLeanDirichletHeatKernelBounds.Internal.Variational
open scoped ENNReal

/-- Physical weak Harnack on centered cylinders. The constant is selected from
only the structural data and the three fixed radii, before the physical center,
radius, kernel, solution, and extended tail data. -/
theorem publicWeak_physical_weak_harnack_exists
    {d : ℕ} (hd : 0 < d) {s lambda Lambda : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1)
    (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda)
    (thetaPast thetaInner thetaOuter : ℝ)
    (hPast0 : 0 < thetaPast) (hPast1 : thetaPast < 1)
    (hInner0 : 0 < thetaInner) (hInnerOuter : thetaInner < thetaOuter)
    (hOuter1 : thetaOuter < 1) :
    ∃ C : ℝ, 0 < C ∧
      ∀ t₀ : ℝ, ∀ x₀ : Space d, ∀ R : ℝ, 0 < R →
      ∀ K : Kernel d, IsEllipticKernel s lambda Lambda K →
      ∀ u : SpaceTime d → ℝ,
        IsWeakSolution s K
          (Ioo (t₀ - R ^ (2 * s)) (t₀ + R ^ (2 * s)))
          (ball x₀ (16 * R / 7)) u (fun _ => 0) →
        ∀ pTail : ℝ≥0∞, 2 ≤ pTail →
        tailTimeNorm pTail (Ioo (t₀ - R ^ (2 * s)) (t₀ + R ^ (2 * s)))
          s (8 * R / 7) x₀ u < ∞ →
        (∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict
          (Ioo (t₀ - R ^ (2 * s)) (t₀ + R ^ (2 * s)) ×ˢ
            (Set.univ : Set (Space d))), 0 ≤ u z) →
        let Qpast : Set (SpaceTime d) :=
          Ioo
            (t₀ + R ^ (2 * s) * (-1 / 2 - thetaPast / 2))
            (t₀ + R ^ (2 * s) * (-1 / 2 + thetaPast / 2)) ×ˢ
            ball x₀ (R * thetaPast / 2)
        let Qfuture : Set (SpaceTime d) :=
          Ioo
            (t₀ + R ^ (2 * s) * (1 / 2 - thetaInner / 2))
            (t₀ + R ^ (2 * s) * (1 / 2 + thetaInner / 2)) ×ˢ
            ball x₀ (R * thetaInner / 2)
        eLpNorm u (ENNReal.ofReal (1 / 2))
            ((volume : Measure (SpaceTime d)).restrict Qpast) < ∞ ∧
        ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict Qfuture,
          eLpNorm u (ENNReal.ofReal (1 / 2))
              ((volume : Measure (SpaceTime d)).restrict Qpast) ≤
            ENNReal.ofReal
              (C * R ^ (2 * ((d : ℝ) + 2 * s)) * u z) := by
  obtain ⟨q, Cunit, hqEq, _hq0, _hq1, hCunit, hUnitHarnack⟩ :=
    publicWeak_unit_weak_harnack_at_radii_exists hd hs0 hs1 hlambda hLambda
      thetaPast thetaInner thetaOuter hPast0 hPast1 hInner0 hInnerOuter hOuter1
  refine ⟨Cunit, hCunit, ?_⟩
  intro t₀ x₀ R hR K hK u hweak pTail hpTail htail hnonneg
  dsimp only
  let Rpow : ℝ := R ^ (2 * s)
  let I : Set ℝ := Ioo (t₀ - Rpow) (t₀ + Rpow)
  let B : Set (Space d) := ball x₀ (16 * R / 7)
  let Iunit : Set ℝ := Ioo (-1 : ℝ) 1
  let Bunit : Set (Space d) := ball (0 : Space d) (16 / 7)
  let IpastUnit : Set ℝ := Ioo (-1 / 2 - thetaPast / 2) (-1 / 2 + thetaPast / 2)
  let BpastUnit : Set (Space d) := ball (0 : Space d) (thetaPast / 2)
  let IfutureUnit : Set ℝ := Ioo (1 / 2 - thetaInner / 2) (1 / 2 + thetaInner / 2)
  let BfutureUnit : Set (Space d) := ball (0 : Space d) (thetaInner / 2)
  let QpastUnit : Set (SpaceTime d) := IpastUnit ×ˢ BpastUnit
  let QfutureUnit : Set (SpaceTime d) := IfutureUnit ×ˢ BfutureUnit
  let IpastPhysical : Set ℝ :=
    Ioo (t₀ + Rpow * (-1 / 2 - thetaPast / 2))
      (t₀ + Rpow * (-1 / 2 + thetaPast / 2))
  let BpastPhysical : Set (Space d) := ball x₀ (R * thetaPast / 2)
  let QpastPhysical : Set (SpaceTime d) := IpastPhysical ×ˢ BpastPhysical
  let IfuturePhysical : Set ℝ :=
    Ioo (t₀ + Rpow * (1 / 2 - thetaInner / 2))
      (t₀ + Rpow * (1 / 2 + thetaInner / 2))
  let BfuturePhysical : Set (Space d) := ball x₀ (R * thetaInner / 2)
  let QfuturePhysical : Set (SpaceTime d) := IfuturePhysical ×ˢ BfuturePhysical
  let O : Space d ≃ₗᵢ[ℝ] Space d := LinearIsometryEquiv.refl ℝ (Space d)
  let T : ℝ ≃ₜ ℝ := timeAffine t₀ R s hR
  let S : Space d ≃ₜ Space d := spatialAffine x₀ R hR O
  let P : SpaceTime d ≃ₜ SpaceTime d := spacetimeAffine t₀ x₀ R s hR O
  let uUnit : SpaceTime d → ℝ := fun z => u (P z)
  let fZero : SpaceTime d → ℝ := fun _ => 0
  let p : ℝ≥0∞ := ENNReal.ofReal (1 / 2)
  have hRpow : 0 < Rpow := Real.rpow_pos_of_pos hR _
  have htimeScaled (a b : ℝ) :
      T ⁻¹' Ioo (t₀ + Rpow * a) (t₀ + Rpow * b) = Ioo a b := by
    have h : T '' Ioo a b = Ioo (t₀ + Rpow * a) (t₀ + Rpow * b) :=
      timeAffine_image_Ioo t₀ R s hR a b
    rw [← h, Set.preimage_image_eq _ T.injective]
  have hIpre : T ⁻¹' I = Iunit := by
    simpa only [I, Iunit, mul_neg, mul_one, sub_eq_add_neg] using htimeScaled (-1) 1
  have hcenter : spatialAffine x₀ R hR O (0 : Space d) = x₀ := by
    simp [O, spatialAffine_apply]
  have hballPre (r : ℝ) :
      S ⁻¹' ball x₀ (R * r) = ball (0 : Space d) r := by
    have h := spatialAffine_preimage_ball x₀ R hR O (0 : Space d) r
    rw [hcenter] at h
    simpa only [S] using h
  have hBpre : S ⁻¹' B = Bunit := by
    have h := hballPre (16 / 7)
    have hradius : R * (16 / 7) = 16 * R / 7 := by ring
    simpa only [B, Bunit, hradius] using h
  have hPastTime : T ⁻¹' IpastPhysical = IpastUnit := by
    simpa only [IpastPhysical, IpastUnit] using
      htimeScaled (-1 / 2 - thetaPast / 2) (-1 / 2 + thetaPast / 2)
  have hPastBall : S ⁻¹' BpastPhysical = BpastUnit := by
    have h := hballPre (thetaPast / 2)
    simpa only [BpastPhysical, BpastUnit, mul_div_assoc] using h
  have hFutureTime : T ⁻¹' IfuturePhysical = IfutureUnit := by
    simpa only [IfuturePhysical, IfutureUnit] using
      htimeScaled (1 / 2 - thetaInner / 2) (1 / 2 + thetaInner / 2)
  have hFutureBall : S ⁻¹' BfuturePhysical = BfutureUnit := by
    have h := hballPre (thetaInner / 2)
    simpa only [BfuturePhysical, BfutureUnit, mul_div_assoc] using h
  have hpreProd (J : Set ℝ) (D : Set (Space d)) :
      P ⁻¹' (J ×ˢ D) = (T ⁻¹' J) ×ˢ (S ⁻¹' D) := by
    ext z
    rcases z with ⟨t, x⟩
    rfl
  have hpreParent : P ⁻¹' (I ×ˢ (Set.univ : Set (Space d))) = Iunit ×ˢ univ := by
    rw [hpreProd, hIpre, preimage_univ]
  have hprePast : P ⁻¹' QpastPhysical = QpastUnit := by
    rw [hpreProd, hPastTime, hPastBall]
  have hpreFuture : P ⁻¹' QfuturePhysical = QfutureUnit := by
    rw [hpreProd, hFutureTime, hFutureBall]
  have hPastLeft : t₀ - Rpow < t₀ + Rpow * (-1 / 2 - thetaPast / 2) := by
    have hc : (-1 : ℝ) < -1 / 2 - thetaPast / 2 := by linarith
    have hm := mul_lt_mul_of_pos_left hc hRpow
    linarith
  have hPastRight : t₀ + Rpow * (-1 / 2 + thetaPast / 2) < t₀ + Rpow := by
    have hc : (-1 / 2 : ℝ) + thetaPast / 2 < 1 := by linarith
    have hm := mul_lt_mul_of_pos_left hc hRpow
    linarith
  have hQpastParent : QpastPhysical ⊆ I ×ˢ (Set.univ : Set (Space d)) := by
    intro z hz
    rcases hz with ⟨⟨htlo, hthi⟩, hx⟩
    refine ⟨⟨?_, ?_⟩, mem_univ _⟩
    · exact hPastLeft.trans htlo
    · exact hthi.trans hPastRight
  have hrescaled := IsWeakSolution.rescale hd s hs0 K I B u fZero hweak
    t₀ x₀ R 1 hR (by norm_num) O
  have hUnitWeak : IsWeakSolution s (rescaleKernel K s t₀ x₀ R hR O)
      Iunit Bunit uUnit (fun _ => 0) := by
    change IsWeakSolution s (rescaleKernel K s t₀ x₀ R hR O)
      (T ⁻¹' I) (S ⁻¹' B)
      (fun z => (1 : ℝ)⁻¹ * u (P z))
      (fun z => (R ^ (2 * s) / 1) * fZero (P z)) at hrescaled
    rw [hIpre, hBpre] at hrescaled
    simpa only [uUnit, fZero, inv_one, one_mul, div_one, Pi.zero_apply, mul_zero]
      using hrescaled
  have hKunit : IsEllipticKernel s lambda Lambda
      (rescaleKernel K s t₀ x₀ R hR O) :=
    IsEllipticKernel.rescale hK t₀ x₀ R hR O
  have humeas : AEStronglyMeasurable u
      ((volume : Measure (SpaceTime d)).restrict
        (I ×ˢ (Set.univ : Set (Space d)))) := hweak.2.2.2.1
  let um : SpaceTime d → ℝ := humeas.mk u
  have hum : Measurable um := humeas.measurable_mk
  have huAe : u =ᵐ[(volume : Measure (SpaceTime d)).restrict
      (I ×ˢ (Set.univ : Set (Space d)))] um := humeas.ae_eq_mk
  have huPast := humeas.mono_measure (Measure.restrict_mono hQpastParent le_rfl)
  have hTailAffine := tailTimeNorm_spacetimeAffine_of_ae_eq_measurable
    hd hs0 pTail I measurableSet_Ioo u um huAe hum t₀ x₀ R hR O
    (0 : Space d) (8 / 7 : ℝ) (by norm_num)
  have htailRadius : R * (8 / 7 : ℝ) = 8 * R / 7 := by ring
  have htailUnitEq : tailTimeNorm pTail Iunit s (8 / 7) (0 : Space d) uUnit =
      ENNReal.ofReal (R ^ (-(2 * s) * invExponent pTail)) *
        tailTimeNorm pTail I s (8 * R / 7) x₀ u := by
    have h := hTailAffine.2
    change tailTimeNorm pTail (T ⁻¹' I) s (8 / 7) (0 : Space d) uUnit = _ at h
    rw [hIpre] at h
    simpa only [htailRadius, hcenter, uUnit] using h
  have htailUnit : tailTimeNorm pTail Iunit s (8 / 7) (0 : Space d) uUnit < ∞ := by
    rw [htailUnitEq]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top htail
  have hnonnegPull := spacetimeAffine_ae_pull t₀ x₀ R s hR O
    (I ×ˢ (Set.univ : Set (Space d))) hnonneg
  rw [hpreParent] at hnonnegPull
  have hnonnegUnit : ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict
      (Iunit ×ˢ (Set.univ : Set (Space d))), 0 ≤ uUnit z := by
    simpa only [uUnit] using hnonnegPull
  have hunitData0 := hUnitHarnack
    (rescaleKernel K s t₀ x₀ R hR O) hKunit uUnit hUnitWeak
    pTail hpTail htailUnit hnonnegUnit
  dsimp only at hunitData0
  rw [hqEq] at hunitData0
  have hunitFinite : eLpNorm uUnit p (volume.restrict QpastUnit) < ∞ := by
    simpa only [p] using hunitData0.1
  have hunitFuture : ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict QfutureUnit,
      eLpNorm uUnit p (volume.restrict QpastUnit) ≤
        ENNReal.ofReal (Cunit * uUnit z) := by
    simpa only [p] using hunitData0.2
  have hQpastMeas : MeasurableSet QpastPhysical := by
    exact measurableSet_Ioo.prod measurableSet_ball
  have hresult := spacetimeAffine_harnack_norm_bound t₀ x₀ (s := s) hR O (B := QfuturePhysical)
    hQpastMeas huPast p Cunit
    (by change eLpNorm uUnit p (volume.restrict (P ⁻¹' QpastPhysical)) < ∞
        rwa [hprePast])
    (by change ∀ᵐ z ∂volume.restrict (P ⁻¹' QfuturePhysical),
          eLpNorm uUnit p (volume.restrict (P ⁻¹' QpastPhysical)) ≤ ENNReal.ofReal (Cunit * uUnit z)
        rwa [hprePast, hpreFuture])
  have hpInv : invExponent p = 2 := by norm_num [p, invExponent]
  rw [hpInv, show ((d : ℝ) + 2 * s) * 2 = 2 * ((d : ℝ) + 2 * s) by ring] at hresult
  simpa only [p, QpastPhysical, IpastPhysical, BpastPhysical,
    QfuturePhysical, IfuturePhysical, BfuturePhysical] using hresult

end MathLeanDirichletHeatKernelBounds.Internal.Interior
