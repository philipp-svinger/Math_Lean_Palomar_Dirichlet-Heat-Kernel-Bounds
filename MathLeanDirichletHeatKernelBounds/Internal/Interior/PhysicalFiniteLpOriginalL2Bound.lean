/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Interior.FiniteLpOriginalL2Bound
import MathLeanDirichletHeatKernelBounds.Internal.Interior.AffineTailAE
import MathLeanDirichletHeatKernelBounds.Internal.Interior.SharpCutoffMixedNorm
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.MixedL2Embedding
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.NormScaling
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.EnergyTailScaling
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.ParabolicChangeOfVariables
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.WeakSolutionTransport
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.CylinderOscillationScaling
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.SpacetimeLpAffine
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.KernelScaling
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Physical-radius transport of the actual finite-p tail, mixed source, and
original spacetime L² estimate on the sixth cylinder. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open MeasureTheory Set
open scoped ENNReal

/-- Physical-radius form of the quantitative actual finite-p ordinary-tail
bound on the sixth cylinder. The structural constant is selected before the
finite-p exponent, domain, kernel, center, radius, solution, and source. -/
theorem publicWeak_physical_finiteLp_tail_sixth_L2_bound
    {d : ℕ} (hd : 0 < d) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hds : 2 * s < (d : ℝ)) (q r qprime rprime : ℝ≥0∞)
    [ENNReal.HolderConjugate q qprime] [ENNReal.HolderConjugate r rprime]
    (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hgap : 2 * s * invExponent q + (d : ℝ) * invExponent r < 2 * s)
    (lambda Lambda : ℝ) (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (p : ℝ≥0∞), (2 : ℝ≥0∞) ≤ p →
        ∀ (Ω : Set (Space d)), IsOpen Ω → ∀ (K : Kernel d),
          IsEllipticKernel s lambda Lambda K →
          ∀ (t₀ : ℝ) (x₀ : Space d) (R : ℝ), 0 < R →
            ∀ (u f : SpaceTime d → ℝ),
              IsWeakSolution s K (backwardInterval s t₀ R)
                (Ω ∩ Metric.ball x₀ R) u f →
              u =ᵐ[volume.restrict
                (backwardInterval s t₀ R ×ˢ (Metric.ball x₀ R \ Ω))] 0 →
              mixedLpNorm q r (backwardInterval s t₀ R)
                (Ω ∩ Metric.ball x₀ R) f < ∞ →
              tailTimeNorm p (backwardInterval s t₀ R) s (R / 2) x₀ u < ∞ →
              eLpNorm u ∞ (volume.restrict
                (centeredCylinder s (Set.univ : Set (Space d)) t₀ x₀ (R / 6))) ≤
                ENNReal.ofReal C *
                  (ENNReal.ofReal (R ^ (-(d : ℝ) / 2 - s)) *
                      eLpNorm u 2 (volume.restrict
                        (backwardInterval s t₀ R ×ˢ Metric.ball x₀ R)) +
                    ENNReal.ofReal (R ^ (-2 * s * invExponent p)) *
                      tailTimeNorm p (backwardInterval s t₀ R) s (R / 2) x₀ u +
                    ENNReal.ofReal (R ^
                      (2 * s - 2 * s * invExponent q -
                        (d : ℝ) * invExponent r)) *
                      mixedLpNorm q r (backwardInterval s t₀ R)
                        (Ω ∩ Metric.ball x₀ R) f) := by
  obtain ⟨C, hC, hCfamily⟩ :=
    publicWeak_finiteLp_tail_unit_sixth_L2_bound hd hs0 hs1 hds
      q r qprime rprime hq hr hgap lambda Lambda hlambda hLambda
  refine ⟨C, hC, ?_⟩
  intro p hp Ω hΩ K hK t₀ x₀ R hR u f hweak hzero hsource htail
  let I : Set ℝ := backwardInterval s t₀ R
  let B : Set (Space d) := Metric.ball x₀ R
  let D : Set (Space d) := Ω ∩ B
  let Iunit : Set ℝ := Ioo (-1) 0
  let Bunit : Set (Space d) := Metric.ball (0 : Space d) 1
  let Qunit : Set (SpaceTime d) :=
    centeredCylinder s (Set.univ : Set (Space d)) 0 0 (1 / 6 : ℝ)
  let Qphysical : Set (SpaceTime d) :=
    centeredCylinder s (Set.univ : Set (Space d)) t₀ x₀ (R / 6)
  let O : Space d ≃ₗᵢ[ℝ] Space d := LinearIsometryEquiv.refl ℝ (Space d)
  let Tmap : ℝ ≃ₜ ℝ := timeAffine t₀ R s hR
  let Smap : Space d ≃ₜ Space d := spatialAffine x₀ R hR O
  let P : SpaceTime d ≃ₜ SpaceTime d := spacetimeAffine t₀ x₀ R s hR O
  let Ωunit : Set (Space d) := Smap ⁻¹' Ω
  let Dunit : Set (Space d) := Ωunit ∩ Bunit
  let uunit : SpaceTime d → ℝ := fun z => 1⁻¹ * u (P z)
  let funit : SpaceTime d → ℝ := fun z => (R ^ (2 * s) / 1) * f (P z)
  have hIpre : Tmap ⁻¹' I = Iunit := by
    simpa [Tmap, I, Iunit] using
      timeAffine_preimage_backwardInterval t₀ R s hR
  have hBpre : Smap ⁻¹' B = Bunit := by
    simpa [Smap, B, Bunit, spatialAffine_apply] using
      (spatialAffine_preimage_ball x₀ R hR O (0 : Space d) 1)
  have hDpre : Smap ⁻¹' D = Dunit := by
    simp only [D, Dunit, Ωunit, preimage_inter, hBpre]
  have hpreProd (J : Set ℝ) (E : Set (Space d)) :
      P ⁻¹' (J ×ˢ E) = (Tmap ⁻¹' J) ×ˢ (Smap ⁻¹' E) := by
    ext z
    rcases z with ⟨t, x⟩
    rfl
  have hpreDomain : P ⁻¹' (I ×ˢ D) = Iunit ×ˢ Dunit := by
    rw [hpreProd, hIpre, hDpre]
  have hpreZero : P ⁻¹' (I ×ˢ (B \ Ω)) = Iunit ×ˢ (Bunit \ Ωunit) := by
    rw [hpreProd, hIpre, preimage_sdiff, hBpre]
  have hΩunit : IsOpen Ωunit := hΩ.preimage Smap.continuous
  have hunitWeakRescaled := IsWeakSolution.rescale hd s hs0 K I D u f hweak
    t₀ x₀ R 1 hR (by norm_num) O
  have hunitWeak : IsWeakSolution s
      (rescaleKernel K s t₀ x₀ R hR O) Iunit Dunit uunit funit := by
    change IsWeakSolution s (rescaleKernel K s t₀ x₀ R hR O)
      (Tmap ⁻¹' I) (Smap ⁻¹' D) uunit funit at hunitWeakRescaled
    rw [hIpre, hDpre] at hunitWeakRescaled
    exact hunitWeakRescaled
  have hKunit : IsEllipticKernel s lambda Lambda
      (rescaleKernel K s t₀ x₀ R hR O) :=
    IsEllipticKernel.rescale hK t₀ x₀ R hR O
  have hzeroUnit : uunit =ᵐ[volume.restrict
      (Iunit ×ˢ (Bunit \ Ωunit))] 0 := by
    have hpull := spacetimeAffine_ae_pull t₀ x₀ R s hR O
      (I ×ˢ (B \ Ω)) hzero
    rw [hpreZero] at hpull
    filter_upwards [hpull] with z hz
    simpa [uunit, P] using hz
  have hImeas : MeasurableSet I := by
    simp [I, backwardInterval]
  have hBmeas : MeasurableSet B := Metric.isOpen_ball.measurableSet
  have hDmeas : MeasurableSet D := hΩ.measurableSet.inter hBmeas
  have hsourceScaleFinal : mixedLpNorm q r Iunit Dunit funit =
      ENNReal.ofReal (R ^ (2 * s - 2 * s * invExponent q - (d : ℝ) * invExponent r)) *
        mixedLpNorm q r I D f := by
    have h := mixedLpNorm_rescaled_forcing_of_aestronglyMeasurable (s := s) q r hImeas hDmeas
      hweak.2.2.2.2.1 t₀ x₀ hR O
    change mixedLpNorm q r (Tmap ⁻¹' I) (Smap ⁻¹' D) _ = _ at h
    rw [hIpre, hDpre] at h
    simpa only [funit, div_one, P] using h
  have hsourceUnit : mixedLpNorm q r Iunit Dunit funit < ∞ := by
    rw [hsourceScaleFinal]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hsource
  have htailScaleFinal : tailTimeNorm p Iunit s (1 / 2 : ℝ) (0 : Space d) uunit =
      ENNReal.ofReal (R ^ (-(2 * s) * invExponent p)) * tailTimeNorm p I s (R / 2) x₀ u := by
    have huMeas := hweak.2.2.2.1
    have h := (tailTimeNorm_spacetimeAffine_of_ae_eq_measurable hd hs0 p I hImeas
      u (huMeas.mk u) huMeas.ae_eq_mk huMeas.measurable_mk t₀ x₀ R hR O
      (0 : Space d) (1 / 2) (by norm_num)).2
    rw [hIpre] at h
    simpa only [uunit, inv_one, one_mul, P, spatialAffine_apply, map_zero, smul_zero, add_zero,
      show R * (1 / 2 : ℝ) = R / 2 by ring] using h
  have htailUnit : tailTimeNorm p Iunit s (1 / 2 : ℝ) (0 : Space d) uunit < ∞ := by
    rw [htailScaleFinal]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top htail
  let A : Set (SpaceTime d) := I ×ˢ B
  have hAmeas : MeasurableSet A := hImeas.prod hBmeas
  have hpreA : P ⁻¹' A = Iunit ×ˢ Bunit := by rw [hpreProd, hIpre, hBpre]
  have hAMeas : AEStronglyMeasurable u (volume.restrict A) :=
    hweak.2.2.2.1.mono_measure (Measure.restrict_mono (prod_mono Subset.rfl (subset_univ B)) le_rfl)
  have hL2ScaleFinal : eLpNorm uunit 2 (volume.restrict (Iunit ×ˢ Bunit)) =
      ENNReal.ofReal (R ^ (-(d : ℝ) / 2 - s)) * eLpNorm u 2 (volume.restrict A) := by
    have h := spacetime_eLpNorm_two_affine t₀ x₀ (s := s) hR O hAmeas hAMeas
    rw [hpreA] at h
    simpa only [uunit, inv_one, one_mul, P] using h
  have hQphysicalMeas : MeasurableSet Qphysical := by
    dsimp [Qphysical, centeredCylinder, backwardInterval]
    exact measurableSet_Ioo.prod
      (MeasurableSet.univ.inter Metric.isOpen_ball.measurableSet)
  have hpreQ : P ⁻¹' Qphysical = Qunit := by
    simpa only [P, Qphysical, Qunit, centeredCylinder, univ_inter,
      show R * (1 / 6 : ℝ) = R / 6 by ring] using
      spacetimeAffine_preimage_centeredCylinder_mul_radius t₀ x₀ R s hR O
        (ρ := 1 / 6) (by norm_num)
  have hunitBound := hCfamily p hp Ωunit hΩunit
    (rescaleKernel K s t₀ x₀ R hR O) hKunit uunit funit
    hunitWeak hzeroUnit hsourceUnit htailUnit
  have hQsub : Qphysical ⊆ A := by
    have hsub : Qphysical ⊆ centeredCylinder s (univ : Set (Space d)) t₀ x₀ R :=
      centeredCylinder_mono (r := R / 6) hs0 (by positivity) (by linarith only [hR])
    simpa only [A, centeredCylinder, univ_inter, I, B] using hsub
  have hQSM := hAMeas.mono_measure (Measure.restrict_mono hQsub le_rfl)
  have hTopScale : eLpNorm uunit ∞ (volume.restrict Qunit) =
      eLpNorm u ∞ (volume.restrict Qphysical) := by
    have hnorm := spacetime_eLpNorm_affine_of_aestronglyMeasurable t₀ x₀ (s := s) hR O
      hQphysicalMeas hQSM ∞
    rw [hpreQ] at hnorm
    simpa only [uunit, inv_one, one_mul, P, invExponent_top, ENNReal.rpow_zero] using hnorm
  rw [hTopScale, hL2ScaleFinal, htailScaleFinal, hsourceScaleFinal] at hunitBound
  simpa [I, B, D, Qphysical] using hunitBound

end MathLeanDirichletHeatKernelBounds.Internal.Interior
