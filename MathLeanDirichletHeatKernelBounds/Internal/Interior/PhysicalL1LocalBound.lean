/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Interior.UnitL1LocalBound
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.CylinderOscillationScaling
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.SpacetimeLpAffine
import MathLeanDirichletHeatKernelBounds.Internal.Interior.AffineTailAE
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.MixedNorms
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.Cylinders
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.WeakSolutionTransport
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.KernelScaling
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.NormScaling
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.EnergyTailScaling
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.PublicRegionalData
import MathLeanDirichletHeatKernelBounds.Internal.Interior.ActualLpInterpolation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Physical-radius L¹ local boundedness from the unit result. This is
the preliminary supremum-tail form; finite-Lᵖ tail reduction remains separate. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open MeasureTheory Set Metric
open MathLeanDirichletHeatKernelBounds.Internal
open MathLeanDirichletHeatKernelBounds.Internal.Variational
open scoped ENNReal

/-- The local L-infinity bound on an arbitrary physical backward cylinder,
with the actual L1 norm as the preliminary iteration datum. The constant
depends only on the displayed structural data. -/
theorem publicWeak_physical_L1_local_bound
    {d : ℕ} (hd : 0 < d) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hds : 2 * s < (d : ℝ)) (q r qprime rprime : ℝ≥0∞)
    [ENNReal.HolderConjugate q qprime] [ENNReal.HolderConjugate r rprime]
    (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hgap : 2 * s * invExponent q + (d : ℝ) * invExponent r < 2 * s)
    (lambda Lambda : ℝ) (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ (Ω : Set (Space d)), IsOpen Ω → ∀ (K : Kernel d),
        IsEllipticKernel s lambda Lambda K →
        ∀ (t₀ : ℝ) (x₀ : Space d) (R : ℝ), 0 < R →
          ∀ (u f : SpaceTime d → ℝ),
            IsWeakSolution s K (backwardInterval s t₀ R)
              (Ω ∩ Metric.ball x₀ R) u f →
            u =ᵐ[volume.restrict
              (backwardInterval s t₀ R ×ˢ (Metric.ball x₀ R \ Ω))] 0 →
            ∀ T : ℝ, 0 ≤ T →
              mixedLpNorm q r (backwardInterval s t₀ R)
                (Ω ∩ Metric.ball x₀ R) f < ∞ →
              (∀ᵐ t ∂volume.restrict (backwardInterval s t₀ R),
                tail s (R / 2) x₀ u t ≤ ENNReal.ofReal T) →
              eLpNorm u ∞ (volume.restrict
                (centeredCylinder s (Set.univ : Set (Space d)) t₀ x₀ (R / 2))) ≤
                ENNReal.ofReal (C *
                  (R ^ (-(d : ℝ) - 2 * s) *
                      (eLpNorm u 1 (volume.restrict
                        (centeredCylinder s (Set.univ : Set (Space d)) t₀ x₀ R))).toReal +
                    T +
                    R ^ (2 * s - 2 * s * invExponent q -
                      (d : ℝ) * invExponent r) *
                      (mixedLpNorm q r (backwardInterval s t₀ R)
                        (Ω ∩ Metric.ball x₀ R) f).toReal)) := by
  obtain ⟨C, hC, hunit⟩ := publicWeak_unit_L1_local_bound hd hs0 hs1 hds
    q r qprime rprime hq hr hgap lambda Lambda hlambda hLambda
  refine ⟨C, hC, ?_⟩
  intro Ω hΩ K hK t₀ x₀ R hR u f hweak hzero T hT hsource htail
  let I : Set ℝ := backwardInterval s t₀ R
  let B : Set (Space d) := Metric.ball x₀ R
  let D : Set (Space d) := Ω ∩ B
  let Iunit : Set ℝ := Ioo (-1) 0
  let Bunit : Set (Space d) := Metric.ball (0 : Space d) 1
  let Ihalf : Set ℝ := Ioo (-((1 / 2 : ℝ) ^ (2 * s))) 0
  let Bhalf : Set (Space d) := Metric.ball (0 : Space d) (1 / 2)
  let O : Space d ≃ₗᵢ[ℝ] Space d := LinearIsometryEquiv.refl ℝ (Space d)
  let Tmap : ℝ ≃ₜ ℝ := timeAffine t₀ R s hR
  let Smap : Space d ≃ₜ Space d := spatialAffine x₀ R hR O
  let P : SpaceTime d ≃ₜ SpaceTime d := spacetimeAffine t₀ x₀ R s hR O
  let Ωunit : Set (Space d) := Smap ⁻¹' Ω
  let Dunit : Set (Space d) := Ωunit ∩ Bunit
  let uunit : SpaceTime d → ℝ := fun z => 1⁻¹ * u (P z)
  let funit : SpaceTime d → ℝ := fun z => (R ^ (2 * s) / 1) * f (P z)
  let A : ℝ := (eLpNorm u 1
    (volume.restrict (centeredCylinder s (Set.univ : Set (Space d)) t₀ x₀ R))).toReal
  let F : ℝ≥0∞ := mixedLpNorm q r I D f
  let γ : ℝ := 2 * s - 2 * s * invExponent q - (d : ℝ) * invExponent r
  let H : ℝ := T + R ^ γ * F.toReal
  have hpreProd (J : Set ℝ) (E : Set (Space d)) :
      P ⁻¹' (J ×ˢ E) = (Tmap ⁻¹' J) ×ˢ (Smap ⁻¹' E) := by
    ext z
    rcases z with ⟨t, x⟩
    rfl
  have hIpre : Tmap ⁻¹' I = Iunit := by
    simpa [Tmap, I, Iunit] using timeAffine_preimage_backwardInterval t₀ R s hR
  have hBpre : Smap ⁻¹' B = Bunit := by
    have h := spatialAffine_preimage_ball x₀ R hR O (0 : Space d) 1
    simpa [Smap, B, Bunit, O, spatialAffine_apply] using h
  have hDpre : Smap ⁻¹' D = Dunit := by
    simp only [D, Ωunit, Dunit, preimage_inter, hBpre]
  have hΩunit : IsOpen Ωunit := by
    exact hΩ.preimage Smap.continuous
  have hpreZero : P ⁻¹' (I ×ˢ (B \ Ω)) =
      Iunit ×ˢ (Bunit \ Ωunit) := by
    rw [hpreProd, hIpre, preimage_sdiff, hBpre]
  /- Recover the actual full-ball L2 class using local zero exterior data. -/
  have hBD : B \ D = B \ Ω := by
    ext x
    simp [D]
  have hzeroRegion : u =ᵐ[volume.restrict (I ×ˢ (B \ D))] 0 := by
    simpa [hBD] using hzero
  have hregion := publicWeak_localZero_regionalData hd hs0
    (t₀ - R ^ (2 * s)) t₀ K D B u f hweak Metric.isOpen_ball.measurableSet hzeroRegion
  have hphysicalL2 : MemLp u 2
      (volume.restrict (centeredCylinder s (Set.univ : Set (Space d)) t₀ x₀ R)) := by
    simpa [centeredCylinder, I, B, Set.univ_inter, backwardInterval] using hregion.1
  /- Transport the original weak solution and elliptic kernel to the unit cylinder. -/
  have hunitWeakRescaled := IsWeakSolution.rescale hd s hs0 K I D u f hweak
    t₀ x₀ R 1 hR (by norm_num) O
  have hunitWeak : IsWeakSolution s (rescaleKernel K s t₀ x₀ R hR O)
      Iunit Dunit uunit funit := by
    change IsWeakSolution s (rescaleKernel K s t₀ x₀ R hR O)
      (Tmap ⁻¹' I) (Smap ⁻¹' D) uunit funit at hunitWeakRescaled
    rw [hIpre, hDpre] at hunitWeakRescaled
    exact hunitWeakRescaled
  have hKunit : IsEllipticKernel s lambda Lambda
      (rescaleKernel K s t₀ x₀ R hR O) := by
    exact IsEllipticKernel.rescale hK t₀ x₀ R hR O
  have hzeroUnit : uunit =ᵐ[volume.restrict
      (Iunit ×ˢ (Bunit \ Ωunit))] 0 := by
    have hpull := spacetimeAffine_ae_pull t₀ x₀ R s hR O
      (I ×ˢ (B \ Ω)) hzero
    rw [hpreZero] at hpull
    filter_upwards [hpull] with z hz
    simpa [uunit, P] using hz
  /- Retain the original data when pulling their measurable representatives back. -/
  have hsourceScale : mixedLpNorm q r Iunit Dunit funit = ENNReal.ofReal (R ^ γ) * F := by
    have h := mixedLpNorm_rescaled_forcing_of_aestronglyMeasurable (s := s) q r
      (I := I) (D := D) measurableSet_Ioo hweak.2.1.measurableSet hweak.2.2.2.2.1 t₀ x₀ hR O
    change mixedLpNorm q r (Tmap ⁻¹' I) (Smap ⁻¹' D) _ = _ at h
    rw [hIpre, hDpre] at h
    simpa only [funit, div_one, F, γ, P] using h
  /- Choose one finite height for the scaled forcing and the original tail. -/
  have hsourceUnit : mixedLpNorm q r Iunit Dunit funit ≤ ENNReal.ofReal
      (T + R ^ γ * F.toReal) := by
    rw [hsourceScale]
    have hRγ : 0 ≤ R ^ γ := (Real.rpow_pos_of_pos hR _).le
    have hFfin : F < ∞ := hsource
    calc
      ENNReal.ofReal (R ^ γ) * F =
          ENNReal.ofReal (R ^ γ * F.toReal) := by
        rw [ENNReal.ofReal_mul hRγ, ENNReal.ofReal_toReal hFfin.ne]
      _ ≤ ENNReal.ofReal (T + R ^ γ * F.toReal) :=
        ENNReal.ofReal_le_ofReal (le_add_of_nonneg_left hT)
  have hH : 0 ≤ H := by
    dsimp [H]
    positivity
  have htailUnit : ∀ᵐ t ∂volume.restrict Iunit,
      tail s (1 / 2) (0 : Space d) uunit t ≤ ENNReal.ofReal H := by
    have huMeas := hweak.2.2.2.1
    have hScale := (tailTimeNorm_spacetimeAffine_of_ae_eq_measurable hd hs0 ∞ I measurableSet_Ioo
      u (huMeas.mk u) huMeas.ae_eq_mk huMeas.measurable_mk t₀ x₀ R hR O
      (0 : Space d) (1 / 2) (by norm_num)).1
    have hTail := timeAffine_ae_pull t₀ R s hR I htail
    change ∀ᵐ t ∂volume.restrict (Tmap ⁻¹' I),
      tail s (R / 2) x₀ u (Tmap t) ≤ ENNReal.ofReal T at hTail
    change ∀ᵐ t ∂volume.restrict (Tmap ⁻¹' I),
      tail s (1 / 2) (0 : Space d) (fun z => u (P z)) t =
        tail s (R * (1 / 2 : ℝ)) (Smap 0) u (Tmap t) at hScale
    rw [hIpre] at hScale hTail
    filter_upwards [hScale, hTail] with t he hb
    have he' : tail s (1 / 2) (0 : Space d) uunit t = tail s (R / 2) x₀ u (Tmap t) := by
      simpa only [uunit, inv_one, one_mul, Smap, spatialAffine_apply, map_zero, smul_zero, add_zero,
        show R * (1 / 2 : ℝ) = R / 2 by ring] using he
    have hTH : T ≤ H := le_add_of_nonneg_right (by positivity)
    exact he'.trans_le (hb.trans (ENNReal.ofReal_le_ofReal hTH))
  have hpreHalf : P ⁻¹' centeredCylinder s (univ : Set (Space d)) t₀ x₀ (R / 2) =
      Ihalf ×ˢ Bhalf := by
    simpa only [P, Ihalf, Bhalf, backwardInterval, zero_sub, centeredCylinder, univ_inter,
      show R * (1 / 2 : ℝ) = R / 2 by ring] using
      spacetimeAffine_preimage_centeredCylinder_mul_radius t₀ x₀ R s hR O
        (ρ := 1 / 2) (by norm_num)
  have hQ : MeasurableSet (centeredCylinder s (univ : Set (Space d)) t₀ x₀ R) :=
    measurableSet_Ioo.prod (isOpen_univ.inter isOpen_ball).measurableSet
  have hL1unit : eLpNorm uunit 1 (volume.restrict (Iunit ×ˢ Bunit)) =
      ENNReal.ofReal (R ^ (-(d : ℝ) - 2 * s)) *
        eLpNorm u 1 (volume.restrict (centeredCylinder s (univ : Set (Space d)) t₀ x₀ R)) := by
    have h := spacetime_eLpNorm_affine_of_aestronglyMeasurable t₀ x₀ (s := s) hR O hQ
      hphysicalL2.aestronglyMeasurable 1
    rw [spacetimeAffine_preimage_cylinder, invExponent_one, ENNReal.rpow_one,
      ← Real.rpow_neg hR.le, show -((d : ℝ) + 2 * s) = -(d : ℝ) - 2 * s by ring] at h
    simpa only [uunit, inv_one, one_mul, P, Iunit, Bunit] using h
  have hAunit : (eLpNorm uunit 1
      (volume.restrict (Iunit ×ˢ Bunit))).toReal =
        R ^ (-(d : ℝ) - 2 * s) * A := by
    dsimp [A]
    rw [hL1unit, ENNReal.toReal_mul, ENNReal.toReal_ofReal
      (Real.rpow_pos_of_pos hR _).le]
  /- Use the unit L1 producer, recover an actual a.e. bound, and transport it
     to the physical half cylinder before forming the original L-infinity norm. -/
  have hunitBound := hunit Ωunit hΩunit (rescaleKernel K s t₀ x₀ R hR O) hKunit
    uunit funit hunitWeak hzeroUnit H hH hsourceUnit htailUnit
  have hunitBound' : eLpNorm uunit ∞
      (volume.restrict (Ihalf ×ˢ Bhalf)) ≤
      ENNReal.ofReal (C *
        (R ^ (-(d : ℝ) - 2 * s) * A + T + R ^ γ * F.toReal)) := by
    change eLpNorm uunit ∞ (volume.restrict (Ihalf ×ˢ Bhalf)) ≤
      ENNReal.ofReal (C * ((eLpNorm uunit 1
        (volume.restrict (Iunit ×ˢ Bunit))).toReal + H)) at hunitBound
    rw [hAunit] at hunitBound
    simpa only [H, add_assoc] using hunitBound
  have hhalfStrong : AEStronglyMeasurable u
      (volume.restrict
        (centeredCylinder s (Set.univ : Set (Space d)) t₀ x₀ (R / 2))) := by
    exact hphysicalL2.aestronglyMeasurable.mono_measure
      (Measure.restrict_mono
        (centeredCylinder_mono hs0 (by positivity) (by linarith) :
          centeredCylinder s (Set.univ : Set (Space d)) t₀ x₀ (R / 2) ⊆
            centeredCylinder s (Set.univ : Set (Space d)) t₀ x₀ R) le_rfl)
  have htop := spacetime_eLpNorm_affine_of_aestronglyMeasurable t₀ x₀ (s := s) hR O
    (A := centeredCylinder s (univ : Set (Space d)) t₀ x₀ (R / 2))
    (measurableSet_Ioo.prod (isOpen_univ.inter isOpen_ball).measurableSet) hhalfStrong ∞
  rw [invExponent_top, ENNReal.rpow_zero, one_mul] at htop
  change eLpNorm (fun z => u (P z)) ∞
      (volume.restrict (P ⁻¹' centeredCylinder s univ t₀ x₀ (R / 2))) = _ at htop
  rw [hpreHalf] at htop
  have hunitTop : eLpNorm uunit ∞ (volume.restrict (Ihalf ×ˢ Bhalf)) =
      eLpNorm u ∞ (volume.restrict (centeredCylinder s univ t₀ x₀ (R / 2))) := by
    simpa only [uunit, inv_one, one_mul] using htop
  rw [hunitTop] at hunitBound'
  simpa only [A, γ] using hunitBound'

end MathLeanDirichletHeatKernelBounds.Internal.Interior
