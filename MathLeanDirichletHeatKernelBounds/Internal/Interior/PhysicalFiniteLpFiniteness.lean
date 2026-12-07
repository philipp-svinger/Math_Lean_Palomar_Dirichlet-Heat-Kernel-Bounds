/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Interior.FiniteLpLocalFiniteness
import MathLeanDirichletHeatKernelBounds.Internal.Interior.ActualLpInterpolation
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.KernelScaling
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.NormScaling
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.EnergyTailScaling
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.ParabolicChangeOfVariables
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.WeakSolutionTransport
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Physical-radius transport for the qualitative finite-tail Lᵖ local
finiteness theorem. The unit theorem supplies the analytic estimate; this
adapter preserves the actual public solution, source, and tail classes. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open MeasureTheory Set
open scoped ENNReal

private theorem physical_third_finite_of_unit_bound {d : ℕ} {s : ℝ} (hs0 : 0 < s)
    (t₀ : ℝ) (x₀ : Space d) (R : ℝ) (hR : 0 < R) (u : SpaceTime d → ℝ)
    (humeasData : AEStronglyMeasurable u
      (volume.restrict (backwardInterval s t₀ R ×ˢ univ)))
    (hunitFinite : eLpNorm
      (fun z => (1 : ℝ)⁻¹ * u (spacetimeAffine t₀ x₀ R s hR (LinearIsometryEquiv.refl ℝ _) z))
      ∞ (volume.restrict (centeredCylinder s univ 0 0 (1 / 3))) < ∞) :
    eLpNorm u ∞ (volume.restrict (centeredCylinder s univ t₀ x₀ (R / 3))) < ∞ := by
  let I : Set ℝ := backwardInterval s t₀ R
  let Ithird : Set ℝ := Ioo (-((1 / 3 : ℝ) ^ (2 * s))) 0
  let Bthird : Set (Space d) := Metric.ball (0 : Space d) (1 / 3)
  let Qthird : Set (SpaceTime d) := centeredCylinder s univ t₀ x₀ (R / 3)
  let Qunit : Set (SpaceTime d) := centeredCylinder s univ 0 0 (1 / 3)
  let O : Space d ≃ₗᵢ[ℝ] Space d := LinearIsometryEquiv.refl ℝ (Space d)
  let Tmap : ℝ ≃ₜ ℝ := timeAffine t₀ R s hR
  let Smap : Space d ≃ₜ Space d := spatialAffine x₀ R hR O
  let P : SpaceTime d ≃ₜ SpaceTime d := spacetimeAffine t₀ x₀ R s hR O
  let uunit : SpaceTime d → ℝ := fun z => 1⁻¹ * u (P z)
  have hpreProd (J : Set ℝ) (E : Set (Space d)) :
      P ⁻¹' (J ×ˢ E) = (Tmap ⁻¹' J) ×ˢ (Smap ⁻¹' E) := by
    ext z
    rcases z with ⟨t, x⟩
    rfl
  have hunitBound := ae_abs_le_eLpNorm_top_toReal
    (volume.restrict Qunit) uunit hunitFinite
  have hunitBound' : ∀ᵐ z ∂volume.restrict (Ithird ×ˢ Bthird),
      |uunit z| ≤ (eLpNorm uunit ∞ (volume.restrict Qunit)).toReal := by
    simpa [Qunit, centeredCylinder, backwardInterval, Ithird, Bthird] using hunitBound
  have hthirdTime : Tmap ⁻¹' backwardInterval s t₀ (R / 3) = Ithird := by
    change timeAffine t₀ R s hR ⁻¹'
      Ioo (t₀ - (R / 3) ^ (2 * s)) t₀ = Ithird
    rw [timeAffine_preimage_Ioo]
    have hpow : (R / 3) ^ (2 * s) = R ^ (2 * s) * (1 / 3 : ℝ) ^ (2 * s) := by
      rw [show R / 3 = R * (1 / 3 : ℝ) by ring,
        Real.mul_rpow hR.le (by norm_num)]
    have hRpow : R ^ (2 * s) ≠ 0 :=
      (Real.rpow_pos_of_pos hR _).ne'
    have hleft : (Tmap).symm (t₀ - (R / 3) ^ (2 * s)) =
        -((1 / 3 : ℝ) ^ (2 * s)) := by
      rw [timeAffine_symm_apply, hpow]
      field_simp [hRpow]
      ring
    have hright : (Tmap).symm t₀ = 0 := by
      simp [Tmap, timeAffine_symm_apply]
    change Ioo (Tmap.symm (t₀ - (R / 3) ^ (2 * s))) (Tmap.symm t₀) = Ithird
    rw [hleft, hright]
  have hballThird : Smap ⁻¹' Metric.ball x₀ (R / 3) = Bthird := by
    have h := spatialAffine_preimage_ball x₀ R hR O (0 : Space d) (1 / 3 : ℝ)
    have hrad : R * (1 / 3 : ℝ) = R / 3 := by ring
    have hcenter : Smap 0 = x₀ := by
      simp only [Smap, spatialAffine_apply, map_zero, smul_zero, add_zero]
    rw [hcenter, hrad] at h
    exact h
  have hpreThird : P ⁻¹' Qthird = Ithird ×ˢ Bthird := by
    dsimp only [Qthird, centeredCylinder]
    rw [hpreProd, hthirdTime]
    simp only [Set.univ_inter, hballThird]
  have hphysicalBoundPre : ∀ᵐ z ∂volume.restrict (P ⁻¹' Qthird),
      |u (P z)| ≤ (eLpNorm uunit ∞ (volume.restrict Qunit)).toReal := by
    rw [hpreThird]
    filter_upwards [hunitBound'] with z hz
    simpa [uunit] using hz
  have hphysicalBound : ∀ᵐ z ∂volume.restrict Qthird,
      |u z| ≤ (eLpNorm uunit ∞ (volume.restrict Qunit)).toReal := by
    have hpush := spacetimeAffine_ae_push t₀ x₀ R s hR O Qthird hphysicalBoundPre
    filter_upwards [hpush] with z hz
    change |u (P (P.symm z))| ≤ _ at hz
    rw [P.apply_symm_apply] at hz
    exact hz
  have hQmeas : MeasurableSet Qthird := by
    dsimp [Qthird, centeredCylinder, backwardInterval]
    exact measurableSet_Ioo.prod
      (MeasurableSet.univ.inter Metric.isOpen_ball.measurableSet)
  have hQsubR : Qthird ⊆ centeredCylinder s (Set.univ : Set (Space d)) t₀ x₀ R :=
    centeredCylinder_mono hs0 (by positivity) (by linarith [hR])
  have hRsubGlobal : centeredCylinder s (Set.univ : Set (Space d)) t₀ x₀ R ⊆
      I ×ˢ (Set.univ : Set (Space d)) := by
    simpa [centeredCylinder, I, Set.univ_inter] using
      (Set.prod_mono (show backwardInterval s t₀ R ⊆ I by rfl)
        (Set.subset_univ (Metric.ball x₀ R)))
  have hQsubGlobal : Qthird ⊆ I ×ˢ (Set.univ : Set (Space d)) :=
    hQsubR.trans hRsubGlobal
  have huStrongQ : AEStronglyMeasurable u (volume.restrict Qthird) :=
    humeasData.mono_measure (Measure.restrict_mono hQsubGlobal le_rfl)
  have huMemLp : MemLp u ∞ (volume.restrict Qthird) :=
    memLp_top_of_bound huStrongQ _
      (hphysicalBound.mono fun _ hz => by
        simpa only [Real.norm_eq_abs] using hz)
  exact huMemLp.eLpNorm_lt_top

/-- An actual finite-Lᵖ ordinary tail gives qualitative boundedness on the
physical third cylinder, by pulling the public weak solution to unit scale. -/
theorem publicWeak_physical_finiteLp_tail_local_finite
    {d : ℕ} (hd : 0 < d) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hds : 2 * s < (d : ℝ)) (q r qprime rprime : ℝ≥0∞)
    [ENNReal.HolderConjugate q qprime] [ENNReal.HolderConjugate r rprime]
    (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hgap : 2 * s * invExponent q + (d : ℝ) * invExponent r < 2 * s)
    (p : ℝ≥0∞) (hp : 2 ≤ p)
    (lambda Lambda : ℝ) (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda)
    (Ω : Set (Space d)) (hΩ : IsOpen Ω) (K : Kernel d)
    (hK : IsEllipticKernel s lambda Lambda K)
    (t₀ : ℝ) (x₀ : Space d) (R : ℝ) (hR : 0 < R)
    (u f : SpaceTime d → ℝ)
    (hweak : IsWeakSolution s K (backwardInterval s t₀ R)
      (Ω ∩ Metric.ball x₀ R) u f)
    (hzero : u =ᵐ[volume.restrict
      (backwardInterval s t₀ R ×ˢ (Metric.ball x₀ R \ Ω))] 0)
    (hsource : mixedLpNorm q r (backwardInterval s t₀ R)
      (Ω ∩ Metric.ball x₀ R) f < ∞)
    (htail : tailTimeNorm p (backwardInterval s t₀ R) s (R / 2) x₀ u < ∞) :
    eLpNorm u ∞ (volume.restrict
      (centeredCylinder s (Set.univ : Set (Space d)) t₀ x₀ (R / 3))) < ∞ := by
  let I : Set ℝ := backwardInterval s t₀ R
  let B : Set (Space d) := Metric.ball x₀ R
  let D : Set (Space d) := Ω ∩ B
  let Iunit : Set ℝ := Ioo (-1) 0
  let Bunit : Set (Space d) := Metric.ball (0 : Space d) 1
  let Ithird : Set ℝ := Ioo (-((1 / 3 : ℝ) ^ (2 * s))) 0
  let Bthird : Set (Space d) := Metric.ball (0 : Space d) (1 / 3)
  let Qthird : Set (SpaceTime d) :=
    centeredCylinder s (Set.univ : Set (Space d)) t₀ x₀ (R / 3)
  let Qunit : Set (SpaceTime d) :=
    centeredCylinder s (Set.univ : Set (Space d)) 0 0 (1 / 3)
  let O : Space d ≃ₗᵢ[ℝ] Space d := LinearIsometryEquiv.refl ℝ (Space d)
  let Tmap : ℝ ≃ₜ ℝ := timeAffine t₀ R s hR
  let Smap : Space d ≃ₜ Space d := spatialAffine x₀ R hR O
  let P : SpaceTime d ≃ₜ SpaceTime d := spacetimeAffine t₀ x₀ R s hR O
  let Ωunit : Set (Space d) := Smap ⁻¹' Ω
  let Dunit : Set (Space d) := Ωunit ∩ Bunit
  let uunit : SpaceTime d → ℝ := fun z => 1⁻¹ * u (P z)
  let funit : SpaceTime d → ℝ := fun z => (R ^ (2 * s) / 1) * f (P z)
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
  have hΩunit : IsOpen Ωunit := hΩ.preimage Smap.continuous
  have hpreDomain : P ⁻¹' (I ×ˢ D) = Iunit ×ˢ Dunit := by
    rw [hpreProd, hIpre, hDpre]
  have hpreAll : P ⁻¹' (I ×ˢ (Set.univ : Set (Space d))) =
      Iunit ×ˢ (Set.univ : Set (Space d)) := by
    rw [hpreProd, hIpre]
    simp
  have hpreZero : P ⁻¹' (I ×ˢ (B \ Ω)) = Iunit ×ˢ (Bunit \ Ωunit) := by
    rw [hpreProd, hIpre, preimage_sdiff, hBpre]
  have humeasData := hweak.2.2.2.1
  let um : SpaceTime d → ℝ := humeasData.mk u
  have hum : Measurable um := humeasData.measurable_mk
  have huAe : u =ᵐ[volume.restrict (I ×ˢ (Set.univ : Set (Space d)))] um :=
    humeasData.ae_eq_mk
  have hsourceMeasData := hweak.2.2.2.2.1
  let fm : SpaceTime d → ℝ := hsourceMeasData.mk f
  have hfm : Measurable fm := hsourceMeasData.measurable_mk
  have hfAe : f =ᵐ[volume.restrict (I ×ˢ D)] fm := hsourceMeasData.ae_eq_mk
  have hunitWeakRescaled := IsWeakSolution.rescale hd s hs0 K I D u f hweak
    t₀ x₀ R 1 hR (by norm_num) O
  have hunitWeak : IsWeakSolution s (rescaleKernel K s t₀ x₀ R hR O)
      Iunit Dunit uunit funit := by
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
  have hfPull : (fun z => f (P z)) =ᵐ[volume.restrict (Iunit ×ˢ Dunit)]
      (fun z => fm (P z)) := by
    have hpull := spacetimeAffine_ae_pull t₀ x₀ R s hR O (I ×ˢ D) hfAe
    rw [hpreDomain] at hpull
    exact hpull
  have hImeas : MeasurableSet I := by
    simp [I, backwardInterval]
  have hDmeas : MeasurableSet D := hweak.2.1.measurableSet
  have hsourceModel : mixedLpNorm q r I D fm = mixedLpNorm q r I D f :=
    (mixedLpNorm_congr_ae q r I D hfAe).symm
  have hsourceScale : mixedLpNorm q r Iunit Dunit funit =
      ENNReal.ofReal (R ^ (2 * s) / 1) *
        (ENNReal.ofReal (R ^ (-(2 * s) * invExponent q)) *
          ENNReal.ofReal (R ^ (-(d : ℝ) * invExponent r))) *
            mixedLpNorm q r I D f := by
    have hformula := mixedLpNorm_rescaled_forcing_rpow q r I D
      hImeas hDmeas fm hfm t₀ x₀ R s 1 hR (by norm_num) O
    calc
      mixedLpNorm q r Iunit Dunit funit =
          mixedLpNorm q r Iunit Dunit
            (fun z => (R ^ (2 * s) / 1) * fm (P z)) := by
        apply mixedLpNorm_congr_ae q r Iunit Dunit
        filter_upwards [hfPull] with z hz
        simp [funit, hz]
      _ = mixedLpNorm q r (Tmap ⁻¹' I) (Smap ⁻¹' D)
          (fun z => (R ^ (2 * s) / 1) * fm
            (timeAffine t₀ R s hR z.1, spatialAffine x₀ R hR O z.2)) := by
        rw [← hIpre, ← hDpre]
        rfl
      _ = ENNReal.ofReal (R ^ (2 * s) / 1) *
          (ENNReal.ofReal (R ^ (-(2 * s) * invExponent q)) *
            ENNReal.ofReal (R ^ (-(d : ℝ) * invExponent r))) *
              mixedLpNorm q r I D fm := by
        simpa [P, Tmap, Smap] using hformula
      _ = _ := by rw [hsourceModel]
  have hsourceUnit : mixedLpNorm q r Iunit Dunit funit < ∞ := by
    rw [hsourceScale]
    finiteness
  have huTailEq : ∀ᵐ t ∂volume.restrict I,
      tail s (R / 2) x₀ u t = tail s (R / 2) x₀ um t := by
    filter_upwards [ae_slices_of_ae_spacetime_restrict huAe] with t ht
    have ht' : (fun x => u (t, x)) =ᵐ[volume] (fun x => um (t, x)) := by
      change (fun x => u (t, x)) =ᵐ[volume.restrict (Set.univ : Set (Space d))]
        (fun x => um (t, x)) at ht
      simpa only [Measure.restrict_univ] using ht
    exact tail_congr_ae s (R / 2) x₀ t ht'
  have htailModel : tailTimeNorm p I s (R / 2) x₀ um =
      tailTimeNorm p I s (R / 2) x₀ u := by
    unfold tailTimeNorm
    exact (eLpNorm_congr_ae huTailEq).symm
  have huPullAll : uunit =ᵐ[volume.restrict
      (Iunit ×ˢ (Set.univ : Set (Space d)))] (fun z => um (P z)) := by
    have hpull := spacetimeAffine_ae_pull t₀ x₀ R s hR O
      (I ×ˢ (Set.univ : Set (Space d))) huAe
    rw [hpreAll] at hpull
    filter_upwards [hpull] with z hz
    simpa [uunit, P] using hz
  have huTailUnit : ∀ᵐ t ∂volume.restrict Iunit,
      tail s (1 / 2) (0 : Space d) uunit t =
        tail s (1 / 2) (0 : Space d) (fun z => um (P z)) t := by
    filter_upwards [ae_slices_of_ae_spacetime_restrict huPullAll] with t ht
    have ht' : (fun x => uunit (t, x)) =ᵐ[volume]
        (fun x => um (P (t, x))) := by
      change (fun x => uunit (t, x)) =ᵐ[
        volume.restrict (Set.univ : Set (Space d))] _ at ht
      simpa only [Measure.restrict_univ] using ht
    exact tail_congr_ae s (1 / 2) (0 : Space d) t ht'
  have htailScale : tailTimeNorm p Iunit s (1 / 2 : ℝ) (0 : Space d)
      (fun z => um (P z)) =
        ENNReal.ofReal (R ^ (-(2 * s) * invExponent p)) *
          tailTimeNorm p I s (R / 2) x₀ um := by
    have hformula := tail_time_eLpNorm_spatialAffine hd s hs0 p I hImeas
      um hum t₀ x₀ R hR O (0 : Space d) (1 / 2 : ℝ) (by norm_num)
    change eLpNorm (fun t => tail s (1 / 2) (0 : Space d)
        (fun z => um (Tmap t, Smap z.2)) t) p
        (volume.restrict (Tmap ⁻¹' I)) =
      ENNReal.ofReal (R ^ (-(2 * s) * invExponent p)) *
        eLpNorm (fun t => tail s (R * (1 / 2 : ℝ)) (Smap 0) um t) p
          (volume.restrict I) at hformula
    rw [hIpre, show R * (1 / 2 : ℝ) = R / 2 by ring,
      show Smap 0 = x₀ by
        simp only [Smap, spatialAffine_apply, map_zero, smul_zero, add_zero]] at hformula
    exact hformula
  have htailUnitEq : tailTimeNorm p Iunit s (1 / 2 : ℝ) (0 : Space d) uunit =
      tailTimeNorm p Iunit s (1 / 2 : ℝ) (0 : Space d)
        (fun z => um (P z)) := by
    unfold tailTimeNorm
    exact eLpNorm_congr_ae huTailUnit
  have htailUnit : tailTimeNorm p Iunit s (1 / 2 : ℝ) (0 : Space d) uunit < ∞ := by
    rw [htailUnitEq, htailScale, htailModel]
    finiteness
  have hunitFinite := publicWeak_finiteLp_tail_unit_third_finite
    hd hs0 hs1 hds q r qprime rprime hq hr hgap p hp lambda Lambda
    hlambda hLambda Ωunit hΩunit (rescaleKernel K s t₀ x₀ R hR O) hKunit
    uunit funit hunitWeak hzeroUnit hsourceUnit htailUnit
  exact @physical_third_finite_of_unit_bound d s hs0 t₀ x₀ R hR u humeasData
    hunitFinite

end MathLeanDirichletHeatKernelBounds.Internal.Interior
