/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Interior.HigherParabolicHolder
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.OrdinaryTailAffineData
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.MeasureBasics
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.MixedNorms
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.Tails
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.KernelScaling
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.ParabolicChangeOfVariables
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.WeakSolutionTransport
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.PublicSourceLinearity
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Physical-radius transport of the actual higher parabolic Hölder estimate.
The local bound is normalized by scalar linearity, the original radius-`R`
infinity tail is transported through the actual parabolic affine map, and the
same unit representative is transferred to the physical closed-top cylinder.
-/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open MeasureTheory Metric Set
open MathLeanDirichletHeatKernelBounds.Internal
open MathLeanDirichletHeatKernelBounds.Internal.Variational
open scoped ENNReal

private theorem physicalHigher_timeAffine_preimage_Ioc
    (t₀ R s a : ℝ) (hR : 0 < R) :
    timeAffine t₀ R s hR ⁻¹' Ioc (t₀ - a * R ^ (2 * s)) t₀ = Ioc (-a) 0 := by
  rw [timeAffine_preimage_Ioc]
  have hRpow : 0 < R ^ (2 * s) := Real.rpow_pos_of_pos hR _
  have hleft : (timeAffine t₀ R s hR).symm
      (t₀ - a * R ^ (2 * s)) = -a := by
    rw [timeAffine_symm_apply]
    field_simp [hRpow.ne']
    ring
  have hright : (timeAffine t₀ R s hR).symm t₀ = 0 := by
    simp only [timeAffine_symm_apply, sub_self, mul_zero]
  rw [hleft, hright]

private theorem physicalHigher_pushforward
    {d : ℕ} {s gamma R M C : ℝ} (t₀ : ℝ) (x₀ : Space d)
    (hR : 0 < R) (hMpos : 0 < M) (O : Space d ≃ₗᵢ[ℝ] Space d)
    {Dphys Dunit : Set (SpaceTime d)} (hDphysMeas : MeasurableSet Dphys)
    (hDunitMeas : MeasurableSet Dunit)
    (hpreD : spacetimeAffine t₀ x₀ R s hR O ⁻¹' Dphys = Dunit)
    (u : SpaceTime d → ℝ) (vUnit : Dunit → ℝ) (hvUnit : Continuous vUnit)
    (hAEunit : ∀ᵐ z : Dunit ∂volume.comap Subtype.val,
      M⁻¹ * u (spacetimeAffine t₀ x₀ R s hR O z.val) = vUnit z)
    (hHolderUnit : ∀ z w : Dunit, |vUnit z - vUnit w| ≤ C *
      (‖z.val.2 - w.val.2‖ ^ gamma + |z.val.1 - w.val.1| ^ (gamma / (2 * s)))) :
    ∃ v : Dphys → ℝ, Continuous v ∧
      (∀ᵐ z : Dphys ∂volume.comap Subtype.val, u z.val = v z) ∧
      ∀ z w : Dphys, |v z - v w| ≤ M * C *
        ((‖z.val.2 - w.val.2‖ / R) ^ gamma +
          (|z.val.1 - w.val.1| / R ^ (2 * s)) ^ (gamma / (2 * s))) := by
  let T := timeAffine t₀ R s hR
  let Smap := spatialAffine x₀ R hR O
  let P := spacetimeAffine t₀ x₀ R s hR O
  let uUnit : SpaceTime d → ℝ := fun z => M⁻¹ * u (P z)
  have hFmem (z : {z : SpaceTime d // z ∈ Dphys}) : P.symm z.val ∈ Dunit := by
    rw [← hpreD]
    change P (P.symm z.val) ∈ Dphys
    rw [P.apply_symm_apply]
    exact z.property
  let F : {z : SpaceTime d // z ∈ Dphys} →
      {z : SpaceTime d // z ∈ Dunit} := fun z => ⟨P.symm z.val, hFmem z⟩
  have hFcont : Continuous F :=
    (P.symm.continuous.comp continuous_subtypeVal).subtype_mk hFmem
  let v : {z : SpaceTime d // z ∈ Dphys} → ℝ := fun z => M * vUnit (F z)
  have hv : Continuous v := continuous_const.mul (hvUnit.comp hFcont)
  have hAEunitAmbient :
      ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict Dunit,
        ∀ hz : z ∈ Dunit, uUnit z = vUnit ⟨z, hz⟩ := by
    apply (ae_restrict_iff_subtype hDunitMeas).mpr
    filter_upwards [hAEunit] with z hz
    intro hzMem
    exact hz
  have hAEpre : ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict
      (P ⁻¹' Dphys),
      ∀ hz : z ∈ Dunit, uUnit z = vUnit ⟨z, hz⟩ := by
    rw [hpreD]
    exact hAEunitAmbient
  have hpush := spacetimeAffine_ae_push t₀ x₀ R s hR O Dphys hAEpre
  have hAEphysAmbient :
      ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict Dphys,
        ∀ hz : z ∈ Dphys, u z = v ⟨z, hz⟩ := by
    filter_upwards [hpush] with z hz
    intro hzMem
    have h := hz (hFmem ⟨z, hzMem⟩)
    change uUnit (P.symm z) = vUnit ⟨P.symm z, hFmem ⟨z, hzMem⟩⟩ at h
    have hscaled : M⁻¹ * u z = vUnit (F ⟨z, hzMem⟩) := by
      change M⁻¹ * u (P (P.symm z)) = vUnit ⟨P.symm z, hFmem ⟨z, hzMem⟩⟩ at h
      rw [P.apply_symm_apply] at h
      simpa only [F] using h
    calc
      u z = M * (M⁻¹ * u z) := by
        symm
        calc
          M * (M⁻¹ * u z) = (M * M⁻¹) * u z := by rw [mul_assoc]
          _ = u z := by rw [mul_inv_cancel₀ hMpos.ne', one_mul]
      _ = M * vUnit (F ⟨z, hzMem⟩) := congrArg (fun q : ℝ => M * q) hscaled
      _ = v ⟨z, hzMem⟩ := rfl
  have hAEphys : ∀ᵐ z : {z : SpaceTime d // z ∈ Dphys} ∂
      (volume : Measure (SpaceTime d)).comap
        (Subtype.val : {z : SpaceTime d // z ∈ Dphys} → SpaceTime d),
      u z.val = v z := by
    have h := (ae_restrict_iff_subtype hDphysMeas).mp hAEphysAmbient
    filter_upwards [h] with z hz
    exact hz z.property
  have hSpace (z w : SpaceTime d) :
      ‖(P.symm z).2 - (P.symm w).2‖ = ‖z.2 - w.2‖ / R := by
    change ‖Smap.symm z.2 - Smap.symm w.2‖ = ‖z.2 - w.2‖ / R
    apply (eq_div_iff hR.ne').mpr
    have h := spatialAffine_dist x₀ R hR O (Smap.symm z.2) (Smap.symm w.2)
    change dist (Smap (Smap.symm z.2)) (Smap (Smap.symm w.2)) =
      R * dist (Smap.symm z.2) (Smap.symm w.2) at h
    rw [Smap.apply_symm_apply, Smap.apply_symm_apply] at h
    simpa only [dist_eq_norm, mul_comm] using h.symm
  have hTime (z w : SpaceTime d) :
      |(P.symm z).1 - (P.symm w).1| =
        |z.1 - w.1| / R ^ (2 * s) := by
    change |T.symm z.1 - T.symm w.1| = _
    rw [timeAffine_symm_apply, timeAffine_symm_apply]
    have heq : (R ^ (2 * s))⁻¹ * (z.1 - t₀) -
        (R ^ (2 * s))⁻¹ * (w.1 - t₀) =
          (R ^ (2 * s))⁻¹ * (z.1 - w.1) := by ring
    rw [heq, abs_mul, abs_of_pos (inv_pos.mpr (Real.rpow_pos_of_pos hR _))]
    exact (mul_comm _ _).trans (div_eq_mul_inv _ _).symm
  refine ⟨v, hv, hAEphys, ?_⟩
  intro z w
  have hUnitPoint := hHolderUnit (F z) (F w)
  change |vUnit (F z) - vUnit (F w)| ≤ C *
    (‖(P.symm z.val).2 - (P.symm w.val).2‖ ^ gamma +
      |(P.symm z.val).1 - (P.symm w.val).1| ^ (gamma / (2 * s))) at hUnitPoint
  rw [hSpace, hTime] at hUnitPoint
  change |M * vUnit (F z) - M * vUnit (F w)| ≤ _
  rw [← mul_sub, abs_mul, abs_of_pos hMpos, mul_assoc]
  exact mul_le_mul_of_nonneg_left hUnitPoint hMpos.le

/-- The actual weak solution on `B(x₀,2R)` has a continuous representative on
the data-selected physical closed-top cylinder, with constants chosen before
the solution, center, radius, and amplitude. The estimate uses normalized
parabolic gaps and the original extended infinity-tail at radius `R`. -/
theorem publicWeak_physical_higher_parabolic_holder_closedTop_exists
    {d : ℕ} (hd : 0 < d) {s lambda Lambda : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hlambda : 0 < lambda)
    (hLambda : lambda ≤ Lambda) (gamma : ℝ)
    (hgamma : 0 < gamma) (hgammaMax : gamma < min (2 * s) 1) :
    ∃ TAU RHO C : ℝ,
      0 < TAU ∧ TAU ≤ (1 / 4 : ℝ) ∧
      0 < RHO ∧ RHO ≤ (1 / 4 : ℝ) ∧ 0 < C ∧
      ∀ t₀ : ℝ, ∀ x₀ : Space d, ∀ R : ℝ, 0 < R →
      ∀ K : Kernel d, IsEllipticKernel s lambda Lambda K →
      ∀ u : SpaceTime d → ℝ,
        IsWeakSolution s K (Ioo (t₀ - R ^ (2 * s)) t₀)
          (ball x₀ (2 * R)) u 0 →
        (∀ (t : ℝ) (x y a : Space d), K t (x + a) (y + a) = K t x y) →
        ∀ M : ℝ, 0 ≤ M →
        (∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict
          (Ioo (t₀ - R ^ (2 * s)) t₀ ×ˢ ball x₀ (2 * R)), |u z| ≤ M) →
        tailTimeNorm ∞ (Ioo (t₀ - R ^ (2 * s)) t₀) s R x₀ u < ∞ →
        ∃ v : {z : SpaceTime d // z ∈
            Ioc (t₀ - TAU * R ^ (2 * s)) t₀ ×ˢ ball x₀ (RHO * R)} → ℝ,
          Continuous v ∧
          (∀ᵐ z : {z : SpaceTime d // z ∈
              Ioc (t₀ - TAU * R ^ (2 * s)) t₀ ×ˢ ball x₀ (RHO * R)} ∂
            (volume : Measure (SpaceTime d)).comap
              (Subtype.val : {z : SpaceTime d // z ∈
                Ioc (t₀ - TAU * R ^ (2 * s)) t₀ ×ˢ ball x₀ (RHO * R)} →
                  SpaceTime d),
            u z.val = v z) ∧
          ∀ z w : {z : SpaceTime d // z ∈
              Ioc (t₀ - TAU * R ^ (2 * s)) t₀ ×ˢ ball x₀ (RHO * R)},
            |v z - v w| ≤
              C * (M + (tailTimeNorm ∞ (Ioo (t₀ - R ^ (2 * s)) t₀)
                s R x₀ u).toReal) *
                ((‖z.val.2 - w.val.2‖ / R) ^ gamma +
                  (|z.val.1 - w.val.1| / R ^ (2 * s)) ^ (gamma / (2 * s))) := by
  obtain ⟨TAU, RHO, C, hTAU, hTAU1, hRHO, hRHO1, hC, hUnit⟩ :=
    publicWeak_higher_parabolic_holder_closedTop_exists
      hd hs0 hs1 hlambda hLambda gamma hgamma hgammaMax
  refine ⟨TAU, RHO, C, hTAU, hTAU1, hRHO, hRHO1, hC, ?_⟩
  intro t₀ x₀ R hR K hK u hweak htrans M hM hLocal hTail
  let I : Set ℝ := Ioo (t₀ - R ^ (2 * s)) t₀
  let Bparent : Set (Space d) := ball x₀ (2 * R)
  let Qparent : Set (SpaceTime d) := I ×ˢ Bparent
  let Dphys : Set (SpaceTime d) :=
    Ioc (t₀ - TAU * R ^ (2 * s)) t₀ ×ˢ ball x₀ (RHO * R)
  have hDphysMeas : MeasurableSet Dphys :=
    measurableSet_Ioc.prod measurableSet_ball
  by_cases hMzero : M = 0
  · subst M
    have hT : Ioo (t₀ - TAU * R ^ (2 * s)) t₀ ⊆ I :=
      Ioo_subset_Ioo (sub_le_sub_left
        (mul_le_of_le_one_left (Real.rpow_nonneg hR.le _) (by linarith only [hTAU1])) _) le_rfl
    have hB : ball x₀ (RHO * R) ⊆ Bparent :=
      ball_subset_ball (mul_le_mul_of_nonneg_right (by linarith only [hRHO1]) hR.le)
    have hZeroOpen : ∀ᵐ z ∂volume.restrict
        (Ioo (t₀ - TAU * R ^ (2 * s)) t₀ ×ˢ ball x₀ (RHO * R)), u z = 0 := by
      filter_upwards [ae_mono (Measure.restrict_mono (prod_mono hT hB) le_rfl) hLocal] with z hz
      exact abs_eq_zero.mp (le_antisymm hz (abs_nonneg _))
    have hZero : ∀ᵐ z ∂volume.restrict Dphys, u z = 0 := by
      simpa only [Dphys, spacetime_volume_restrict_Ioo_eq_Ioc] using hZeroOpen
    exact ⟨fun _ => 0, continuous_const, (ae_restrict_iff_subtype hDphysMeas).mp hZero,
      fun _ _ => by simp only [sub_self, abs_zero]; positivity⟩
  · have hMpos : 0 < M := lt_of_le_of_ne hM (Ne.symm hMzero)
    let Iunit : Set ℝ := Ioo (-1 : ℝ) 0
    let Bunit : Set (Space d) := ball (0 : Space d) 2
    let Qunit : Set (SpaceTime d) := Iunit ×ˢ Bunit
    let Dunit : Set (SpaceTime d) :=
      Ioc (-TAU) 0 ×ˢ ball (0 : Space d) RHO
    let O : Space d ≃ₗᵢ[ℝ] Space d := LinearIsometryEquiv.refl ℝ (Space d)
    let T : ℝ ≃ₜ ℝ := timeAffine t₀ R s hR
    let Smap : Space d ≃ₜ Space d := spatialAffine x₀ R hR O
    let P : SpaceTime d ≃ₜ SpaceTime d := spacetimeAffine t₀ x₀ R s hR O
    let uM : SpaceTime d → ℝ := fun z => M⁻¹ * u z
    let uUnit : SpaceTime d → ℝ := fun z => M⁻¹ * u (P z)
    let TailVal : ℝ :=
      (tailTimeNorm ∞ I s R x₀ u).toReal
    have hDunitMeas : MeasurableSet Dunit :=
      measurableSet_Ioc.prod measurableSet_ball
    have hIpre : T ⁻¹' I = Iunit := timeAffine_preimage_backwardInterval t₀ R s hR
    have hcenter : Smap (0 : Space d) = x₀ := by
      simp [Smap, spatialAffine_apply]
    have hballPre (a : ℝ) :
        Smap ⁻¹' ball x₀ (R * a) = ball (0 : Space d) a := by
      have h := spatialAffine_preimage_ball x₀ R hR O (0 : Space d) a
      rw [hcenter] at h
      exact h
    have hBpre : Smap ⁻¹' Bparent = Bunit := by
      change Smap ⁻¹' ball x₀ (2 * R) = ball (0 : Space d) 2
      rw [show 2 * R = R * 2 by ring]
      exact hballPre 2
    have hpreProd (J : Set ℝ) (E : Set (Space d)) :
        P ⁻¹' (J ×ˢ E) = (T ⁻¹' J) ×ˢ (Smap ⁻¹' E) := by
      ext z
      rcases z with ⟨t, x⟩
      rfl
    have hpreQ : P ⁻¹' Qparent = Qunit := by
      calc
        P ⁻¹' Qparent = (T ⁻¹' I) ×ˢ (Smap ⁻¹' Bparent) := hpreProd I Bparent
        _ = Qunit := by rw [hIpre, hBpre]
    have hpreD : P ⁻¹' Dphys = Dunit := by
      change P ⁻¹' (Ioc (t₀ - TAU * R ^ (2 * s)) t₀ ×ˢ
        ball x₀ (RHO * R)) = Dunit
      rw [hpreProd]
      have ht := physicalHigher_timeAffine_preimage_Ioc t₀ R s TAU hR
      have hb : Smap ⁻¹' ball x₀ (RHO * R) = ball (0 : Space d) RHO := by
        rw [show RHO * R = R * RHO by ring]
        exact hballPre RHO
      rw [show T ⁻¹' Ioc (t₀ - TAU * R ^ (2 * s)) t₀ =
        Ioc (-TAU) 0 by simpa only [T] using ht, hb]
    have hrescaled := IsWeakSolution.rescale hd s hs0 K I Bparent u 0 hweak
      t₀ x₀ R M hR hMpos O
    have hUnitWeak : IsWeakSolution s (rescaleKernel K s t₀ x₀ R hR O)
        Iunit Bunit uUnit 0 := by
      change IsWeakSolution s (rescaleKernel K s t₀ x₀ R hR O)
        (T ⁻¹' I) (Smap ⁻¹' Bparent) uUnit _ at hrescaled
      rw [hIpre, hBpre] at hrescaled
      simpa only [Pi.zero_apply, mul_zero, Pi.zero_def] using hrescaled
    have hKunit : IsEllipticKernel s lambda Lambda
        (rescaleKernel K s t₀ x₀ R hR O) :=
      IsEllipticKernel.rescale hK t₀ x₀ R hR O
    have htransUnit : ∀ (t : ℝ) (x y a : Space d),
        rescaleKernel K s t₀ x₀ R hR O t (x + a) (y + a) =
          rescaleKernel K s t₀ x₀ R hR O t x y := by
      intro t x y a
      have hSx : spatialAffine x₀ R hR O (x + a) =
          spatialAffine x₀ R hR O x + R • O a := by
        simp [spatialAffine_apply, map_add, smul_add, add_assoc]
      have hSy : spatialAffine x₀ R hR O (y + a) =
          spatialAffine x₀ R hR O y + R • O a := by
        simp [spatialAffine_apply, map_add, smul_add, add_assoc]
      simp only [rescaleKernel]
      rw [hSx, hSy]
      exact congrArg
        (fun q : ℝ≥0∞ => ENNReal.ofReal (R ^ ((d : ℝ) + 2 * s)) * q)
        (htrans (T t) (Smap x) (Smap y) (R • O a))
    have hlocalPull := spacetimeAffine_ae_pull t₀ x₀ R s hR O Qparent hLocal
    rw [hpreQ] at hlocalPull
    have hMinvNonneg : 0 ≤ M⁻¹ := (inv_nonneg.mpr hMpos.le)
    have hUnitLocal : ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict Qunit,
        |uUnit z| ≤ 1 := by
      filter_upwards [hlocalPull] with z hz
      change |M⁻¹ * u (P z)| ≤ 1
      calc
        |M⁻¹ * u (P z)| = M⁻¹ * |u (P z)| := by
          rw [abs_mul, abs_of_pos (inv_pos.mpr hMpos)]
        _ ≤ M⁻¹ * M := mul_le_mul_of_nonneg_left hz hMinvNonneg
        _ = 1 := by rw [inv_mul_cancel₀ hMpos.ne']
    have huMMeas : AEStronglyMeasurable uM (volume.restrict (I ×ˢ univ)) :=
      hweak.2.2.2.1.const_mul _
    have hTailEq : tailTimeNorm ∞ Iunit s 1 (0 : Space d) uUnit =
        tailTimeNorm ∞ I s R x₀ uM := by
      simpa only [Iunit, backwardInterval, invExponent_top, mul_zero, Real.rpow_zero,
        ENNReal.ofReal_one, one_mul, mul_one] using
        ordinary_tail_time_norm_affine hd hs0 ∞ t₀ x₀ hR O (ρ := 1) one_pos uM huMMeas
    have hTailMem : MemLp (fun t : ℝ => tail s R x₀ u t) ∞
        (volume.restrict I) :=
      (memLp_iff_eLpNorm_of_ne_zero (p := ∞) (by simp)).2 hTail
    have hTailStrong := hTailMem.aestronglyMeasurable
    have hTailMScale : tailTimeNorm ∞ I s R x₀ uM =
        ENNReal.ofReal |M⁻¹| * tailTimeNorm ∞ I s R x₀ u := by
      unfold tailTimeNorm
      have hpoint : (fun t : ℝ => tail s R x₀ uM t) =
          fun t => ENNReal.ofReal |M⁻¹| * tail s R x₀ u t := by
        funext t
        simpa only [uM] using tail_smul s R M⁻¹ x₀ u t
      rw [hpoint]
      exact eLpNorm_ennreal_const_mul _ ∞ (ENNReal.ofReal |M⁻¹|)
        ENNReal.ofReal_ne_top _ hTailStrong
    have hUnitTail : tailTimeNorm ∞ Iunit s 1 (0 : Space d) uUnit < ∞ := by
      rw [hTailEq, hTailMScale]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hTail
    have hUnitTailReal :
        (tailTimeNorm ∞ Iunit s 1 (0 : Space d) uUnit).toReal = TailVal / M := by
      rw [hTailEq, hTailMScale, ENNReal.toReal_mul]
      rw [ENNReal.toReal_ofReal (abs_nonneg (M⁻¹)), abs_of_pos (inv_pos.mpr hMpos)]
      dsimp [TailVal]
      rw [div_eq_mul_inv]
      ring
    obtain ⟨vUnit, hvUnit, hAEunit, hHolderUnit⟩ :=
      hUnit hKunit hUnitWeak
        htransUnit hUnitLocal hUnitTail
    obtain ⟨v, hv, hAE, hHolder⟩ := physicalHigher_pushforward t₀ x₀ hR hMpos O
      hDphysMeas hDunitMeas hpreD u vUnit hvUnit hAEunit hHolderUnit
    have hCoefficient : M * (C * (1 + (tailTimeNorm ∞ Iunit s 1 0 uUnit).toReal)) =
        C * (M + TailVal) := by
      rw [hUnitTailReal]
      field_simp [hMpos.ne']
    rw [hCoefficient] at hHolder
    exact ⟨v, hv, hAE, hHolder⟩

end MathLeanDirichletHeatKernelBounds.Internal.Interior
