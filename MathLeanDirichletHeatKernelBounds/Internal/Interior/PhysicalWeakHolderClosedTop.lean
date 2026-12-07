/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Interior.UnitWeakHolderClosedTop
import MathLeanDirichletHeatKernelBounds.Internal.Interior.AffineTailAE
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.KernelScaling
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.ParabolicChangeOfVariables
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.WeakSolutionTransport
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Physical transport of the bounded unforced weak-solution Hölder representative
to the proper quarter-time cylinder including its top face. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open MeasureTheory Metric Set
open MathLeanDirichletHeatKernelBounds.Internal
open MathLeanDirichletHeatKernelBounds.Internal.Variational
open scoped ENNReal

private theorem holder_timeAffine_preimage_scaled_interval
    (t₀ R s a : ℝ) (hR : 0 < R) :
    timeAffine t₀ R s hR ⁻¹' Ioo (t₀ - a * R ^ (2 * s)) t₀ =
      Ioo (-a) 0 := by
  rw [timeAffine_preimage_Ioo]
  have hRpow : 0 < R ^ (2 * s) := Real.rpow_pos_of_pos hR _
  have hleft : (timeAffine t₀ R s hR).symm
      (t₀ - a * R ^ (2 * s)) = -a := by
    rw [timeAffine_symm_apply]
    field_simp [hRpow.ne']
    ring
  have hright : (timeAffine t₀ R s hR).symm t₀ = 0 := by
    simp only [timeAffine_symm_apply, sub_self, mul_zero]
  rw [hleft, hright]

private theorem holder_timeAffine_preimage_scaled_Ioc_interval
    (t₀ R s a : ℝ) (hR : 0 < R) :
    timeAffine t₀ R s hR ⁻¹' Ioc (t₀ - a * R ^ (2 * s)) t₀ =
      Ioc (-a) 0 := by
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

/-- Data-only Hölder constants on the proper physical quarter-time,
quarter-space cylinder closed at the top, for the actual bounded unforced weak
solution with its original finite extended infinity-tail norm at radius R/2. -/
theorem publicWeak_physical_bounded_parabolic_holder_closedTop_exists
    {d : ℕ} (hd : 0 < d) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (lambda Lambda : ℝ) (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda) :
    ∃ beta C : ℝ, 0 < beta ∧ beta < min 1 (2 * s) ∧ 0 < C ∧
      ∀ t₀ : ℝ, ∀ x₀ : Space d, ∀ R : ℝ, 0 < R →
      ∀ K : Kernel d, IsEllipticKernel s lambda Lambda K →
      ∀ u : SpaceTime d → ℝ,
        IsWeakSolution s K (Ioo (t₀ - R ^ (2 * s)) t₀)
          (ball x₀ R) u (fun _ => 0) →
        tailTimeNorm ∞ (Ioo (t₀ - R ^ (2 * s)) t₀) s (R / 2) x₀ u < ∞ →
      ∀ A : ℝ, 0 ≤ A →
        (∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict
          (Ioo (t₀ - R ^ (2 * s)) t₀ ×ˢ ball x₀ R), |u z| ≤ A) →
        ∃ v : {z : SpaceTime d // z ∈
            Ioc (t₀ - (1 / 4 : ℝ) * R ^ (2 * s)) t₀ ×ˢ ball x₀ (R / 4)} → ℝ,
          Continuous v ∧
          (∀ᵐ z : {z : SpaceTime d // z ∈
              Ioc (t₀ - (1 / 4 : ℝ) * R ^ (2 * s)) t₀ ×ˢ ball x₀ (R / 4)} ∂
            (volume : Measure (SpaceTime d)).comap
              (Subtype.val : {z : SpaceTime d // z ∈
                Ioc (t₀ - (1 / 4 : ℝ) * R ^ (2 * s)) t₀ ×ˢ
                  ball x₀ (R / 4)} → SpaceTime d),
            u z.val = v z) ∧
          ∀ z w : {z : SpaceTime d // z ∈
            Ioc (t₀ - (1 / 4 : ℝ) * R ^ (2 * s)) t₀ ×ˢ ball x₀ (R / 4)},
            |v z - v w| ≤ C *
              ((‖z.val.2 - w.val.2‖ / R) ^ beta +
                (|z.val.1 - w.val.1| / R ^ (2 * s)) ^ (beta / (2 * s))) *
              (A + (tailTimeNorm ∞ (Ioo (t₀ - R ^ (2 * s)) t₀)
                s (R / 2) x₀ u).toReal) := by
  obtain ⟨beta, C, hbeta, hbetaCap, hC, hUnit⟩ :=
    publicWeak_unit_bounded_parabolic_holder_closedTop_exists
      hd hs0 hs1 lambda Lambda hlambda hLambda
  refine ⟨beta, C, hbeta, hbetaCap, hC, ?_⟩
  intro t₀ x₀ R hR K hK u hweak hTail A hA hLocal
  let I : Set ℝ := Ioo (t₀ - R ^ (2 * s)) t₀
  let B : Set (Space d) := ball x₀ R
  let Q : Set (SpaceTime d) := I ×ˢ B
  let Iunit : Set ℝ := Ioo (-1) 0
  let Bunit : Set (Space d) := ball (0 : Space d) 1
  let Qunit : Set (SpaceTime d) := Iunit ×ˢ Bunit
  let Dphys : Set (SpaceTime d) :=
    Ioc (t₀ - (1 / 4 : ℝ) * R ^ (2 * s)) t₀ ×ˢ ball x₀ (R / 4)
  let Dunit : Set (SpaceTime d) :=
    Ioc (-(1 / 4 : ℝ)) 0 ×ˢ ball (0 : Space d) (1 / 4)
  let O : Space d ≃ₗᵢ[ℝ] Space d := LinearIsometryEquiv.refl ℝ (Space d)
  let T : ℝ ≃ₜ ℝ := timeAffine t₀ R s hR
  let S : Space d ≃ₜ Space d := spatialAffine x₀ R hR O
  let P : SpaceTime d ≃ₜ SpaceTime d := spacetimeAffine t₀ x₀ R s hR O
  let uUnit : SpaceTime d → ℝ := fun z => u (P z)
  have hImeas : MeasurableSet I := measurableSet_Ioo
  have hDphysMeas : MeasurableSet Dphys :=
    measurableSet_Ioc.prod measurableSet_ball
  have hDunitMeas : MeasurableSet Dunit :=
    measurableSet_Ioc.prod measurableSet_ball
  have hIpre : T ⁻¹' I = Iunit := by
    simpa only [I, Iunit, T, one_mul] using
      holder_timeAffine_preimage_scaled_interval t₀ R s 1 hR
  have hcenter : spatialAffine x₀ R hR O (0 : Space d) = x₀ := by
    simp [spatialAffine_apply]
  have hballPre (a : ℝ) :
      S ⁻¹' ball x₀ (R * a) = ball (0 : Space d) a := by
    have h := spatialAffine_preimage_ball x₀ R hR O (0 : Space d) a
    rw [hcenter] at h
    exact h
  have hBpre : S ⁻¹' B = Bunit := by
    simpa only [B, Bunit, mul_one] using hballPre 1
  have hpreProd (J : Set ℝ) (E : Set (Space d)) :
      P ⁻¹' (J ×ˢ E) = (T ⁻¹' J) ×ˢ (S ⁻¹' E) := by
    ext z
    rcases z with ⟨t, x⟩
    rfl
  have hpreQ : P ⁻¹' Q = Qunit := by
    calc
      P ⁻¹' Q = (T ⁻¹' I) ×ˢ (S ⁻¹' B) := hpreProd I B
      _ = Qunit := by rw [hIpre, hBpre]
  have hpreD : P ⁻¹' Dphys = Dunit := by
    change P ⁻¹' (Ioc (t₀ - (1 / 4 : ℝ) * R ^ (2 * s)) t₀ ×ˢ
      ball x₀ (R / 4)) = Dunit
    rw [hpreProd]
    have ht : T ⁻¹' Ioc (t₀ - (1 / 4 : ℝ) * R ^ (2 * s)) t₀ =
        Ioc (-(1 / 4 : ℝ)) 0 :=
      holder_timeAffine_preimage_scaled_Ioc_interval t₀ R s (1 / 4) hR
    have hb : S ⁻¹' ball x₀ (R / 4) = ball (0 : Space d) (1 / 4) := by
      simpa only [mul_one_div] using hballPre (1 / 4)
    rw [ht, hb]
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
  have hLocalPull := spacetimeAffine_ae_pull t₀ x₀ R s hR O Q hLocal
  rw [hpreQ] at hLocalPull
  have hUnitLocal : ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict Qunit,
      |uUnit z| ≤ A := hLocalPull
  have hTailAffine := tailTimeNorm_spacetimeAffine_of_ae_eq_measurable
    hd hs0 ∞ I hImeas u (hweakMeas.mk u)
    hweakMeas.ae_eq_mk hweakMeas.measurable_mk
    t₀ x₀ R hR O (0 : Space d) (1 / 2 : ℝ) (by norm_num)
  have hTailEq : tailTimeNorm ∞ Iunit s (1 / 2) (0 : Space d) uUnit =
      tailTimeNorm ∞ I s (R / 2) x₀ u := by
    have h := hTailAffine.2
    change tailTimeNorm ∞ (T ⁻¹' I) s (1 / 2) (0 : Space d) uUnit = _ at h
    rw [hIpre] at h
    simpa only [invExponent_top, mul_zero, Real.rpow_zero, ENNReal.ofReal_one,
      one_mul, mul_one_div, hcenter] using h
  have hUnitTail : tailTimeNorm ∞ Iunit s (1 / 2) (0 : Space d) uUnit < ∞ := by
    rw [hTailEq]
    exact hTail
  obtain ⟨vUnit, hvUnit, _hHolderUnit, hAEunit, hPairUnit⟩ :=
    hUnit (rescaleKernel K s t₀ x₀ R hR O) hKunit uUnit hUnitWeak
      hUnitTail A hA hUnitLocal
  -- The representative is composed with the literal inverse on the proper subtype.
  have hFmem (z : Dphys) : P.symm z.val ∈ Dunit := by
    rw [← hpreD]
    change P (P.symm z.val) ∈ Dphys
    rw [P.apply_symm_apply]
    exact z.property
  let F : Dphys → Dunit := fun z => ⟨P.symm z.val, hFmem z⟩
  have hFcont : Continuous F :=
    (P.symm.continuous.comp continuous_subtypeVal).subtype_mk hFmem
  let v : Dphys → ℝ := fun z => vUnit (F z)
  have hv : Continuous v := hvUnit.comp hFcont
  -- Use a membership-indexed ambient predicate, without extending vUnit.
  have hAEunitAmbient :
      ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict Dunit,
        ∀ hz : z ∈ Dunit, uUnit z = vUnit ⟨z, hz⟩ := by
    apply (ae_restrict_iff_subtype hDunitMeas).mpr
    filter_upwards [hAEunit] with z hz
    intro hzMem
    exact hz
  have hAEpre : ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict (P ⁻¹' Dphys),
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
    change u (P (P.symm z)) = v ⟨z, hzMem⟩ at h
    rw [P.apply_symm_apply] at h
    exact h
  have hAEphys : ∀ᵐ z : Dphys ∂(volume : Measure (SpaceTime d)).comap
      (Subtype.val : Dphys → SpaceTime d), u z.val = v z := by
    have h := (ae_restrict_iff_subtype hDphysMeas).mp hAEphysAmbient
    filter_upwards [h] with z hz
    exact hz z.property
  have hSpace (z w : SpaceTime d) :
      ‖(P.symm z).2 - (P.symm w).2‖ = ‖z.2 - w.2‖ / R := by
    change ‖S.symm z.2 - S.symm w.2‖ = ‖z.2 - w.2‖ / R
    apply (eq_div_iff hR.ne').mpr
    have h := spatialAffine_dist x₀ R hR O (S.symm z.2) (S.symm w.2)
    change dist (S (S.symm z.2)) (S (S.symm w.2)) =
      R * dist (S.symm z.2) (S.symm w.2) at h
    rw [S.apply_symm_apply, S.apply_symm_apply] at h
    simpa only [dist_eq_norm, mul_comm] using h.symm
  have hTime (z w : SpaceTime d) :
      |(P.symm z).1 - (P.symm w).1| = |z.1 - w.1| / R ^ (2 * s) := by
    change |T.symm z.1 - T.symm w.1| = _
    rw [timeAffine_symm_apply, timeAffine_symm_apply]
    have heq : (R ^ (2 * s))⁻¹ * (z.1 - t₀) -
        (R ^ (2 * s))⁻¹ * (w.1 - t₀) =
        (R ^ (2 * s))⁻¹ * (z.1 - w.1) := by ring
    rw [heq, abs_mul, abs_of_pos (inv_pos.mpr (Real.rpow_pos_of_pos hR _))]
    exact (mul_comm _ _).trans (div_eq_mul_inv _ _).symm
  refine ⟨v, hv, hAEphys, ?_⟩
  intro z w
  have h := hPairUnit (F z) (F w)
  change |v z - v w| ≤ C *
    (‖(P.symm z.val).2 - (P.symm w.val).2‖ ^ beta +
      |(P.symm z.val).1 - (P.symm w.val).1| ^ (beta / (2 * s))) *
      (A + (tailTimeNorm ∞ Iunit s (1 / 2) (0 : Space d) uUnit).toReal) at h
  rw [hSpace, hTime, hTailEq] at h
  exact h

end MathLeanDirichletHeatKernelBounds.Internal.Interior
