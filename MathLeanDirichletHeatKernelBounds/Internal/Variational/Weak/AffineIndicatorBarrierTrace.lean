/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.EllipticLift
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.ExteriorIndicator
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.MeasureBasics

/-! The actual affine-time trace and exterior order of a separated-indicator
barrier built from the stationary elliptic exterior solution. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set
open scoped ENNReal
open MathLeanDirichletHeatKernelBounds.Internal

/-- The affine barrier made from the actual stationary elliptic solution with
separated indicator data has a continuous, genuine all-time interior `L²`
trace starting at zero, and lies below the exterior indicator almost
everywhere on the exterior cylinder. -/
theorem elliptic_exterior_indicator_affine_barrier_trace_data
    {d : ℕ} (hd : 0 < d) {s lambda Lambda a b kappa : ℝ}
    (hs : 0 < s) (hs1 : s < 1) (_hab : a < b)
    (D B : Set (Space d)) (hD : IsOpen D) (hB : MeasurableSet B)
    (hDbounded : Bornology.IsBounded D) (hBbounded : Bornology.IsBounded B)
    (delta : ℝ) (hdelta : 0 < delta)
    (hsep : ∀ x ∈ D, ∀ y ∈ B, delta ≤ ‖x - y‖)
    (K0 : Space d → Space d → ℝ≥0∞)
    (hK : IsEllipticKernel s lambda Lambda (fun _ => K0))
    (hlambda : 0 < lambda) (hlambdaLambda : lambda ≤ Lambda)
    (hkappa : 0 ≤ kappa) (hkappa_time : kappa * (b - a) ≤ (1 / 2 : ℝ)) :
    let g : InteractionLift d s D :=
      separatedIndicator_interactionLift hd ⟨hs, hs1⟩ D B hD.measurableSet hB
        hDbounded hBbounded delta hdelta hsep
    let psi : Space d → ℝ := elliptic_exterior_solution hd hs hs1 D hD hDbounded
      hK hlambda hlambdaLambda 0 (0 : HsZero d s D →L[ℝ] ℝ) g
    let p : SpaceTime d → ℝ := fun z =>
      kappa * (z.1 - a) * psi z.2 + (1 / 2 : ℝ) * B.indicator (fun _ => 1) z.2
    ∃ h : ℝ → Lp ℝ 2 (volume.restrict D),
      ContinuousOn h (Icc a b) ∧ h a = 0 ∧
      (∀ t, ∃ hm : MemLp (fun x => p (t, x)) 2 (volume.restrict D),
        hm.toLp (fun x => p (t, x)) = h t) ∧
      p ≤ᵐ[volume.restrict (Icc a b ×ˢ Dᶜ)]
        (fun z => B.indicator (fun _ => 1) z.2) := by
  classical
  let g : InteractionLift d s D :=
    separatedIndicator_interactionLift hd ⟨hs, hs1⟩ D B hD.measurableSet hB
      hDbounded hBbounded delta hdelta hsep
  let psi : Space d → ℝ := elliptic_exterior_solution hd hs hs1 D hD hDbounded
    hK hlambda hlambdaLambda 0 (0 : HsZero d s D →L[ℝ] ℝ) g
  let p : SpaceTime d → ℝ := fun z =>
    kappa * (z.1 - a) * psi z.2 + (1 / 2 : ℝ) * B.indicator (fun _ => 1) z.2
  have hgFun : (g : Space d → ℝ) = B.indicator (fun _ => (1 : ℝ)) := by
    simpa only [g] using
      (separatedIndicator_interactionLift_apply hd ⟨hs, hs1⟩ D B
        hD.measurableSet hB hDbounded hBbounded delta hdelta hsep)
  have hpsiMem : MemLp psi 2 (volume.restrict D) := by
    change MemLp (elliptic_exterior_solution hd hs hs1 D hD hDbounded hK
      hlambda hlambdaLambda 0 (0 : HsZero d s D →L[ℝ] ℝ) g) 2
      (volume.restrict D)
    rw [← elliptic_exterior_solution_lift_toFun hd hs hs1 D hD hDbounded hK
      hlambda hlambdaLambda 0 (0 : HsZero d s D →L[ℝ] ℝ) g]
    exact (elliptic_exterior_solution_lift hd hs hs1 D hD hDbounded hK
      hlambda hlambdaLambda 0 (0 : HsZero d s D →L[ℝ] ℝ) g).localEnergy.2.1
  have hpsiExterior : psi =ᵐ[volume.restrict Dᶜ] (g : Space d → ℝ) := by
    simpa only [psi] using
      (elliptic_exterior_solution_exterior_ae hd hs hs1 D hD hDbounded hK
        hlambda hlambdaLambda 0 (0 : HsZero d s D →L[ℝ] ℝ) g)
  let psiD : Lp ℝ 2 (volume.restrict D) := hpsiMem.toLp psi
  let h : ℝ → Lp ℝ 2 (volume.restrict D) := fun t =>
    (kappa * (t - a)) • psiD
  have hcontinuous : ContinuousOn h (Icc a b) := by
    dsimp only [h]
    exact (continuous_const.mul (continuous_id.sub continuous_const)).continuousOn.smul
      continuousOn_const
  have hinitial : h a = 0 := by
    simp [h]
  have hsections : ∀ t,
      ∃ hm : MemLp (fun x => p (t, x)) 2 (volume.restrict D),
        hm.toLp (fun x => p (t, x)) = h t := by
    intro t
    let c : ℝ := kappa * (t - a)
    let hm : MemLp (fun x => c * psi x) 2 (volume.restrict D) :=
      hpsiMem.const_smul c
    have hpAe : (fun x => p (t, x)) =ᵐ[volume.restrict D]
        (fun x => c * psi x) := by
      filter_upwards [ae_restrict_mem hD.measurableSet] with x hxD
      have hxB : x ∉ B := by
        intro hx
        have hzero : delta ≤ (0 : ℝ) := by simpa using hsep x hxD x hx
        exact (not_le_of_gt hdelta) hzero
      simp [p, c, hxB, Set.indicator]
    let hmP : MemLp (fun x => p (t, x)) 2 (volume.restrict D) :=
      (memLp_congr_ae hpAe).2 hm
    have hcanon : hmP.toLp (fun x => p (t, x)) = h t := by
      calc
        hmP.toLp (fun x => p (t, x)) = hm.toLp (fun x => c * psi x) := by
          apply Lp.ext
          filter_upwards [hmP.coeFn_toLp, hm.coeFn_toLp, hpAe] with x hp hq heq
          exact hp.trans (heq.trans hq.symm)
        _ = c • psiD := by
          change (hpsiMem.const_smul c).toLp (fun x => c * psi x) =
            c • hpsiMem.toLp psi
          rfl
        _ = h t := rfl
    exact ⟨hmP, hcanon⟩
  have hpsiExteriorProd : (fun z : SpaceTime d => psi z.2) =ᵐ[
      volume.restrict (Icc a b ×ˢ Dᶜ)] (fun z => g z.2) := by
    rw [spacetime_restrict_eq_prod (Icc a b) Dᶜ]
    exact Measure.quasiMeasurePreserving_snd.ae hpsiExterior
  have hexterior : p ≤ᵐ[volume.restrict (Icc a b ×ˢ Dᶜ)]
      (fun z => B.indicator (fun _ => 1) z.2) := by
    filter_upwards [hpsiExteriorProd,
      ae_restrict_mem (measurableSet_Icc.prod hD.measurableSet.compl)] with z hz hzI
    have hpsiB : psi z.2 = B.indicator (fun _ => (1 : ℝ)) z.2 :=
      hz.trans (congrFun hgFun z.2)
    have hcHalf : kappa * (z.1 - a) ≤ (1 / 2 : ℝ) :=
      (mul_le_mul_of_nonneg_left (sub_le_sub_right hzI.1.2 a) hkappa).trans hkappa_time
    by_cases hzB : z.2 ∈ B
    · simp only [p, hpsiB, indicator_of_mem hzB, mul_one]
      linarith
    · simp only [p, hpsiB, indicator_of_notMem hzB, mul_zero, add_zero, le_refl]
  exact ⟨h, hcontinuous, hinitial, hsections, hexterior⟩

end MathLeanDirichletHeatKernelBounds.Internal.Variational
