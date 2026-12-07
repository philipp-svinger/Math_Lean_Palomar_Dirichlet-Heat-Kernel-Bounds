/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.BufferedBoundedAmbientEnergy
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.BufferCutoffTensorEquation
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.ExteriorTailForcingBounds
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.BallCutoffFarSource
import Mathlib.Tactic.Linarith

/-! A fixed spatial truncation for the parabolic boundary barrier argument. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open Filter MeasureTheory Metric Set
open scoped ENNReal ContDiff InnerProductSpace

/-- On a smaller cap, truncation to the fixed larger ball keeps the actual
tensor equation with its separated exterior forcing. The exterior forcing
is bounded uniformly in time by the original weighted tail. -/
theorem publicWeak_fixed_ball_cutoff_tensor_exists
    {d : ℕ} (hd : 0 < d) {s lower upper r R : ℝ} (hs : 0 < s)
    (hlower : 0 < lower) (hupper : lower ≤ upper) (hrR : r < R) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a b : ℝ)
      (D : Set (Space d)), D ⊆ ball (0 : Space d) r →
      ∀ (K : Kernel d), IsEllipticKernel s lower upper K →
      ∀ (u f : SpaceTime d → ℝ), IsWeakSolution s K (Ioo a b) D u f →
      ∀ (M T : ℝ), 0 ≤ M → 0 ≤ T →
      (∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict
        (Ioo a b ×ˢ ball (0 : Space d) R), |u z| ≤ M) →
      (∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioo a b),
        weightedTailNorm s (fun y => u (t, y)) ≤ ENNReal.ofReal T) →
      let U := ball (0 : Space d) R
      let w := ((univ : Set ℝ) ×ˢ U).indicator u
      let F : SpaceTime d → ℝ := fun z => ∫ y in Uᶜ, u (z.1, y) * (K z.1 z.2 y).toReal
      AEStronglyMeasurable w (volume.restrict (Ioo a b ×ˢ univ)) ∧
        MemLp w 2 (volume.restrict (Ioo a b ×ˢ D)) ∧
        (∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict (Ioo a b ×ˢ univ), |w z| ≤ M) ∧
        (∫⁻ t in Ioo a b, fractionalEnergy s D univ (fun x => w (t, x))) < ⊤ ∧
        (∫⁻ t in Ioo a b, weightedTailNorm s (fun x => w (t, x))) < ⊤ ∧
        AEMeasurable F (volume.restrict (Ioo a b ×ˢ D)) ∧
        (∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioo a b), ∀ x ∈ D, |F (t, x)| ≤ C * T) ∧
        ∃ k : ℝ → Lp ℝ 2 (volume.restrict D),
          Integrable k (volume.restrict (Ioo a b)) ∧
          (∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioo a b),
            (k t : Space d → ℝ) =ᵐ[volume.restrict D] (fun x => F (t, x))) ∧
        ∀ (η : ℝ → ℝ), ContDiff ℝ ∞ η → HasCompactSupport η →
          tsupport η ⊆ Ioo a b → ∀ p : HsZero d s D,
          -(∫ t in Ioo a b, deriv η t * ∫ x in D, w (t, x) * energyTestRep p x) +
            (∫ t in Ioo a b, η t * energyForm K t (fun x => w (t, x)) (energyTestRep p)) =
            (∫ t in Ioo a b, η t * ∫ x in D, F (t, x) * energyTestRep p x) +
              ∫ t in Ioo a b, η t * ∫ x in D, f (t, x) * energyTestRep p x := by
  let B := ball (0 : Space d) r
  let U := ball (0 : Space d) R
  have hSep (x : Space d) (hx : x ∈ B) (y : Space d) (hy : y ∈ Uᶜ) : R - r ≤ ‖x - y‖ := by
    have hx' : ‖x‖ < r := by simpa only [B, mem_ball, dist_zero_right] using hx
    have hy' : R ≤ ‖y‖ := by
      simpa only [U, mem_compl_iff, mem_ball, dist_zero_right, not_lt] using hy
    have htri := norm_add_le (y - x) x
    rw [sub_add_cancel, norm_sub_rev y x] at htri
    linarith only [hx', hy', htri]
  obtain ⟨C, hC, hSource⟩ := separated_exterior_tail_forcing_bounds hd s lower upper hs
    hlower hupper B U isBounded_ball measurableSet_ball measurableSet_ball (R - r)
    (sub_pos.mpr hrR) hSep
  refine ⟨C, hC, ?_⟩
  intro a b D hDB K hK u f hu M T hM hT hAbs hTail
  have hDU : closure D ⊆ U :=
    (closure_minimal (hDB.trans ball_subset_closedBall) isClosed_closedBall).trans
      (closedBall_subset_ball hrR)
  have hDsubU : D ⊆ U := hDB.trans (ball_subset_ball hrR.le)
  have hE := publicWeak_interaction_ball_finite_of_bounded hs hDsubU hu hAbs
  obtain ⟨hwm, hwL2, hwEnergy, hwTail, k, hk, hkRep, _, hTensor⟩ :=
    publicWeak_bufferCutoff_tensor_equation hd hs hu isOpen_ball hDU hE hK hlower hupper
  let I := Ioo a b
  let S := (univ : Set ℝ) ×ˢ U
  let w := S.indicator u
  let F : SpaceTime d → ℝ := fun z => ∫ y in Uᶜ, u (z.1, y) * (K z.1 z.2 y).toReal
  have hS : MeasurableSet S := MeasurableSet.univ.prod measurableSet_ball
  have hSubM : ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict (I ×ˢ univ),
      z ∈ S → |u z| ≤ M := by
    apply (ae_restrict_iff' hS).mp
    rw [Measure.restrict_restrict hS, show S ∩ (I ×ˢ univ) = I ×ˢ U by
      rw [show S = (univ : Set ℝ) ×ˢ U from rfl, prod_inter_prod, univ_inter, inter_univ]]
    exact hAbs
  have hwBound : ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict (I ×ˢ univ), |w z| ≤ M := by
    filter_upwards [hSubM] with z hz
    by_cases h : z ∈ S
    · simpa only [w, indicator_of_mem h] using hz h
    · simpa only [w, indicator_of_notMem h, abs_zero] using hM
  have huM := hu.2.2.2.1.aemeasurable
  have hFmeas : AEMeasurable F (volume.restrict (I ×ˢ D)) := by
    simpa only [F, separatedTailSource, one_mul] using
      separatedTailSource_aemeasurable I D U K hK.1 (fun _ => 1) measurable_const u huM
  have hUSec := ae_slices_of_ae_spacetime_restrict huM.ae_eq_mk
  have hFBound : ∀ᵐ t ∂(volume : Measure ℝ).restrict I, ∀ x ∈ D, |F (t, x)| ≤ C * T := by
    filter_upwards [hUSec, hTail] with t ht hTail'
    have hMeas : AEMeasurable (fun y => u (t, y)) (volume : Measure (Space d)) := by
      have hm : AEMeasurable (fun y : Space d => huM.mk u (t, y)) volume :=
        (huM.measurable_mk.comp (measurable_const.prodMk measurable_id)).aemeasurable
      apply hm.congr
      simpa only [Measure.restrict_univ] using (Filter.EventuallyEq.symm ht)
    have hFin := hTail'.trans_lt ENNReal.ofReal_lt_top
    have hBound := (hSource K hK t (fun y => u (t, y)) hMeas.restrict hFin).2.1
    have hBudget : (weightedTailNorm s (fun y => u (t, y))).toReal ≤ T := by
      have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hTail'
      rwa [ENNReal.toReal_ofReal hT] at h
    intro x hx
    have hFt : |2 * F (t, x)| ≤ C * (weightedTailNorm s (fun y => u (t, y))).toReal :=
      hBound x (hDB hx)
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hFt
    exact (le_mul_of_one_le_left (abs_nonneg _) (by norm_num)).trans
      (hFt.trans (mul_le_mul_of_nonneg_left hBudget hC.le))
  refine ⟨hwm, hwL2, hwBound, hwEnergy, hwTail, hFmeas, hFBound, k, hk, hkRep, ?_⟩
  intro η hη hc hηI p
  have hEq := hTensor η hη hc hηI p
  have hkEq : (∫ t in I, η t * ⟪k t, HsZero.toL2Domain s D p⟫_ℝ) =
      ∫ t in I, η t * ∫ x in D, F (t, x) * energyTestRep p x := by
    apply integral_congr_ae
    filter_upwards [hkRep] with t ht
    exact congrArg (fun z : ℝ => η t * z)
      (domainL2_energyTest_pairing hu.2.1.measurableSet (k t) (fun x => F (t, x)) ht p).2
  rwa [hkEq] at hEq

end MathLeanDirichletHeatKernelBounds.Internal.Variational
