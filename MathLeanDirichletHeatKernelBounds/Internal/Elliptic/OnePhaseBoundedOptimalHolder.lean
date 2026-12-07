/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.OnePhaseFreeBoundaryPhysicalBound
public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.OnePhasePositiveBallBoundHolder
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.HolderDistanceGluing
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.CappedZeroSetDistance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Optimal interior C^s control for bounded finite-interaction minima, using
actual free-boundary growth, positive-phase regularity and distance gluing. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open MeasureTheory Set Metric
open Variational
open scoped ENNReal

/-- A bounded continuous raw one-phase minimum has a uniform optimal C^s
bound on the half ball. Every analytic estimate used in the distance argument
is supplied by the actual minimum. -/
theorem onePhase_bounded_minimizer_raw_cs_exists
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ}
    (hs : 0 < s) (hs1 : s < 1) (hlower : 0 < lower)
    (hupper : lower ≤ upper) (M : ℝ) (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (K0 : Space d → Space d → ℝ≥0∞),
        IsEllipticKernel s lower upper (fun _ => K0) →
      (∀ x y a : Space d, K0 (x+a) (y+a) = K0 x y) →
      ∀ (D : Set (Space d)), IsOpen D → Bornology.IsBounded D →
      closedBall (0 : Space d) 1 ⊆ D →
      ∀ (u : InteractionLift d s D),
      (∀ z : InteractionLift d s D,
        (z : Space d → ℝ) =ᵐ[volume.restrict Dᶜ] (u : Space d → ℝ) →
        (∫ q in (Dᶜ ×ˢ Dᶜ)ᶜ, energyIntegrand (fun _ => K0) 0 u u q) +
          M * (volume (D ∩ {x | 0 < u x})).toReal ≤
        (∫ q in (Dᶜ ×ˢ Dᶜ)ᶜ, energyIntegrand (fun _ => K0) 0 z z q) +
          M * (volume (D ∩ {x | 0 < z x})).toReal) →
      (∀ x, 0 ≤ u x ∧ u x ≤ 1) → ContinuousOn (u : Space d → ℝ) D →
      ∀ x ∈ ball (0 : Space d) (1/2 : ℝ),
      ∀ y ∈ ball (0 : Space d) (1/2 : ℝ),
        |u x-u y| ≤ C*‖x-y‖^s := by
  classical
  obtain ⟨CM, hCM, hgrowthFactory⟩ :=
    onePhase_freeBoundary_physical_bound_exists hd hs hs1 hlower hupper M hM
  obtain ⟨rho, CH, hrho, hrhoSmall, hCH, hpositiveFactory⟩ :=
    onePhase_positive_ball_raw_holder_of_bound_exists hd hs hs1 hlower hupper
  let cap : ℝ := 1/256
  let A : ℝ := (cap^s)⁻¹ + CM*(16:ℝ)^s
  let B : ℝ := CH*A*(2:ℝ)^s
  let C : ℝ := B+2*A*(1+rho⁻¹)^s
  have hcap : 0 < cap := by norm_num [cap]
  have hA : 0 < A := by dsimp [A]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  have hAcap : (cap^s)⁻¹ ≤ A := by
    dsimp [A]
    exact le_add_of_nonneg_right (mul_nonneg hCM.le (Real.rpow_nonneg (by norm_num) _))
  have hACM : CM*(16:ℝ)^s ≤ A := by
    dsimp [A]
    exact le_add_of_nonneg_left (inv_nonneg.mpr (Real.rpow_nonneg hcap.le _))
  refine ⟨C, hC, ?_⟩
  intro K0 hK htrans D hD hbD hunit u hminimum hu hcont
  let Z : Set (Space d) :=
    (closedBall 0 (3/4:ℝ) ∩ {x | u x=0}) ∪ sphere 0 (3/4:ℝ)
  let delta : Space d → ℝ := fun x => min cap (infDist x Z)
  have hgeometry := capped_zero_set_distance_geometry hd (u : Space d → ℝ)
    (hcont.mono hunit) (fun x => (hu x).1)
  obtain ⟨hZcompact, hZnonempty, hdeltaNonneg, hdeltaCap, hdeltaLip, hinner⟩ := hgeometry
  have hdeltaStep (x y : Space d) : delta y ≤ delta x+dist x y := by
    have h := hdeltaLip y x
    have hh := le_abs_self (delta y-delta x)
    rw [dist_comm y x] at h
    linarith
  have hgrowth (x : Space d) (hx : x ∈ ball 0 (5/8:ℝ)) :
      |u x| ≤ A*(delta x)^s := by
    by_cases hsmall : delta x < cap
    · obtain ⟨z, hz, huzero, hdist⟩ := (hinner x hx).2.2 hsmall
      by_cases hzdelta : delta x=0
      · have hxz : x=z := dist_eq_zero.mp (hdist.trans hzdelta)
        rw [hxz, huzero, abs_zero]
        exact mul_nonneg hA.le (Real.rpow_nonneg (hdeltaNonneg z) _)
      · have hdeltaPos : 0 < delta x := lt_of_le_of_ne (hdeltaNonneg x) (Ne.symm hzdelta)
        let R : ℝ := 16*delta x
        have hR : 0 < R := by dsimp [R]; positivity
        have hRsmall : R ≤ (1/16:ℝ) := by
          have h := hdeltaCap x
          change delta x ≤ cap at h
          dsimp only [R,cap] at h ⊢
          linarith
        have hclosed : closedBall z R ⊆ closedBall (0 : Space d) 1 := by
          intro q hq
          apply mem_closedBall.mpr
          have hqdist := mem_closedBall.mp hq
          have hzdist := mem_closedBall.mp hz
          calc
            dist q 0 ≤ dist q z+dist z 0 := dist_triangle q z 0
            _ ≤ R+(3/4:ℝ) := add_le_add hqdist hzdist
            _ ≤ 1 := by linarith
        have hxR : x ∈ ball z (R/8) := by
          apply mem_ball.mpr
          rw [hdist]
          dsimp [R]
          linarith
        have hbound := hgrowthFactory D hD hbD K0 hK htrans u hminimum
          z R hR (hclosed.trans hunit) (hcont.mono (hclosed.trans hunit))
          (fun q => (hu q).1) huzero x hxR
        calc
          |u x| = u x := abs_of_nonneg (hu x).1
          _ ≤ CM*R^s := hbound
          _ = (CM*(16:ℝ)^s)*(delta x)^s := by
            dsimp [R]
            rw [Real.mul_rpow (by norm_num) (hdeltaNonneg x)]
            ring
          _ ≤ A*(delta x)^s :=
            mul_le_mul_of_nonneg_right hACM (Real.rpow_nonneg (hdeltaNonneg x) _)
    · have heq : delta x=cap := le_antisymm (hdeltaCap x) (le_of_not_gt hsmall)
      calc
        |u x| = u x := abs_of_nonneg (hu x).1
        _ ≤ 1 := (hu x).2
        _ = (cap^s)⁻¹*(delta x)^s := by
          rw [heq, inv_mul_cancel₀ (Real.rpow_pos_of_pos hcap s).ne']
        _ ≤ A*(delta x)^s :=
          mul_le_mul_of_nonneg_right hAcap (Real.rpow_nonneg (hdeltaNonneg x) _)
  have hhalfInner : ball (0 : Space d) (1/2:ℝ) ⊆ ball 0 (5/8:ℝ) :=
    ball_subset_ball (by norm_num)
  have hlocal (x y : Space d) (hx : x ∈ ball 0 (1/2:ℝ))
      (hy : y ∈ ball 0 (1/2:ℝ)) (hnear : dist x y < rho*delta x) :
      |u x-u y| ≤ B*(dist x y)^s := by
    have hdeltaPos : 0 < delta x := by
      have hdist0 : 0 ≤ dist x y := dist_nonneg
      by_contra hnot
      have hmul : rho*delta x ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hrho.le (le_of_not_gt hnot)
      linarith
    have hballInner : ball x (delta x) ⊆ ball (0 : Space d) (5/8:ℝ) := by
      intro q hq
      apply mem_ball.mpr
      have hqdist := mem_ball.mp hq
      have hxdist := mem_ball.mp hx
      have hcapx := hdeltaCap x
      change delta x ≤ cap at hcapx
      have htriangle := dist_triangle q x (0 : Space d)
      dsimp [cap] at hcapx
      linarith
    have hballD : ball x (delta x) ⊆ D := by
      intro q hq
      apply hunit
      apply ball_subset_closedBall
      exact ball_subset_ball (by norm_num : (3/4:ℝ) ≤ 1) ((hinner x (hhalfInner hx)).1 hq)
    have hpositive : ∀ᵐ q ∂volume.restrict (ball x (delta x)), 0 < u q := by
      filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with q hq
      exact (hinner x (hhalfInner hx)).2.1 q hq
    let H : ℝ := A*(2:ℝ)^s*(delta x)^s
    have hH : 0 ≤ H := by dsimp [H]; positivity
    have hlocalBound : ∀ᵐ q ∂volume.restrict (ball x (delta x)), |u q| ≤ H := by
      filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with q hq
      have hdq : delta q ≤ 2*delta x := by
        have hstep := hdeltaStep x q
        have hqdist := mem_ball.mp hq
        rw [dist_comm q x] at hqdist
        linarith
      calc
        |u q| ≤ A*(delta q)^s := hgrowth q (hballInner hq)
        _ ≤ A*(2*delta x)^s := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (hdeltaNonneg q) hdq hs.le) hA.le
        _ = H := by
          rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (hdeltaNonneg x)]
          dsimp [H]
          ring
    have hholder := hpositiveFactory K0 hK htrans D hD hbD M hM u hminimum
      (Filter.Eventually.of_forall fun q => (hu q).1) hcont x (delta x)
      hdeltaPos hballD hpositive H hH hlocalBound
    have hxc : x ∈ ball x (rho*delta x) := mem_ball_self (mul_pos hrho hdeltaPos)
    have hyc : y ∈ ball x (rho*delta x) := by
      apply mem_ball.mpr
      simpa only [dist_comm] using hnear
    have hcoef : CH*H*(‖x-y‖/delta x)^s = B*(dist x y)^s := by
      rw [Real.div_rpow (norm_nonneg _) (show 0 ≤ delta x from hdeltaNonneg x),
        dist_eq_norm]
      change CH*(A*(2:ℝ)^s*(delta x)^s)*(‖x-y‖^s/(delta x)^s) =
        (CH*A*(2:ℝ)^s)*‖x-y‖^s
      calc
        _ = (CH*A*(2:ℝ)^s)*‖x-y‖^s*((delta x)^s/(delta x)^s) := by ring
        _ = _ := by rw [div_self (Real.rpow_pos_of_pos hdeltaPos s).ne', mul_one]
    exact (hholder x hxc y hyc).trans_eq hcoef
  have hglue := holder_distance_gluing (ball (0 : Space d) (1/2:ℝ))
    (u : Space d → ℝ) delta hs ⟨hrho, hrhoSmall.trans (by norm_num)⟩ hA.le hB.le
    (fun x _ => hdeltaNonneg x) (fun x hx => hgrowth x (hhalfInner hx))
    (fun x y _ _ => hdeltaStep x y) hlocal
  intro x hx y hy
  simpa only [C, dist_eq_norm] using hglue x y hx hy

end MathLeanDirichletHeatKernelBounds.Internal
