/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.OnePhaseHarmonicReplacementGap
public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.InteractionLiftMaximumPrinciple
public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.StationaryPhysicalTailBound
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.TailRadiusComparison
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A zero of a continuous nonnegative supersolution forces its exterior tail
to vanish. Harmonic replacement and ordered comparison retain the supersolution
inequality; no zero-forcing equation for the original function is assumed.
This is a finite full-interaction helper for the final weak-Harnack contradiction
in Ros-Oton--Weidner, main.tex1192--1202. -/

@[expose] public section
noncomputable section
namespace MathLeanDirichletHeatKernelBounds.Internal
open MeasureTheory Set Metric
open Variational Elliptic
open scoped ENNReal

private theorem ae_zero_outside_ball_of_tail_zero
    {d : ℕ} (s : ℝ) (x₀ : Space d) {R : ℝ} (hR : 0 < R)
    (u : Space d → ℝ) (hu : AEMeasurable u volume)
    (htail : tail s R x₀ (fun z : SpaceTime d => u z.2) 0 = 0) :
    ∀ᵐ x ∂(volume : Measure (Space d)).restrict (ball x₀ R)ᶜ, u x = 0 := by
  have hcoeff : ENNReal.ofReal (R ^ (2 * s)) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hR _)).ne'
  have hInt : (∫⁻ x in (ball x₀ R)ᶜ,
      ENNReal.ofReal (|u x| / ‖x - x₀‖ ^ ((d : ℝ) + 2 * s))) = 0 := by
    exact (mul_eq_zero.mp htail).resolve_left hcoeff
  have huabs : AEMeasurable (fun x => |u x|) volume := by
    simpa only [Real.norm_eq_abs] using hu.norm
  have hdenMeas : Measurable (fun x : Space d => ‖x - x₀‖ ^ ((d : ℝ) + 2 * s)) := by
    fun_prop
  have hF := (huabs.div hdenMeas.aemeasurable).ennreal_ofReal
  have hzero := (lintegral_eq_zero_iff' hF.restrict).mp hInt
  filter_upwards [hzero, ae_restrict_mem measurableSet_ball.compl] with x hx hxout
  have hdist : R ≤ ‖x - x₀‖ := by
    simpa only [mem_compl_iff, mem_ball, dist_eq_norm, not_lt] using hxout
  have hden : 0 < ‖x - x₀‖ ^ ((d : ℝ) + 2 * s) :=
    Real.rpow_pos_of_pos (hR.trans_le hdist) _
  have hnonpos : |u x| / ‖x - x₀‖ ^ ((d : ℝ) + 2 * s) ≤ 0 :=
    ENNReal.ofReal_eq_zero.mp hx
  apply abs_nonpos_iff.mp
  simpa only [zero_mul] using (div_le_iff₀ hden).mp hnonpos

/-- The actual supersolution inequality, global AE nonnegativity and a zero
of the continuous representative imply zero tail, hence AE zero exterior data.
The harmonic replacement is constructed inside the proof. -/
theorem stationary_supersolution_tail_eq_zero_of_zero
    {d : ℕ} (hd : 0 < d) {s lambda Lambda : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1)
    (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda)
    (K0 : Space d → Space d → ℝ≥0∞)
    (hK : IsEllipticKernel s lambda Lambda (fun _ : ℝ => K0))
    (x₀ : Space d) (R : ℝ) (hR : 0 < R)
    (u : InteractionLift d s (ball x₀ R))
    (hu : ∀ᵐ x ∂(volume : Measure (Space d)), 0 ≤ u x)
    (hcont : ContinuousOn (u : Space d → ℝ) (ball x₀ R))
    (hzero : u x₀ = 0)
    (hsuper : ∀ p : HsZero d s (ball x₀ R),
      (∀ᵐ x ∂(volume : Measure (Space d)),
        0 ≤ (Hs.toL2 s (p : Hs d s) : Space d → ℝ) x) →
      0 ≤ energyForm (fun _ : ℝ => K0) 0 u (Hs.toL2 s (p : Hs d s))) :
    tail s R x₀ (fun z : SpaceTime d => u z.2) 0 = 0 ∧
      ∀ᵐ x ∂(volume : Measure (Space d)).restrict (ball x₀ R)ᶜ, u x = 0 := by
  obtain ⟨v, w, hext, _hdiff, _hw, hform, _hgap, _hgapB⟩ :=
    exists_interactionLift_harmonicReplacement hd hs0 hs1 hK hlambda hLambda 0
      (ball x₀ R) (ball x₀ R) isOpen_ball isBounded_ball
      isOpen_ball isBounded_ball (Subset.rfl) u
  have hvExt : ∀ᵐ x ∂(volume : Measure (Space d)).restrict (ball x₀ R)ᶜ,
      0 ≤ v x := by
    filter_upwards [hext, ae_restrict_of_ae hu] with x hx hux
    rw [hx]
    exact hux
  have hv := interactionLift_nonnegative_of_harmonic hd hs0 hK hlambda hLambda 0
    (ball x₀ R) isOpen_ball isBounded_ball v hvExt hform
  have hvu : (v : Space d → ℝ) ≤ᵐ[volume] (u : Space d → ℝ) :=
    orderedElliptic_comparison hd hs0 (ball x₀ R) isOpen_ball isBounded_ball
      hK hlambda hLambda 0 v u v.localEnergy u.localEnergy hext.le
      (0 : HsZero d s (ball x₀ R) →L[ℝ] ℝ) 0
      (by intro p _hp; rfl)
      (by
        intro p _hp
        have heq : energyForm (fun _ : ℝ => K0) 0 v (energyTestRep p) = 0 :=
          (energyForm_congr_ae _ _ Filter.EventuallyEq.rfl
            (energyTestRep_spec isOpen_ball.measurableSet p).1).trans (hform p)
        simpa only [_root_.zero_apply] using heq.le)
      (by
        intro p hp
        have heq := energyForm_congr_ae (fun _ : ℝ => K0) 0
          (Filter.EventuallyEq.rfl (f := (u : Space d → ℝ)))
          (energyTestRep_spec isOpen_ball.measurableSet p).1
        simpa only [_root_.zero_apply, heq] using hsuper p hp)
  obtain ⟨C, hC, htailFactory⟩ :=
    elliptic_stationary_physical_positive_tail_bound_exists hd hs0 hs1 hlambda hLambda
  have hphysical := htailFactory x₀ (7 * R / 16) (by positivity) K0 hK
  rw [show 16 * (7 * R / 16) / 7 = R by ring,
    show (7 * R / 16) / 8 = 7 * R / 128 by ring] at hphysical
  obtain ⟨hfinite, hbound⟩ := hphysical v hform hv
  let T : ℝ := (tail s (7 * R / 128) x₀
    (fun z : SpaceTime d => v z.2) 0).toReal
  have hsmall : 0 < 7 * R / 128 := by positivity
  have hsmallR : 7 * R / 128 ≤ R := by linarith only [hR]
  have hboundU : ∀ᵐ x ∂(volume : Measure (Space d)).restrict
      (ball x₀ (7 * R / 128)), T ≤ C * u x := by
    filter_upwards [hbound, ae_restrict_of_ae hvu] with x hx hvux
    exact hx.trans (mul_le_mul_of_nonneg_left hvux hC.le)
  have hcontSmall := hcont.mono (ball_subset_ball hsmallR)
  have hmax : (fun x : Space d => max T (C * u x)) =ᵐ[
      (volume : Measure (Space d)).restrict (ball x₀ (7 * R / 128))]
      (fun x => C * u x) := by
    filter_upwards [hboundU] with x hx
    exact max_eq_right hx
  have hevery := Measure.eqOn_open_of_ae_eq hmax isOpen_ball
    (continuousOn_const.sup (hcontSmall.const_mul C)) (hcontSmall.const_mul C)
  have hTnonpos : T ≤ 0 := by
    simpa only [hzero, mul_zero] using
      (max_eq_right_iff.mp (hevery (mem_ball_self hsmall)))
  have hTzero : T = 0 := le_antisymm hTnonpos ENNReal.toReal_nonneg
  have hsmallZero : tail s (7 * R / 128) x₀
      (fun z : SpaceTime d => v z.2) 0 = 0 := by
    calc
      _ = ENNReal.ofReal T := (ENNReal.ofReal_toReal hfinite.ne).symm
      _ = 0 := by rw [hTzero, ENNReal.ofReal_zero]
  have hvTailZero : tail s R x₀ (fun z : SpaceTime d => v z.2) 0 = 0 := by
    apply le_antisymm _ bot_le
    have h := tail_le_scaled_tail_of_radius_le s (7 * R / 128) R
      hsmall hsmallR x₀ (fun z : SpaceTime d => v z.2) 0
    simpa only [hsmallZero, mul_zero, ENNReal.bot_eq_zero] using h
  have htailEq : tail s R x₀ (fun z : SpaceTime d => v z.2) 0 =
      tail s R x₀ (fun z : SpaceTime d => u z.2) 0 := by
    unfold tail
    congr 1
    apply lintegral_congr_ae
    filter_upwards [hext] with x hx
    rw [hx]
  have huTailZero := htailEq.symm.trans hvTailZero
  refine ⟨huTailZero, ae_zero_outside_ball_of_tail_zero s x₀ hR u ?_ huTailZero⟩
  simpa only [Measure.restrict_univ] using u.localEnergy.1

private theorem supersolution_restriction_inclusion_coe
    {d : ℕ} {s : ℝ} {D E : Set (Space d)}
    (hDE : D ⊆ E) (p : HsZero d s D) :
    (HsZero.mono s hDE p : Hs d s) = (p : Hs d s) := by
  unfold HsZero.mono
  exact Submodule.coe_inclusion _ p

/-- Strong minimum principle on the actual full-interaction carrier. A zero
at the center forces pointwise zero throughout the continuous interior and AE
zero on the whole space, even when the original equation has nonnegative forcing. -/
theorem stationary_supersolution_eq_zero_of_zero
    {d : ℕ} (hd : 0 < d) {s lambda Lambda : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1)
    (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda)
    (K0 : Space d → Space d → ℝ≥0∞)
    (hK : IsEllipticKernel s lambda Lambda (fun _ : ℝ => K0))
    (x₀ : Space d) (R : ℝ) (hR : 0 < R)
    (u : InteractionLift d s (ball x₀ R))
    (hu : ∀ᵐ x ∂(volume : Measure (Space d)), 0 ≤ u x)
    (hcont : ContinuousOn (u : Space d → ℝ) (ball x₀ R))
    (hzero : u x₀ = 0)
    (hsuper : ∀ p : HsZero d s (ball x₀ R),
      (∀ᵐ x ∂(volume : Measure (Space d)),
        0 ≤ (Hs.toL2 s (p : Hs d s) : Space d → ℝ) x) →
      0 ≤ energyForm (fun _ : ℝ => K0) 0 u (Hs.toL2 s (p : Hs d s))) :
    (∀ x ∈ ball x₀ R, u x = 0) ∧ ∀ᵐ x ∂(volume : Measure (Space d)), u x = 0 := by
  have hinside : ∀ x ∈ ball x₀ R, u x = 0 := by
    intro x hx
    by_cases hxx₀ : x = x₀
    · simpa only [hxx₀] using hzero
    have hdist : 0 < dist x x₀ := dist_pos.mpr hxx₀
    let r : ℝ := min (R / 2) (dist x x₀ / 2)
    have hr : 0 < r := lt_min (by positivity) (by positivity)
    have hrR : r ≤ R := (min_le_left _ _).trans (by linarith only [hR])
    have hrDist : r < dist x x₀ := (min_le_right _ _).trans_lt (by linarith only [hdist])
    have hsub : ball x₀ r ⊆ ball x₀ R := ball_subset_ball hrR
    let v : InteractionLift d s (ball x₀ r) :=
      ⟨u.toFun, u.localEnergy.mono hsub Subset.rfl, u.tail⟩
    have hvfun : (v : Space d → ℝ) = (u : Space d → ℝ) := rfl
    have hsuperSmall : ∀ p : HsZero d s (ball x₀ r),
        (∀ᵐ y ∂(volume : Measure (Space d)),
          0 ≤ (Hs.toL2 s (p : Hs d s) : Space d → ℝ) y) →
        0 ≤ energyForm (fun _ : ℝ => K0) 0 v (Hs.toL2 s (p : Hs d s)) := by
      intro p hp
      have hcoe := congrArg (Hs.toL2 s) (supersolution_restriction_inclusion_coe hsub p)
      have hpLarge : ∀ᵐ y ∂(volume : Measure (Space d)),
          0 ≤ (Hs.toL2 s (HsZero.mono s hsub p : Hs d s) : Space d → ℝ) y := by
        rw [hcoe]
        exact hp
      have h := hsuper (HsZero.mono s hsub p) hpLarge
      rw [hcoe] at h
      rw [hvfun]
      exact h
    have hsmall := stationary_supersolution_tail_eq_zero_of_zero hd hs0 hs1
      hlambda hLambda K0 hK x₀ r hr v hu (hcont.mono hsub) hzero hsuperSmall
    let A : Set (Space d) := ball x₀ R \ closedBall x₀ r
    have hA : IsOpen A := isOpen_ball.sdiff isClosed_closedBall
    have hAout : A ⊆ (ball x₀ r)ᶜ := by
      intro y hy hyBall
      exact hy.2 (ball_subset_closedBall hyBall)
    have hAe : (u : Space d → ℝ) =ᵐ[volume.restrict A] (fun _ => 0) :=
      ae_restrict_of_ae_restrict_of_subset hAout hsmall.2
    have hAx : x ∈ A := ⟨hx, by simpa only [mem_closedBall, not_le] using hrDist⟩
    have hevery := Measure.eqOn_open_of_ae_eq hAe hA
      (hcont.mono sdiff_subset) continuousOn_const
    exact hevery hAx
  refine ⟨hinside, ?_⟩
  have hout := (stationary_supersolution_tail_eq_zero_of_zero hd hs0 hs1
    hlambda hLambda K0 hK x₀ R hR u hu hcont hzero hsuper).2
  have houtGlobal := (ae_restrict_iff' measurableSet_ball.compl).mp hout
  filter_upwards [houtGlobal] with x hx
  by_cases hxB : x ∈ ball x₀ R
  · exact hinside x hxB
  · exact hx hxB

/-- The actual nonnegative source in the normalized limit equation supplies
the supersolution inequality required by the strong minimum principle. The
factors four and two retain the unhalved comparison's normalization. -/
theorem stationary_forced_solution_eq_zero_of_zero
    {d : ℕ} (hd : 0 < d) {s lambda Lambda : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1)
    (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda)
    (K0 : Space d → Space d → ℝ≥0∞)
    (hK : IsEllipticKernel s lambda Lambda (fun _ : ℝ => K0))
    (x₀ : Space d) (R : ℝ) (hR : 0 < R)
    (u : InteractionLift d s (ball x₀ R))
    (hu : ∀ᵐ x ∂(volume : Measure (Space d)), 0 ≤ u x)
    (hcont : ContinuousOn (u : Space d → ℝ) (ball x₀ R))
    (hzero : u x₀ = 0)
    (f : Lp ℝ 2 ((volume : Measure (Space d)).restrict (ball x₀ R)))
    (hf : ∀ᵐ x ∂(volume : Measure (Space d)).restrict (ball x₀ R), 0 ≤ f x)
    (hform : ∀ p : HsZero d s (ball x₀ R),
      4 * energyForm (fun _ : ℝ => K0) 0 u (Hs.toL2 s (p : Hs d s)) =
        2 * ∫ x in ball x₀ R, f x * (Hs.toL2 s (p : Hs d s)) x) :
    (∀ x ∈ ball x₀ R, u x = 0) ∧ ∀ᵐ x ∂(volume : Measure (Space d)), u x = 0 := by
  apply stationary_supersolution_eq_zero_of_zero hd hs0 hs1 hlambda hLambda
    K0 hK x₀ R hR u hu hcont hzero
  intro p hp
  have hnonneg : 0 ≤ ∫ x in ball x₀ R, f x * (Hs.toL2 s (p : Hs d s)) x := by
    apply integral_nonneg_of_ae
    filter_upwards [hf, ae_restrict_of_ae hp] with x hfx hpx
    exact mul_nonneg hfx hpx
  linarith only [hform p, hnonneg]

end MathLeanDirichletHeatKernelBounds.Internal
