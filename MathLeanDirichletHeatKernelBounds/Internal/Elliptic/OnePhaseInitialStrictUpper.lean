/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.OnePhaseInteractionEulerOrder
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.StationarySupersolutionZeroTail
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.OnePhaseIntervalGeometry
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.ConstantLift
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Strict upper bound for the actual initial-interval minimum.
The complement 1-u is a nonnegative supersolution on every interior ball.
Only its genuine local interaction class and weighted tail are used. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open MeasureTheory Metric Set
open Variational
open scoped ENNReal

private theorem initialStrictUpper_inclusion_coe
    {d : ℕ} {s : ℝ} {B D : Set (Space d)}
    (hBD : B ⊆ D) (p : HsZero d s B) :
    (HsZero.mono s hBD p : Hs d s) = (p : Hs d s) := by
  unfold HsZero.mono
  exact Submodule.coe_inclusion _ p

private theorem initialStrictUpper_complement_energyForm
    {d : ℕ} (K : Kernel d) (t : ℝ) (u p : Space d → ℝ) :
    energyForm K t (fun x => 1 - u x) p = -energyForm K t u p := by
  have hpoint (x y : Space d) :
      ((1 - u x) - (1 - u y)) * (p x - p y) * (K t x y).toReal =
        -((u x - u y) * (p x - p y) * (K t x y).toReal) := by ring
  simp only [energyForm]
  simp_rw [hpoint, integral_neg]
  ring

/-- An actual initial-interval minimum with the prescribed clipped-ramp
exterior data and values in [0,1] is strictly below one at every interior
point of its continuous representative. Static ellipticity suffices;
translation invariance is not assumed. -/
theorem onePhase_initial_interval_minimizer_lt_one
    {s lower upper : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (K0 : Space 1 → Space 1 → ℝ≥0∞)
    (hK : IsEllipticKernel s lower upper (fun _ : ℝ => K0))
    (M : ℝ) (hM : 0 ≤ M) :
    let D : Set (Space 1) := {x : Space 1 | (-1 : ℝ) < x 0 ∧ x 0 < 0}
    ∀ u : InteractionLift 1 s D,
      (∀ x, 0 ≤ u x ∧ u x ≤ 1) →
      ContinuousOn (u : Space 1 → ℝ) D →
      (u : Space 1 → ℝ) =ᵐ[volume.restrict Dᶜ]
        (fun x => clip 0 1 (x 0 + 1)) →
      (∀ v : InteractionLift 1 s D,
        (v : Space 1 → ℝ) =ᵐ[volume.restrict Dᶜ] (u : Space 1 → ℝ) →
        (∫ z in (Dᶜ ×ˢ Dᶜ)ᶜ, energyIntegrand (fun _ : ℝ => K0) 0 u u z) +
            M * (volume (D ∩ {x | 0 < u x})).toReal ≤
          (∫ z in (Dᶜ ×ˢ Dᶜ)ᶜ, energyIntegrand (fun _ : ℝ => K0) 0 v v z) +
            M * (volume (D ∩ {x | 0 < v x})).toReal) →
      ∀ x ∈ D, u x < 1 := by
  classical
  dsimp only
  intro u huRange huCont huExt huMinimum
  let D : Set (Space 1) := {x : Space 1 | (-1 : ℝ) < x 0 ∧ x 0 < 0}
  have hD : IsOpen D := onePhase_initialInterval_geometry.1
  have hbD : Bornology.IsBounded D := onePhase_initialInterval_geometry.2.1
  have hsub := onePhase_interactionLift_minimizer_subsolution
    (by norm_num : 0 < 1) hs0 hs1 hK hlower hupper 0 D hD hbD M hM u huMinimum
  have humeas : AEMeasurable (u : Space 1 → ℝ) (volume : Measure (Space 1)) := by
    simpa only [Measure.restrict_univ] using u.localEnergy.1
  let f : Space 1 → ℝ := fun y => 1 - u y
  have hfmeas : AEMeasurable f (volume : Measure (Space 1)) :=
    aemeasurable_const.sub humeas
  have hfRange (y : Space 1) : 0 ≤ f y ∧ f y ≤ 1 := by
    have hy := huRange y
    dsimp only [f]
    constructor <;> linarith only [hy.1, hy.2]
  have hfTail : weightedTailNorm s f < ⊤ := by
    have hbound : weightedTailNorm s f ≤ weightedTailNorm s (fun _ : Space 1 => (1 : ℝ)) := by
      unfold weightedTailNorm
      apply lintegral_mono
      intro y
      apply ENNReal.ofReal_le_ofReal
      rw [abs_of_nonneg (hfRange y).1, abs_one]
      exact div_le_div_of_nonneg_right (hfRange y).2
        (Real.rpow_nonneg (by positivity) _)
    exact lt_of_le_of_lt hbound (weightedTailNorm_one_lt_top (by norm_num) hs0)
  intro x hx
  by_contra hnot
  have hux : u x = 1 := le_antisymm (huRange x).2 (le_of_not_gt hnot)
  obtain ⟨R, hR, hBD⟩ := Metric.isOpen_iff.mp hD x hx
  let B : Set (Space 1) := ball x R
  have huLocal : MemLocalEnergy s B univ (u : Space 1 → ℝ) :=
    u.localEnergy.mono hBD Subset.rfl
  let : IsFiniteMeasure ((volume : Measure (Space 1)).restrict B) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have hfL2 : MemLp f 2 ((volume : Measure (Space 1)).restrict B) :=
    MemLp.of_bound hfmeas.restrict.aestronglyMeasurable 1 (by
      filter_upwards with y
      rw [Real.norm_eq_abs, abs_of_nonneg (hfRange y).1]
      exact (hfRange y).2)
  have hfEnergy : fractionalEnergy s B univ f =
      fractionalEnergy s B univ (u : Space 1 → ℝ) := by
    unfold fractionalEnergy
    apply lintegral_congr
    intro z
    congr 1
    dsimp only [f]
    ring
  have hfLocal : MemLocalEnergy s B univ f := by
    refine ⟨hfmeas.restrict, hfL2, ?_⟩
    rw [hfEnergy]
    exact huLocal.2.2
  let v : InteractionLift 1 s B := ⟨f, hfLocal, hfTail⟩
  have hvNonneg : ∀ᵐ y ∂(volume : Measure (Space 1)), 0 ≤ v y :=
    Filter.Eventually.of_forall fun y => (hfRange y).1
  have hvCont : ContinuousOn (v : Space 1 → ℝ) B :=
    continuousOn_const.sub (huCont.mono hBD)
  have hvZero : v x = 0 := by
    change 1 - u x = 0
    rw [hux, sub_self]
  have hvSuper : ∀ p : HsZero 1 s B,
      (∀ᵐ y ∂(volume : Measure (Space 1)),
        0 ≤ (Hs.toL2 s (p : Hs 1 s) : Space 1 → ℝ) y) →
      0 ≤ energyForm (fun _ : ℝ => K0) 0 v (Hs.toL2 s (p : Hs 1 s)) := by
    intro p hp
    have hcoe := congrArg (Hs.toL2 s) (initialStrictUpper_inclusion_coe hBD p)
    have hpD : ∀ᵐ y ∂(volume : Measure (Space 1)),
        0 ≤ (Hs.toL2 s (HsZero.mono s hBD p : Hs 1 s) : Space 1 → ℝ) y := by
      rw [hcoe]
      exact hp
    have h := hsub (HsZero.mono s hBD p) hpD
    rw [hcoe] at h
    change 0 ≤ energyForm (fun _ : ℝ => K0) 0 (fun y => 1 - u y)
      (Hs.toL2 s (p : Hs 1 s))
    rw [initialStrictUpper_complement_energyForm]
    exact neg_nonneg.mpr h
  have hvAllZero := (stationary_supersolution_eq_zero_of_zero
    (by norm_num : 0 < 1) hs0 hs1 hlower hupper K0 hK x R hR v
      hvNonneg hvCont hvZero hvSuper).2
  let e : Space 1 ≃L[ℝ] ℝ := PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 => ℝ)
  let c : Space 1 := e.symm (-2)
  let E : Set (Space 1) := ball c (1 / 4)
  have hc : c 0 = -2 := by
    change e (e.symm (-2)) = _
    exact e.apply_symm_apply _
  have hleft (y : Space 1) (hy : y ∈ E) : y 0 ≤ -1 := by
    have hcoord : |y (0 : Fin 1) - c 0| ≤ dist y c := by
      simpa only [dist_eq_norm, PiLp.sub_apply, Real.norm_eq_abs] using
        (PiLp.norm_apply_le (y - c) (0 : Fin 1))
    have hyball : dist y c < 1 / 4 := hy
    rw [hc] at hcoord
    have habs := le_abs_self (y 0 - (-2 : ℝ))
    linarith only [hcoord, hyball, habs]
  have hED : E ⊆ Dᶜ := by
    intro y hy hyD
    exact (not_lt_of_ge (hleft y hy)) hyD.1
  have huExtE : (u : Space 1 → ℝ) =ᵐ[volume.restrict E]
      (fun y => clip 0 1 (y 0 + 1)) :=
    ae_restrict_of_ae_restrict_of_subset hED huExt
  have hfalse : ∀ᵐ y ∂(volume : Measure (Space 1)).restrict E, False := by
    filter_upwards [ae_restrict_of_ae hvAllZero, huExtE,
      ae_restrict_mem measurableSet_ball] with y hz he hy
    have hclip : clip 0 1 (y 0 + 1) = 0 := by
      have hyLeft := hleft y hy
      change max (min (y 0 + 1) 1) 0 = 0
      rw [min_eq_left (by linarith only [hyLeft]),
        max_eq_right (by linarith only [hyLeft])]
    rw [hclip] at he
    change 1 - u y = 0 at hz
    rw [he] at hz
    norm_num at hz
  have hEzero : (volume : Measure (Space 1)) E = 0 := by
    simpa only [ae_iff, not_false_eq_true, ofPred_true, Measure.restrict_apply_univ] using hfalse
  have hEpos : 0 < (volume : Measure (Space 1)) E :=
    Metric.measure_ball_pos (volume : Measure (Space 1)) c (by norm_num : (0 : ℝ) < 1 / 4)
  exact (ne_of_gt hEpos) hEzero

end MathLeanDirichletHeatKernelBounds.Internal
