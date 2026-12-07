/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.SpatialCutoffMultiplier
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.PublicBridge

/-! Public weak testing after spatial ball-cutoff multiplication of an arbitrary
smaller-domain energy vector. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set
open scoped ContDiff ENNReal
open MathLeanDirichletHeatKernelBounds.Internal

private theorem energyForm_const_mul_right {d : ℕ} (K : Kernel d) (t c : ℝ)
    (u w : Space d → ℝ) :
    energyForm K t u (fun x => c * w x) = c * energyForm K t u w := by
  unfold energyForm
  have hinner (x : Space d) :
      (∫ y, (u x - u y) * (c * w x - c * w y) * (K t x y).toReal) =
        c * ∫ y, (u x - u y) * (w x - w y) * (K t x y).toReal := by
    calc
      _ = ∫ y, c * ((u x - u y) * (w x - w y) * (K t x y).toReal) := by
        apply integral_congr_ae
        filter_upwards [] with y
        ring
      _ = _ := integral_const_mul _ _
  have houter :
      (fun x => ∫ y, (u x - u y) * (c * w x - c * w y) * (K t x y).toReal) =
        fun x => c * ∫ y, (u x - u y) * (w x - w y) * (K t x y).toReal :=
    funext hinner
  rw [houter, integral_const_mul]
  ring

private theorem ballCutoff_pairing_eq_at {d : ℕ} {s : ℝ}
    {D E : Set (Space d)} {u : SpaceTime d → ℝ}
    (hD : MeasurableSet D) (hE : MeasurableSet E) (hDE : D ⊆ E)
    (v : HsZero d s D) (vE : HsZero d s E)
    (x₀ : Space d) (R : ℝ) (hR : 0 < R)
    (hrep : energyTestRep vE =ᵐ[volume]
      (fun x => ballCutoff x₀ R hR x * energyTestRep v x))
    (t c : ℝ) :
    (∫ x in E, u (t, x) * (c * energyTestRep vE x)) =
      c * ∫ x in D, (ballCutoff x₀ R hR x * u (t, x)) * energyTestRep v x := by
  have hv := energyTestRep_spec hD v
  have hED :
      (∫ x in E, u (t, x) * (ballCutoff x₀ R hR x * energyTestRep v x)) =
      (∫ x in D, u (t, x) * (ballCutoff x₀ R hR x * energyTestRep v x)) := by
    let g : Space d → ℝ := fun x =>
      u (t, x) * (ballCutoff x₀ R hR x * energyTestRep v x)
    calc
      (∫ x in E, g x) = ∫ x, g x :=
        setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
          have hxD : x ∉ D := fun hx' => hx (hDE hx')
          change u (t, x) * (ballCutoff x₀ R hR x * energyTestRep v x) = 0
          rw [hv.2.2 x hxD]
          ring)
      _ = ∫ x in D, g x :=
        (setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
          change u (t, x) * (ballCutoff x₀ R hR x * energyTestRep v x) = 0
          rw [hv.2.2 x hx]
          ring)).symm
  calc
    _ = ∫ x in E, c * (u (t, x) * (ballCutoff x₀ R hR x * energyTestRep v x)) := by
      apply setIntegral_congr_ae hE
      filter_upwards [hrep] with x hxrep
      intro _
      rw [hxrep]
      ring
    _ = c * ∫ x in E, u (t, x) * (ballCutoff x₀ R hR x * energyTestRep v x) :=
      integral_const_mul _ _
    _ = c * ∫ x in D, u (t, x) * (ballCutoff x₀ R hR x * energyTestRep v x) :=
      congrArg (fun r : ℝ => c * r) hED
    _ = c * ∫ x in D, (ballCutoff x₀ R hR x * u (t, x)) * energyTestRep v x := by
      congr 1
      apply setIntegral_congr_fun hD
      intro x _
      ring

/-- The original public weak equation tested with a ball-cutoff smaller-domain
energy vector, written as the actual scalar identity on the smaller domain. -/
theorem publicWeak_ballCutoff_tensor_identity {d : ℕ} {s R : ℝ}
    {I : Set ℝ} {D E : Set (Space d)} {K : Kernel d}
    {u f : SpaceTime d → ℝ}
    (hu : IsWeakSolution s K I E u f) (hD : MeasurableSet D) (hDE : D ⊆ E)
    (hd : 0 < d) (hs0 : 0 < s) (hs1 : s < 1) (x₀ : Space d)
    (hR : 0 < R) (v : HsZero d s D) (ζ : ℝ → ℝ)
    (hζ : ContDiff ℝ ∞ ζ) (hζc : HasCompactSupport ζ)
    (hζI : tsupport ζ ⊆ I) :
    -(∫ t in I, deriv ζ t *
        ∫ x in D, (ballCutoff x₀ R hR x * u (t, x)) * energyTestRep v x) +
      (∫ t in I, ζ t * energyForm K t (fun x => u (t, x))
        (fun x => ballCutoff x₀ R hR x * energyTestRep v x)) =
      ∫ t in I, ζ t *
        ∫ x in D, (ballCutoff x₀ R hR x * f (t, x)) * energyTestRep v x := by
  let vE := ballCutoffTestCLM hd hs0 hs1 x₀ R hR hDE v
  have hrep := ballCutoffTestCLM_rep hd hs0 hs1 x₀ R hR hD
    hu.2.1.measurableSet hDE v
  have hEquation := publicWeak_tensor_identity hu vE ζ hζ hζc hζI
  have hTimeFactor (t c : ℝ) :
      (∫ x in E, u (t, x) * (c * energyTestRep vE x)) =
        c * ∫ x in E, u (t, x) * energyTestRep vE x := by
    calc
      _ = ∫ x in E, c * (u (t, x) * energyTestRep vE x) := by
        apply setIntegral_congr_fun hu.2.1.measurableSet
        intro x _
        ring
      _ = _ := integral_const_mul _ _
  have hSourceFactor (t c : ℝ) :
      (∫ x in E, f (t, x) * (c * energyTestRep vE x)) =
        c * ∫ x in E, f (t, x) * energyTestRep vE x := by
    calc
      _ = ∫ x in E, c * (f (t, x) * energyTestRep vE x) := by
        apply setIntegral_congr_fun hu.2.1.measurableSet
        intro x _
        ring
      _ = _ := integral_const_mul _ _
  have hTime (t : ℝ) :
      deriv ζ t * ∫ x in E, u (t, x) * energyTestRep vE x =
        deriv ζ t * ∫ x in D,
          (ballCutoff x₀ R hR x * u (t, x)) * energyTestRep v x := by
    calc
      _ = ∫ x in E, u (t, x) * (deriv ζ t * energyTestRep vE x) :=
        (hTimeFactor t (deriv ζ t)).symm
      _ = _ := ballCutoff_pairing_eq_at (u := u) hD hu.2.1.measurableSet hDE
        v vE x₀ R hR hrep t (deriv ζ t)
  have hSource (t : ℝ) :
      ζ t * ∫ x in E, f (t, x) * energyTestRep vE x =
        ζ t * ∫ x in D,
          (ballCutoff x₀ R hR x * f (t, x)) * energyTestRep v x := by
    calc
      _ = ∫ x in E, f (t, x) * (ζ t * energyTestRep vE x) :=
        (hSourceFactor t (ζ t)).symm
      _ = _ := ballCutoff_pairing_eq_at (u := f) hD hu.2.1.measurableSet hDE
        v vE x₀ R hR hrep t (ζ t)
  have hForm (t : ℝ) := energyForm_congr_ae K t
    (v := fun x => u (t, x)) Filter.EventuallyEq.rfl hrep
  have hTimeInt := integral_congr_ae (μ := volume.restrict I) (Filter.Eventually.of_forall hTime)
  have hSourceInt := integral_congr_ae (μ := volume.restrict I) (Filter.Eventually.of_forall
    hSource)
  have hFormInt := integral_congr_ae (μ := volume.restrict I) (Filter.Eventually.of_forall fun t =>
    congrArg (fun q : ℝ => ζ t * q) (hForm t))
  rw [hTimeInt, hFormInt, hSourceInt] at hEquation
  exact hEquation

/-- The three actual smaller-domain scalar terms in the ball-cutoff identity
are integrable in time, using only the original public test integrability. -/
theorem publicWeak_ballCutoff_integrable_terms {d : ℕ} {s R : ℝ}
    {I : Set ℝ} {D E : Set (Space d)} {K : Kernel d}
    {u f : SpaceTime d → ℝ}
    (hu : IsWeakSolution s K I E u f) (hD : MeasurableSet D) (hDE : D ⊆ E)
    (hd : 0 < d) (hs0 : 0 < s) (hs1 : s < 1) (x₀ : Space d)
    (hR : 0 < R) (v : HsZero d s D) (ζ : ℝ → ℝ)
    (hζ : ContDiff ℝ ∞ ζ) (hζc : HasCompactSupport ζ)
    (hζI : tsupport ζ ⊆ I) :
    Integrable (fun t => deriv ζ t *
      ∫ x in D, (ballCutoff x₀ R hR x * u (t, x)) * energyTestRep v x)
        (volume.restrict I) ∧
    Integrable (fun t => ζ t * energyForm K t (fun x => u (t, x))
      (fun x => ballCutoff x₀ R hR x * energyTestRep v x))
        (volume.restrict I) ∧
    Integrable (fun t => ζ t *
      ∫ x in D, (ballCutoff x₀ R hR x * f (t, x)) * energyTestRep v x)
        (volume.restrict I) := by
  let vE := ballCutoffTestCLM hd hs0 hs1 x₀ R hR hDE v
  have hrep := ballCutoffTestCLM_rep hd hs0 hs1 x₀ R hR hD
    hu.2.1.measurableSet hDE v
  have htest := energyTensor_isWeakTestFunction hu.2.1.measurableSet
    hu.2.2.1 I vE ζ hζ hζc hζI
  have hData := hu.2.2.2.2.2.2.2.2.2
    (fun z => ζ z.1 * energyTestRep vE z.2)
    (fun z => deriv ζ z.1 * energyTestRep vE z.2) htest
  have hURaw : Integrable (fun t =>
      ∫ x in E, u (t, x) * (deriv ζ t * energyTestRep vE x))
      (volume.restrict I) := by
    have h := hData.1
    rw [spacetime_restrict_eq_prod I E] at h
    exact h.integral_prod_left
  have hFRaw : Integrable (fun t =>
      ∫ x in E, f (t, x) * (ζ t * energyTestRep vE x))
      (volume.restrict I) := by
    have h := hData.2.1
    rw [spacetime_restrict_eq_prod I E] at h
    exact h.integral_prod_left
  have hTime (t : ℝ) := ballCutoff_pairing_eq_at (u := u) hD
    hu.2.1.measurableSet hDE v vE x₀ R hR hrep t (deriv ζ t)
  have hSource (t : ℝ) := ballCutoff_pairing_eq_at (u := f) hD
    hu.2.1.measurableSet hDE v vE x₀ R hR hrep t (ζ t)
  have hEMap : Integrable (fun t => energyForm K t (fun x => u (t, x))
      (fun x => ζ t * energyTestRep vE x)) (volume.restrict I) :=
    (energyForm_integrable_of_fullPair (u := u)
      (v := fun z => ζ z.1 * energyTestRep vE z.2) hData.2.2.1).1
  have hEnergy : (fun t => energyForm K t (fun x => u (t, x))
      (fun x => ζ t * energyTestRep vE x)) =ᵐ[volume.restrict I]
      (fun t => ζ t * energyForm K t (fun x => u (t, x))
        (fun x => ballCutoff x₀ R hR x * energyTestRep v x)) := by
    filter_upwards [] with t
    rw [energyForm_const_mul_right K t (ζ t)
      (fun x => u (t, x)) (energyTestRep vE)]
    rw [energyForm_congr_ae K t Filter.EventuallyEq.rfl hrep]
  exact ⟨hURaw.congr (Filter.Eventually.of_forall hTime),
    hEMap.congr hEnergy,
    hFRaw.congr (Filter.Eventually.of_forall hSource)⟩

end MathLeanDirichletHeatKernelBounds.Internal.Variational

end
