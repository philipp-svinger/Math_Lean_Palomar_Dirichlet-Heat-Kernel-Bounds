/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.LocalEnergyPairing

/-! Literal relative energy increments for local energy and finite weighted tail.

The individual quadratic integrands need not be integrable. The difference is
integrable because it is a sum of a mixed supported-test pairing and test energy.
The active integrand is unhalved; `energyForm` has the half-form normalization.
-/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open MeasureTheory Set
open scoped ENNReal

variable {d : ℕ}

/-- The literal quadratic difference is integrable globally and on the active
set, has the expected expansion, and its active integral equals its global
integral. No finite individual quadratic energy of `u` is asserted. -/
theorem localEnergy_relative_increment
    {s lower upper : ℝ} {K : Kernel d}
    (hd : 0 < d) (hs : 0 < s)
    (hK : IsEllipticKernel s lower upper K)
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (t : ℝ) (D U : Set (Space d))
    (hD : Bornology.IsBounded D) (hDmeas : MeasurableSet D)
    (hU : MeasurableSet U) (hDU : closure D ⊆ U)
    (δ : ℝ) (hδ : 0 < δ)
    (hsep : ∀ x ∈ D, ∀ y ∈ Uᶜ, δ ≤ ‖x - y‖)
    (u w : Space d → ℝ) (hu : MemLocalEnergy s D U u)
    (hext : AEMeasurable u ((volume : Measure (Space d)).restrict Uᶜ))
    (hutail : weightedTailNorm s u < ∞) (hw : MemHs s w)
    (hwzero : ∀ᵐ x ∂(volume : Measure (Space d)).restrict Dᶜ, w x = 0)
    (c : ℝ) :
    Integrable (fun z =>
      energyIntegrand K t (fun x => u x + c * w x) (fun x => u x + c * w x) z -
        energyIntegrand K t u u z) (volume : Measure (Space d × Space d)) ∧
    Integrable (fun z =>
      energyIntegrand K t (fun x => u x + c * w x) (fun x => u x + c * w x) z -
        energyIntegrand K t u u z)
      ((volume : Measure (Space d × Space d)).restrict ((Dᶜ ×ˢ Dᶜ)ᶜ)) ∧
    (∫ z : Space d × Space d,
      energyIntegrand K t (fun x => u x + c * w x) (fun x => u x + c * w x) z -
        energyIntegrand K t u u z) =
      4 * c * energyForm K t u w + 2 * c ^ 2 * energyForm K t w w ∧
    (∫ z in (Dᶜ ×ˢ Dᶜ)ᶜ,
      energyIntegrand K t (fun x => u x + c * w x) (fun x => u x + c * w x) z -
        energyIntegrand K t u u z) =
    (∫ z : Space d × Space d,
      energyIntegrand K t (fun x => u x + c * w x) (fun x => u x + c * w x) z -
        energyIntegrand K t u u z) := by
  let F : Space d × Space d → ℝ := fun z =>
    energyIntegrand K t (fun x => u x + c * w x) (fun x => u x + c * w x) z -
      energyIntegrand K t u u z
  have hexpand : F = fun z =>
      (2 * c) * energyIntegrand K t u w z +
        c ^ 2 * energyIntegrand K t w w z := by
    funext z
    dsimp only [F, energyIntegrand]
    ring
  have huw := localEnergy_testPair_integrable hd hs hK hlower hupper
    t D U hD hDmeas hU hDU δ hδ hsep u w hu hext hutail hw hwzero
  have hww := energyIntegrand_integrable hd hK hlower hupper t w w hw hw
  have hF : Integrable F (volume : Measure (Space d × Space d)) := by
    rw [hexpand]
    exact (huw.const_mul (2 * c)).add (hww.const_mul (c ^ 2))
  have hformUW : energyForm K t u w = (1 / 2 : ℝ) *
      ∫ z : Space d × Space d, energyIntegrand K t u w z := by
    unfold energyForm
    rw [integral_space_pair_eq_iterated _ huw]
    rfl
  have hformWW : energyForm K t w w = (1 / 2 : ℝ) *
      ∫ z : Space d × Space d, energyIntegrand K t w w z := by
    unfold energyForm
    rw [integral_space_pair_eq_iterated _ hww]
    rfl
  have hvalue : (∫ z : Space d × Space d, F z) =
      4 * c * energyForm K t u w + 2 * c ^ 2 * energyForm K t w w := by
    rw [hexpand, integral_add (huw.const_mul (2 * c)) (hww.const_mul (c ^ 2)),
      integral_const_mul, integral_const_mul, hformUW, hformWW]
    ring
  have hzero : F =ᵐ[
      (volume : Measure (Space d × Space d)).restrict (Dᶜ ×ˢ Dᶜ)] 0 := by
    have hpair := ae_pair_of_ae_restrict hwzero hwzero
    filter_upwards [hpair] with z hz
    simp only [F, energyIntegrand, hz.1, hz.2, mul_zero, add_zero, sub_self, Pi.zero_apply]
  have hactive : (∫ z in (Dᶜ ×ˢ Dᶜ)ᶜ, F z) =
      ∫ z : Space d × Space d, F z := by
    have hsplit := integral_add_compl (hDmeas.compl.prod hDmeas.compl) hF
    have hzeroIntegral : (∫ z in Dᶜ ×ˢ Dᶜ, F z) = 0 := by
      calc
        _ = ∫ z in Dᶜ ×ˢ Dᶜ, (0 : ℝ) := integral_congr_ae hzero
        _ = 0 := integral_zero _ _
    rw [hzeroIntegral, zero_add] at hsplit
    exact hsplit
  exact ⟨hF, hF.integrableOn, hvalue, hactive⟩

/-- The forcing difference is genuinely integrable using only test L². The
forced relative functional is an integral of the quadratic difference and a
forcing difference; neither individual energy nor individual forcing term of
`u` is required to be finite. -/
theorem localEnergy_forced_relative_increment
    {s lower upper : ℝ} {K : Kernel d}
    (hd : 0 < d) (hs : 0 < s)
    (hK : IsEllipticKernel s lower upper K)
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (t : ℝ) (D U : Set (Space d))
    (hD : Bornology.IsBounded D) (hDmeas : MeasurableSet D)
    (hU : MeasurableSet U) (hDU : closure D ⊆ U)
    (δ : ℝ) (hδ : 0 < δ)
    (hsep : ∀ x ∈ D, ∀ y ∈ Uᶜ, δ ≤ ‖x - y‖)
    (u w : Space d → ℝ) (hu : MemLocalEnergy s D U u)
    (hext : AEMeasurable u ((volume : Measure (Space d)).restrict Uᶜ))
    (hutail : weightedTailNorm s u < ∞) (hw : MemHs s w)
    (hwzero : ∀ᵐ x ∂(volume : Measure (Space d)).restrict Dᶜ, w x = 0)
    (f : Space d → ℝ) (hf : MemLp f 2 (volume.restrict D)) (κ c : ℝ) :
    Integrable (fun x => f x * ((u x + c * w x) - u x)) (volume.restrict D) ∧
    ((∫ z : Space d × Space d,
      energyIntegrand K t (fun x => u x + c * w x) (fun x => u x + c * w x) z -
        energyIntegrand K t u u z) -
      κ * ∫ x in D, f x * ((u x + c * w x) - u x)) =
      4 * c * energyForm K t u w + 2 * c ^ 2 * energyForm K t w w -
        κ * c * (∫ x in D, f x * w x) ∧
    ((∫ z in (Dᶜ ×ˢ Dᶜ)ᶜ,
      energyIntegrand K t (fun x => u x + c * w x) (fun x => u x + c * w x) z -
        energyIntegrand K t u u z) -
      κ * ∫ x in D, f x * ((u x + c * w x) - u x)) =
      4 * c * energyForm K t u w + 2 * c ^ 2 * energyForm K t w w -
        κ * c * (∫ x in D, f x * w x) := by
  have hfw : Integrable (fun x => f x * w x) (volume.restrict D) :=
    hf.integrable_mul (hw.1.mono_measure Measure.restrict_le_self)
  have hforcing : (fun x => f x * ((u x + c * w x) - u x)) =
      (fun x => c * (f x * w x)) := by
    funext x
    ring
  have hforcingIntegral : (∫ x in D, f x * ((u x + c * w x) - u x)) =
      c * ∫ x in D, f x * w x := by
    rw [hforcing, integral_const_mul]
  have henergy := localEnergy_relative_increment hd hs hK hlower hupper
    t D U hD hDmeas hU hDU δ hδ hsep u w hu hext hutail hw hwzero c
  constructor
  · rw [hforcing]
    exact hfw.const_mul c
  · constructor
    · simp only [henergy.2.2.1, hforcingIntegral]
      ring
    · simp only [henergy.2.2.2, henergy.2.2.1, hforcingIntegral]
      ring

/-- A literal relative almost-comparison yields the quadratic variation
inequality. The premise compares integrable differences on the active set,
so it remains meaningful when the separate quadratic energies are infinite. -/
theorem localEnergy_forced_variation_nonneg_of_relative_almost_minimum
    {s lower upper : ℝ} {K : Kernel d}
    (hd : 0 < d) (hs : 0 < s)
    (hK : IsEllipticKernel s lower upper K)
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (t : ℝ) (D U : Set (Space d))
    (hD : Bornology.IsBounded D) (hDmeas : MeasurableSet D)
    (hU : MeasurableSet U) (hDU : closure D ⊆ U)
    (δ : ℝ) (hδ : 0 < δ)
    (hsep : ∀ x ∈ D, ∀ y ∈ Uᶜ, δ ≤ ‖x - y‖)
    (u w : Space d → ℝ) (hu : MemLocalEnergy s D U u)
    (hext : AEMeasurable u ((volume : Measure (Space d)).restrict Uᶜ))
    (hutail : weightedTailNorm s u < ∞) (hw : MemHs s w)
    (hwzero : ∀ᵐ x ∂(volume : Measure (Space d)).restrict Dᶜ, w x = 0)
    (f : Space d → ℝ) (hf : MemLp f 2 (volume.restrict D)) (κ ε : ℝ)
    (hmin : ∀ c : ℝ, 0 ≤
      ((∫ z in (Dᶜ ×ˢ Dᶜ)ᶜ,
        energyIntegrand K t (fun x => u x + c * w x) (fun x => u x + c * w x) z -
          energyIntegrand K t u u z) -
        κ * ∫ x in D, f x * ((u x + c * w x) - u x)) + ε) :
    ∀ c : ℝ, 0 ≤ 4 * c * energyForm K t u w +
      2 * c ^ 2 * energyForm K t w w - κ * c * (∫ x in D, f x * w x) + ε := by
  intro c
  have h := hmin c
  have hrelative := (localEnergy_forced_relative_increment hd hs hK hlower hupper
    t D U hD hDmeas hU hDU δ hδ hsep u w hu hext hutail hw hwzero f hf κ c).2.2
  rw [hrelative] at h
  exact h

end MathLeanDirichletHeatKernelBounds.Internal
