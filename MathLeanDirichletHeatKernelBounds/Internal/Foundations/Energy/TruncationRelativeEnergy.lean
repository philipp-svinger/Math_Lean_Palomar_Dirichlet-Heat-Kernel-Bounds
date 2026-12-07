/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.LocalRelativeEnergyVariation

/-! Truncation pairings and unhalved relative energy increments under local interaction energy and
a finite weighted L¹ tail. The relative forcing term has coefficient two. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open MeasureTheory Set
open scoped ENNReal

variable {d : ℕ}

/-- Truncation creates the actual exterior forcing pairing. The forcing times
the supported test is integrable, even without any global L² input for `u`.
Membership and finite tail of the truncation are derived in the proof. -/
theorem localEnergy_indicator_pairing
    {s lower upper : ℝ} {K : Kernel d}
    (hd : 0 < d) (hs : 0 < s)
    (hK : IsEllipticKernel s lower upper K)
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (t : ℝ) (D T : Set (Space d))
    (hD : Bornology.IsBounded D) (hDmeas : MeasurableSet D)
    (hT : MeasurableSet T) (hDT : closure D ⊆ T)
    (δ : ℝ) (hδ : 0 < δ)
    (hsep : ∀ x ∈ D, ∀ y ∈ Tᶜ, δ ≤ ‖x - y‖)
    (u w : Space d → ℝ) (hu : MemLocalEnergy s D T u)
    (hext : AEMeasurable u ((volume : Measure (Space d)).restrict Tᶜ))
    (hutail : weightedTailNorm s u < ∞) (hw : MemHs s w)
    (hwzero : ∀ᵐ x ∂(volume : Measure (Space d)).restrict Dᶜ, w x = 0) :
    Integrable (fun x =>
      (2 * ∫ y in Tᶜ, u y * (K t x y).toReal) * w x)
      ((volume : Measure (Space d)).restrict D) ∧
    energyForm K t (T.indicator u) w = energyForm K t u w +
      (1 / 2 : ℝ) * ∫ x in D,
        (2 * ∫ y in Tᶜ, u y * (K t x y).toReal) * w x := by
  let uT := T.indicator u
  let F : Space d → ℝ := fun x => 2 * ∫ y in Tᶜ, u y * (K t x y).toReal
  have hDT' : D ⊆ T := subset_closure.trans hDT
  have heqT : uT =ᵐ[(volume : Measure (Space d)).restrict T] u := by
    filter_upwards [ae_restrict_mem hT] with x hx
    exact Set.indicator_of_mem hx u
  have heqD : uT =ᵐ[(volume : Measure (Space d)).restrict D] u :=
    ae_restrict_of_ae_restrict_of_subset hDT' heqT
  have huGlobal := localEnergy_aemeasurable_global s D T u hu hext
  have huTGlobal : AEMeasurable uT (volume : Measure (Space d)) :=
    huGlobal.indicator hT
  have huT : MemLocalEnergy s D T uT := by
    refine ⟨huTGlobal.restrict, (memLp_congr_ae heqD).2 hu.2.1, ?_⟩
    rw [fractionalEnergy_congr_ae_restrict s D T heqT]
    exact hu.2.2
  have huTtail : weightedTailNorm s uT < ∞ := by
    apply lt_of_le_of_lt _ hutail
    unfold weightedTailNorm
    apply lintegral_mono
    intro y
    by_cases hy : y ∈ T
    · simpa only [uT, Set.indicator_of_mem hy] using
        (le_refl (ENNReal.ofReal
          (|u y| / (1 + ‖y‖) ^ ((d : ℝ) + 2 * s))))
    · simp only [uT, Set.indicator_of_notMem hy, abs_zero, zero_div,
        ENNReal.ofReal_zero]
      exact bot_le
  have hfull := localEnergy_testPair_integrable hd hs hK hlower hupper
    t D T hD hDmeas hT hDT δ hδ hsep u w hu hext hutail hw hwzero
  have hfullT := localEnergy_testPair_integrable hd hs hK hlower hupper
    t D T hD hDmeas hT hDT δ hδ hsep uT w huT huTGlobal.restrict
    huTtail hw hwzero
  have hcross : IntegrableOn (energyIntegrand K t u w) (D ×ˢ Tᶜ) volume :=
    hfull.integrableOn
  have hcrossT : IntegrableOn (energyIntegrand K t uT w) (D ×ˢ Tᶜ) volume :=
    hfullT.integrableOn
  have hwzeroT : ∀ᵐ y ∂(volume : Measure (Space d)).restrict Tᶜ, w y = 0 :=
    ae_restrict_of_ae_restrict_of_subset
      (show Tᶜ ⊆ Dᶜ from fun y hy hDy => hy (hDT' hDy)) hwzero
  have hwPair := ae_pair_of_ae_restrict (D := D) (U := Tᶜ)
    (Filter.Eventually.of_forall (fun x => (rfl : w x = w x))) hwzeroT
  let q : Space d × Space d → ℝ := fun z =>
    u z.2 * w z.1 * (K t z.1 z.2).toReal
  have hdiff : (fun z => energyIntegrand K t uT w z -
      energyIntegrand K t u w z) =ᵐ[
        (volume : Measure (Space d × Space d)).restrict (D ×ˢ Tᶜ)] q := by
    filter_upwards [hwPair, ae_restrict_mem (hDmeas.prod hT.compl)] with z hwz hz
    dsimp only [energyIntegrand, uT, q]
    rw [Set.indicator_of_mem (hDT' hz.1), Set.indicator_of_notMem hz.2, hwz.2]
    ring
  have hq : IntegrableOn q (D ×ˢ Tᶜ) volume :=
    (hcrossT.sub hcross).congr hdiff
  have hqProd : Integrable q
      (((volume : Measure (Space d)).restrict D).prod
        ((volume : Measure (Space d)).restrict Tᶜ)) := by
    change Integrable q
      ((volume : Measure (Space d × Space d)).restrict (D ×ˢ Tᶜ)) at hq
    rwa [space_pair_restrict_eq_prod] at hq
  have hinner (x : Space d) : (∫ y in Tᶜ, q (x, y)) =
      (1 / 2 : ℝ) * (F x * w x) := by
    have hqpoint : (fun y => q (x, y)) =
        (fun y => (u y * (K t x y).toReal) * w x) := by
      funext y
      dsimp only [q]
      ring
    rw [hqpoint, integral_mul_const]
    dsimp only [F]
    ring
  have hFw : Integrable (fun x => F x * w x)
      ((volume : Measure (Space d)).restrict D) := by
    have heq : (fun x => F x * w x) =
        (fun x => 2 * ∫ y in Tᶜ, q (x, y)) := by
      funext x
      rw [hinner]
      ring
    rw [heq]
    exact hqProd.integral_prod_left.const_mul 2
  have hqvalue : (∫ z in D ×ˢ Tᶜ, q z) =
      (1 / 2 : ℝ) * ∫ x in D, F x * w x := by
    rw [space_pair_restrict_eq_prod, integral_prod q hqProd]
    simp_rw [hinner]
    rw [integral_const_mul]
  have hcrossValue : (∫ z in D ×ˢ Tᶜ, energyIntegrand K t uT w z) -
      (∫ z in D ×ˢ Tᶜ, energyIntegrand K t u w z) =
        (1 / 2 : ℝ) * ∫ x in D, F x * w x := by
    rw [← integral_sub hcrossT hcross]
    exact (integral_congr_ae hdiff).trans hqvalue
  have hnear : (∫ z in T ×ˢ T, energyIntegrand K t uT w z) =
      ∫ z in T ×ˢ T, energyIntegrand K t u w z := by
    apply integral_congr_ae
    have hp := ae_pair_of_ae_restrict heqT heqT
    filter_upwards [hp] with z hz
    simp only [energyIntegrand, hz.1, hz.2]
  have hdecomp := localEnergy_full_integral_decomposition hK t D T hT
    hDT' u w hwzero hfull
  have hdecompT := localEnergy_full_integral_decomposition hK t D T hT
    hDT' uT w hwzero hfullT
  have hform : energyForm K t u w = (1 / 2 : ℝ) *
      ∫ z : Space d × Space d, energyIntegrand K t u w z := by
    unfold energyForm
    rw [integral_space_pair_eq_iterated _ hfull]
    rfl
  have hformT : energyForm K t uT w = (1 / 2 : ℝ) *
      ∫ z : Space d × Space d, energyIntegrand K t uT w z := by
    unfold energyForm
    rw [integral_space_pair_eq_iterated _ hfullT]
    rfl
  refine ⟨hFw, ?_⟩
  change energyForm K t uT w = energyForm K t u w +
    (1 / 2 : ℝ) * ∫ x in D, F x * w x
  rw [hformT, hform, hdecompT, hdecomp, hnear]
  linarith only [hcrossValue]

/-- The unhalved relative truncation identity has coefficient two on the forcing difference. The
quadratic differences are integrable even when the individual terms are not. -/
theorem localEnergy_indicator_relative_increment
    {s lower upper : ℝ} {K : Kernel d}
    (hd : 0 < d) (hs : 0 < s)
    (hK : IsEllipticKernel s lower upper K)
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (t : ℝ) (D T : Set (Space d))
    (hD : Bornology.IsBounded D) (hDmeas : MeasurableSet D)
    (hT : MeasurableSet T) (hDT : closure D ⊆ T)
    (δ : ℝ) (hδ : 0 < δ)
    (hsep : ∀ x ∈ D, ∀ y ∈ Tᶜ, δ ≤ ‖x - y‖)
    (u w : Space d → ℝ) (hu : MemLocalEnergy s D T u)
    (hext : AEMeasurable u ((volume : Measure (Space d)).restrict Tᶜ))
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
    Integrable (fun z =>
      energyIntegrand K t (fun x => T.indicator u x + c * w x)
        (fun x => T.indicator u x + c * w x) z -
        energyIntegrand K t (T.indicator u) (T.indicator u) z)
      (volume : Measure (Space d × Space d)) ∧
    Integrable (fun z =>
      energyIntegrand K t (fun x => T.indicator u x + c * w x)
        (fun x => T.indicator u x + c * w x) z -
        energyIntegrand K t (T.indicator u) (T.indicator u) z)
      ((volume : Measure (Space d × Space d)).restrict ((Dᶜ ×ˢ Dᶜ)ᶜ)) ∧
    ((∫ z in (Dᶜ ×ˢ Dᶜ)ᶜ,
      energyIntegrand K t (fun x => T.indicator u x + c * w x)
        (fun x => T.indicator u x + c * w x) z -
        energyIntegrand K t (T.indicator u) (T.indicator u) z) -
      2 * c * ∫ x in D,
        (2 * ∫ y in Tᶜ, u y * (K t x y).toReal) * w x) =
    (∫ z in (Dᶜ ×ˢ Dᶜ)ᶜ,
      energyIntegrand K t (fun x => u x + c * w x) (fun x => u x + c * w x) z -
        energyIntegrand K t u u z) := by
  let uT := T.indicator u
  have heqT : uT =ᵐ[(volume : Measure (Space d)).restrict T] u := by
    filter_upwards [ae_restrict_mem hT] with x hx
    exact Set.indicator_of_mem hx u
  have heqD : uT =ᵐ[(volume : Measure (Space d)).restrict D] u :=
    ae_restrict_of_ae_restrict_of_subset (subset_closure.trans hDT) heqT
  have huGlobal := localEnergy_aemeasurable_global s D T u hu hext
  have huTGlobal : AEMeasurable uT (volume : Measure (Space d)) :=
    huGlobal.indicator hT
  have huT : MemLocalEnergy s D T uT := by
    refine ⟨huTGlobal.restrict, (memLp_congr_ae heqD).2 hu.2.1, ?_⟩
    rw [fractionalEnergy_congr_ae_restrict s D T heqT]
    exact hu.2.2
  have huTtail : weightedTailNorm s uT < ∞ := by
    apply lt_of_le_of_lt _ hutail
    unfold weightedTailNorm
    apply lintegral_mono
    intro y
    by_cases hy : y ∈ T
    · simpa only [uT, Set.indicator_of_mem hy] using
        (le_refl (ENNReal.ofReal
          (|u y| / (1 + ‖y‖) ^ ((d : ℝ) + 2 * s))))
    · simp only [uT, Set.indicator_of_notMem hy, abs_zero, zero_div,
        ENNReal.ofReal_zero]
      exact bot_le
  have hinc := localEnergy_relative_increment hd hs hK hlower hupper
    t D T hD hDmeas hT hDT δ hδ hsep u w hu hext hutail hw hwzero c
  have hincT := localEnergy_relative_increment hd hs hK hlower hupper
    t D T hD hDmeas hT hDT δ hδ hsep uT w huT huTGlobal.restrict
    huTtail hw hwzero c
  have hpair := (localEnergy_indicator_pairing hd hs hK hlower hupper
    t D T hD hDmeas hT hDT δ hδ hsep u w hu hext hutail hw hwzero).2
  refine ⟨hinc.1, hinc.2.1, hincT.1, hincT.2.1, ?_⟩
  rw [hincT.2.2.2, hincT.2.2.1, hinc.2.2.2, hinc.2.2.1]
  change 4 * c * energyForm K t (T.indicator u) w +
      2 * c ^ 2 * energyForm K t w w -
      2 * c * (∫ x in D, (2 * ∫ y in Tᶜ, u y * (K t x y).toReal) * w x) = _
  rw [hpair]
  ring

end MathLeanDirichletHeatKernelBounds.Internal
