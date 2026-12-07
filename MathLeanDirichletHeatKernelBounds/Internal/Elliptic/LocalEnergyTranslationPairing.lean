/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.LocalEnergyPairing
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.ZeroExteriorSpace
import Mathlib.MeasureTheory.Group.Prod

/-! A smooth supported test turns local energy and a finite weighted tail into
an integrable displacement pairing for an actual translation-invariant kernel. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open MeasureTheory Set
open scoped ENNReal

variable {d : ℕ}

/-- The actual full-space displacement pairing is integrable for a smooth
compactly supported test, and its iterated integral is twice the public
elliptic bilinear form. The local-energy input has no global `L²` or `Hˢ`
requirement. -/
theorem local_energy_displacement_pairing
    (hd : 0 < d) {s «λ» Λ : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hlambda : 0 < «λ») (hLambda : «λ» ≤ Λ)
    (D U : Set (Space d)) (hD : Bornology.IsBounded D)
    (hDmeas : MeasurableSet D) (hU : MeasurableSet U)
    (hDU : closure D ⊆ U) (δ : ℝ) (hδ : 0 < δ)
    (hsep : ∀ x ∈ D, ∀ y ∈ Uᶜ, δ ≤ ‖x - y‖)
    (K0 : Space d → Space d → ℝ≥0∞)
    (hK : IsEllipticKernel s «λ» Λ (fun _ : ℝ => K0))
    (hKtrans : ∀ x y a : Space d, K0 (x + a) (y + a) = K0 x y)
    (u φ : Space d → ℝ) (hu : MemLocalEnergy s D U u)
    (hext : AEMeasurable u ((volume : Measure (Space d)).restrict Uᶜ))
    (htail : weightedTailNorm s u < ⊤)
    (hφ : ContDiff ℝ (↑(⊤ : ℕ∞)) φ) (hφcompact : HasCompactSupport φ)
    (hφsupport : Function.support φ ⊆ D) :
    AEMeasurable u (volume : Measure (Space d)) ∧
    Integrable
        (fun z : Space d × Space d =>
          (u z.1 - u (z.1 + z.2)) * (φ z.1 - φ (z.1 + z.2)) *
            (K0 0 z.2).toReal)
        ((volume : Measure (Space d)).prod (volume : Measure (Space d))) ∧
      (∫ x : Space d, ∫ h : Space d,
        (u x - u (x + h)) * (φ x - φ (x + h)) * (K0 0 h).toReal
          ∂(volume : Measure (Space d)) ∂(volume : Measure (Space d))) =
        2 * energyForm (fun _ : ℝ => K0) 0 u φ := by
  let μ : Measure (Space d × Space d) :=
    (volume : Measure (Space d)).prod (volume : Measure (Space d))
  let S : Space d × Space d → Space d × Space d :=
    fun z => (z.1, z.1 + z.2)
  let F : Space d × Space d → ℝ :=
    energyIntegrand (fun _ : ℝ => K0) 0 u φ
  let E : Space d × Space d → ℝ :=
    fun z => (u z.1 - u (z.1 + z.2)) * (φ z.1 - φ (z.1 + z.2)) *
      (K0 0 z.2).toReal
  have hφHs : MemHs s φ :=
    memHs_of_contDiff_compact hd hs0 hs1 φ hφ hφcompact
  have hφzeroPoint : ∀ x ∉ D, φ x = 0 := by
    intro x hxD
    by_contra hφx
    have hxSupport : x ∈ Function.support φ := by
      change φ x ≠ 0
      exact hφx
    exact hxD (hφsupport hxSupport)
  have hφzero : ∀ᵐ x ∂(volume : Measure (Space d)).restrict Dᶜ, φ x = 0 := by
    filter_upwards [ae_restrict_mem hDmeas.compl] with x hx
    exact hφzeroPoint x hx
  have huGlobal : AEMeasurable u (volume : Measure (Space d)) :=
    localEnergy_aemeasurable_global s D U u hu hext
  have hsource : Integrable F (volume : Measure (Space d × Space d)) := by
    exact localEnergy_testPair_integrable hd hs0 hK hlambda hLambda
      (0 : ℝ) D U hD hDmeas hU hDU δ hδ hsep u φ hu hext htail hφHs hφzero
  have hsourceProduct : Integrable F μ := by
    change Integrable F
      ((volume : Measure (Space d)).prod (volume : Measure (Space d)))
    rw [← space_pair_volume_eq_prod]
    exact hsource
  have hS : MeasurePreserving S μ μ := by
    dsimp [S, μ]
    exact MeasureTheory.measurePreserving_prod_add _ _
  have hSembed : MeasurableEmbedding S := by
    dsimp [S]
    exact (MeasurableEquiv.shearAddRight (Space d)).measurableEmbedding
  have hshift : Integrable (F ∘ S) μ :=
    hS.integrable_comp_of_integrable hsourceProduct
  have hpoint : ∀ z, (F ∘ S) z = E z := by
    rintro ⟨x, h⟩
    have hkernel : K0 x (x + h) = K0 0 h := by
      have ht := hKtrans 0 h x
      rw [zero_add, add_comm h x] at ht
      exact ht
    dsimp [F, S, E, energyIntegrand]
    rw [hkernel]
  have hE : Integrable E μ :=
    hshift.congr (Filter.Eventually.of_forall hpoint)
  have hEambient : Integrable E (volume : Measure (Space d × Space d)) := by
    rw [space_pair_volume_eq_prod]
    exact hE
  have hchange : (∫ z, E z ∂μ) =
      ∫ z : Space d × Space d, F z ∂(volume : Measure (Space d × Space d)) := by
    calc
      (∫ z, E z ∂μ) = ∫ z, (F ∘ S) z ∂μ := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun z => (hpoint z).symm
      _ = ∫ z, F z ∂μ := hS.integral_comp hSembed F
      _ = ∫ z : Space d × Space d, F z ∂(volume : Measure (Space d × Space d)) := by
        rw [space_pair_volume_eq_prod]
  have henergy : energyForm (fun _ : ℝ => K0) 0 u φ =
      (1 / 2 : ℝ) *
        ∫ z : Space d × Space d, F z ∂(volume : Measure (Space d × Space d)) := by
    unfold energyForm
    rw [integral_space_pair_eq_iterated F hsource]
    rfl
  refine ⟨huGlobal, ?_, ?_⟩
  · change Integrable E μ
    exact hE
  · calc
      (∫ x : Space d, ∫ h : Space d,
        (u x - u (x + h)) * (φ x - φ (x + h)) * (K0 0 h).toReal
          ∂(volume : Measure (Space d)) ∂(volume : Measure (Space d))) =
          ∫ z : Space d × Space d, E z ∂(volume : Measure (Space d × Space d)) := by
            exact (integral_space_pair_eq_iterated E hEambient).symm
      _ = ∫ z : Space d × Space d, F z ∂(volume : Measure (Space d × Space d)) := hchange
      _ = 2 * energyForm (fun _ : ℝ => K0) 0 u φ := by
            rw [henergy]
            ring

end MathLeanDirichletHeatKernelBounds.Internal
