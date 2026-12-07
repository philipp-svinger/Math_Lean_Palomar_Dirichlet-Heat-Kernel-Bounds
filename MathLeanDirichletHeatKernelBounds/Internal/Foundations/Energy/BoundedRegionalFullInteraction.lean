/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.LocalEnergyPairing

/-! A bounded representative has finite interactions from a bounded regional
energy whenever the active set stays separated from the exterior. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open MeasureTheory Set
open scoped ENNReal

/-- A global pointwise bound controls the two omitted cross orientations, so
regional local energy extends to the full interaction region. -/
theorem boundedRegional_memLocalEnergy_full {d : ℕ} (hd : 0 < d)
    {s : ℝ} (hs : 0 < s) {D U : Set (Space d)}
    (hDb : Bornology.IsBounded D) (hD : MeasurableSet D)
    (hU : MeasurableSet U) (hDU : D ⊆ U) {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ x ∈ D, ∀ y ∈ Uᶜ, δ ≤ ‖x - y‖)
    (H : ℝ) (_hH : 0 ≤ H) (u : Space d → ℝ)
    (hu : AEMeasurable u (volume : Measure (Space d)))
    (hbound : ∀ x, |u x| ≤ H)
    (hlocal : MemLocalEnergy s D U u) :
    MemLocalEnergy s D univ u := by
  classical
  obtain ⟨C, hC, hkernel⟩ := separated_exterior_local_product_integral_le
    hd s hs D U hD δ hδ hsep
  let K : ℝ := C * δ ^ (-2 * s)
  have hK : 0 < K := by
    dsimp [K]
    exact mul_pos hC (Real.rpow_pos_of_pos hδ _)
  let μ : Measure (Space d) := volume.restrict D
  let : IsFiniteMeasure μ := (isFiniteMeasure_restrict).2 hDb.measure_lt_top.ne
  let q : Space d → ℝ := fun _ => 4 * H ^ 2
  have hq : IntegrableOn q D volume := by
    change Integrable q μ
    exact integrable_const _
  have hqnn : ∀ x, 0 ≤ q x := by
    intro x
    dsimp [q]
    positivity
  have hqabs : ∀ x, |q x| = q x := fun x => abs_of_nonneg (hqnn x)
  have hrealq : (∫ x in D, |q x|) = ∫ x in D, q x := by
    apply integral_congr_ae
    filter_upwards [] with x
    exact hqabs x
  let F := fractionalEnergyIntegrand s u
  let A := energyInteraction D U
  let B := D ×ˢ Uᶜ
  let E := Uᶜ ×ˢ D
  have hB : MeasurableSet B := hD.prod hU.compl
  have hcover : energyInteraction D univ ⊆ A ∪ B ∪ E := by
    intro z hz'
    have hactive : z.1 ∈ D ∨ z.2 ∈ D := by
      simpa only [energyInteraction, Set.mem_sdiff, mem_prod, mem_univ, true_and,
        mem_compl_iff, not_and_or, not_not] using hz'
    rcases hactive with hx | hy
    · by_cases hyU : z.2 ∈ U
      · exact Or.inl (Or.inl ⟨⟨hDU hx, hyU⟩, fun h => h.1 hx⟩)
      · exact Or.inl (Or.inr ⟨hx, hyU⟩)
    · by_cases hxU : z.1 ∈ U
      · exact Or.inl (Or.inl ⟨⟨hxU, hDU hy⟩, fun h => h.2 hy⟩)
      · exact Or.inr ⟨hxU, hy⟩
  have hswap : (∫⁻ z in E, F z) = ∫⁻ z in B, F z := by
    rw [space_pair_restrict_eq_prod, space_pair_restrict_eq_prod]
    have hf : (fun z : Space d × Space d => F z.swap) = F := by
      funext z
      simp only [F, fractionalEnergyIntegrand, Prod.swap, norm_sub_rev]
      congr 2
      ring
    calc
      _ = ∫⁻ z, F z.swap ∂(volume.restrict Uᶜ).prod (volume.restrict D) := by rw [hf]
      _ = _ := lintegral_prod_swap F
  let G : Space d × Space d → ℝ := fun z =>
    |q z.1| * ‖z.2 - z.1‖ ^ (-((d : ℝ) + 2 * s))
  have hG : IntegrableOn G B volume := by
    exact separated_exterior_local_product_integrable hd s hs D U hD δ hδ hsep q hq
  have hGnn : ∀ z, 0 ≤ G z := by
    intro z
    dsimp [G]
    exact mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _)
  have hnum : ∀ x y, (u x - u y) ^ 2 ≤ 4 * H ^ 2 := by
    intro x y
    have habs : |u x - u y| ≤ 2 * H := by
      calc
        |u x - u y| ≤ |u x - 0| + |0 - u y| := abs_sub_le _ _ _
        _ = |u x| + |u y| := by simp
        _ ≤ H + H := add_le_add (hbound x) (hbound y)
        _ = 2 * H := by ring
    calc
      (u x - u y) ^ 2 = |u x - u y| ^ 2 := (sq_abs _).symm
      _ ≤ (2 * H) ^ 2 := by gcongr
      _ = 4 * H ^ 2 := by ring
  have hdom : ∀ z ∈ B, F z ≤ ENNReal.ofReal (G z) := by
    intro z hz
    have hprod := mul_le_mul_of_nonneg_right (hnum z.1 z.2)
      (Real.rpow_nonneg (norm_nonneg (z.2 - z.1)) (-((d : ℝ) + 2 * s)))
    have hformula : F z = ENNReal.ofReal
        ((u z.1 - u z.2) ^ 2 * ‖z.2 - z.1‖ ^ (-((d : ℝ) + 2 * s))) := by
      simp only [F, fractionalEnergyIntegrand, Real.rpow_neg (norm_nonneg _),
        norm_sub_rev, div_eq_mul_inv]
    rw [hformula]
    apply ENNReal.ofReal_le_ofReal
    simpa [G, q, abs_of_nonneg (show 0 ≤ 4 * H ^ 2 by positivity)] using hprod
  have hcross : (∫⁻ z in B, F z) ≤
      ENNReal.ofReal K * (∫⁻ x in D, ENNReal.ofReal (q x)) := by
    have hkernel' : (∫ z in B, G z) ≤ K * (∫ x in D, |q x|) := by
      simpa only [G, K] using hkernel q hq
    calc
      _ ≤ ∫⁻ z in B, ENNReal.ofReal (G z) := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem hB] with z hz
        exact hdom z hz
      _ = ENNReal.ofReal (∫ z in B, G z) :=
        (ofReal_integral_eq_lintegral_ofReal hG
          (Filter.Eventually.of_forall hGnn)).symm
      _ ≤ ENNReal.ofReal (K * (∫ x in D, |q x|)) :=
        ENNReal.ofReal_le_ofReal hkernel'
      _ = ENNReal.ofReal K * (∫⁻ x in D, ENNReal.ofReal (q x)) := by
        rw [hrealq, ENNReal.ofReal_mul (le_of_lt hK)]
        rw [ofReal_integral_eq_lintegral_ofReal hq
          (Filter.Eventually.of_forall hqnn)]
  have henergyBound : fractionalEnergy s D univ u ≤
      fractionalEnergy s D U u +
        ENNReal.ofReal (2 * K) * (∫⁻ x in D, ENNReal.ofReal (q x)) := by
    calc
      fractionalEnergy s D univ u ≤ ∫⁻ z in A ∪ B ∪ E, F z :=
        lintegral_mono_set hcover
      _ ≤ (∫⁻ z in A ∪ B, F z) + ∫⁻ z in E, F z := lintegral_union_le _ _ _
      _ ≤ ((∫⁻ z in A, F z) + ∫⁻ z in B, F z) + ∫⁻ z in E, F z :=
        add_le_add (lintegral_union_le _ _ _) le_rfl
      _ ≤ fractionalEnergy s D U u +
          ENNReal.ofReal (2 * K) * (∫⁻ x in D, ENNReal.ofReal (q x)) := by
        rw [hswap, add_assoc]
        change (∫⁻ z in A, F z) + _ ≤ (∫⁻ z in A, F z) + _
        apply add_le_add le_rfl
        calc
          _ ≤ _ := add_le_add hcross hcross
          _ = _ := by
            rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
            congr 2
            ring
  have hmass : (∫⁻ x in D, ENNReal.ofReal (q x)) < ∞ := by
    rw [← ofReal_integral_eq_lintegral_ofReal hq
      (Filter.Eventually.of_forall hqnn)]
    exact ENNReal.ofReal_lt_top
  have hfull : fractionalEnergy s D univ u < ∞ :=
    henergyBound.trans_lt (ENNReal.add_lt_top.mpr
      ⟨hlocal.2.2, ENNReal.mul_lt_top ENNReal.ofReal_lt_top hmass⟩)
  refine ⟨?_, hlocal.2.1, hfull⟩
  simpa only [Measure.restrict_univ] using hu

end MathLeanDirichletHeatKernelBounds.Internal
