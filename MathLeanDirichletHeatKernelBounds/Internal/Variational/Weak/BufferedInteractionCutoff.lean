/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.ZeroExteriorEnergy

/-! Full interaction energy after cutting off beyond the public buffer.
No energy between two exterior points or global Hs membership is asserted. -/

@[expose] public section
noncomputable section
namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set Filter
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ENNReal

/-- If a function vanishes outside the buffer, the omitted interactions with D
are controlled by its interior squared mass. The constant precedes the function. -/
theorem bufferSupported_interactionEnergy_bound {d : ℕ} (hd : 0 < d)
    {s : ℝ} (hs : 0 < s) {D U : Set (Space d)} (hD : MeasurableSet D)
    (hU : MeasurableSet U) (hDU : D ⊆ U) {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ x ∈ D, ∀ y ∈ Uᶜ, δ ≤ ‖x - y‖) :
    ∃ C : ℝ, 0 < C ∧ ∀ (v : Space d → ℝ),
      MemLp v 2 (volume.restrict D) → (∀ x ∉ U, v x = 0) →
      fractionalEnergy s D univ v ≤ fractionalEnergy s D U v +
        ENNReal.ofReal C * (∫⁻ x in D, ENNReal.ofReal (v x ^ 2)) := by
  classical
  obtain ⟨C, hC, hbound⟩ := separated_exterior_local_product_integral_le
    hd s hs D U hD δ hδ hsep
  refine ⟨2 * (C * δ ^ (-2 * s)),
    mul_pos (by norm_num) (mul_pos hC (Real.rpow_pos_of_pos hδ _)), ?_⟩
  intro v hv hz
  let F := fractionalEnergyIntegrand s v
  let A := energyInteraction D U
  let B := D ×ˢ Uᶜ
  let E := Uᶜ ×ˢ D
  have hA : MeasurableSet A := (hU.prod hU).diff (hD.compl.prod hD.compl)
  have hB : MeasurableSet B := hD.prod hU.compl
  have hE : MeasurableSet E := hU.compl.prod hD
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
  have hq : IntegrableOn (fun x => v x ^ 2) D volume := hv.integrable_sq
  have hp := separated_exterior_local_product_integrable
    hd s hs D U hD δ hδ hsep (fun x => v x ^ 2) hq
  have hcross : (∫⁻ z in B, F z) ≤
      ENNReal.ofReal (C * δ ^ (-2 * s)) *
        (∫⁻ x in D, ENNReal.ofReal (v x ^ 2)) := by
    have heq : (∫⁻ z in B, F z) = ∫⁻ z in B,
        ENNReal.ofReal (|v z.1 ^ 2| * ‖z.2 - z.1‖ ^ (-((d : ℝ) + 2 * s))) := by
      apply setLIntegral_congr_fun hB
      intro z hzB
      simp only [F, fractionalEnergyIntegrand, hz _ hzB.2, sub_zero,
        abs_sq, Real.rpow_neg (norm_nonneg _),
        norm_sub_rev, div_eq_mul_inv]
    rw [heq, ← ofReal_integral_eq_lintegral_ofReal hp
      (Filter.Eventually.of_forall (fun z =>
        mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _)))]
    have hb := ENNReal.ofReal_le_ofReal (hbound (fun x => v x ^ 2) hq)
    simpa only [abs_sq,
      ENNReal.ofReal_mul (mul_nonneg hC.le (Real.rpow_nonneg hδ.le _)),
      ofReal_integral_eq_lintegral_ofReal hq
        (Filter.Eventually.of_forall (fun x => sq_nonneg (v x)))] using hb
  calc
    fractionalEnergy s D univ v ≤ ∫⁻ z in A ∪ B ∪ E, F z :=
      lintegral_mono_set hcover
    _ ≤ (∫⁻ z in A ∪ B, F z) + ∫⁻ z in E, F z := lintegral_union_le _ _ _
    _ ≤ ((∫⁻ z in A, F z) + ∫⁻ z in B, F z) + ∫⁻ z in E, F z :=
      add_le_add (lintegral_union_le _ _ _) le_rfl
    _ ≤ fractionalEnergy s D U v +
        ENNReal.ofReal (2 * (C * δ ^ (-2 * s))) *
          (∫⁻ x in D, ENNReal.ofReal (v x ^ 2)) := by
      rw [hswap, add_assoc]
      change (∫⁻ z in A, F z) + _ ≤ (∫⁻ z in A, F z) + _
      apply add_le_add le_rfl
      calc
        _ ≤ _ := add_le_add hcross hcross
        _ = _ := by rw [← add_mul, ← ENNReal.ofReal_add (by positivity)
          (by positivity)]; congr 2; ring

/-- A measurable function supported in the buffer has finite full interaction
energy from local buffered energy and interior product L². -/
theorem bufferSupported_integratedInteractionEnergy {d : ℕ} (hd : 0 < d)
    {s : ℝ} (hs : 0 < s) {I : Set ℝ} {D U : Set (Space d)}
    (hD : IsOpen D) (hb : Bornology.IsBounded D)
    (hU : IsOpen U) (hDU : closure D ⊆ U)
    (u : SpaceTime d → ℝ) (hu : Measurable u)
    (hL2 : MemLp u 2 (volume.restrict (I ×ˢ D)))
    (hE : (∫⁻ t in I, fractionalEnergy s D U (fun x => u (t, x))) < ∞)
    (hz : ∀ t x, x ∉ U → u (t, x) = 0) :
    (∫⁻ t in I, fractionalEnergy s D univ (fun x => u (t, x))) < ∞ := by
  obtain ⟨δ, hδ, hsep⟩ := publicBuffer_separation hb hU hDU
  obtain ⟨C, hC, hbound⟩ := bufferSupported_interactionEnergy_bound hd hs
    hD.measurableSet hU.measurableSet (subset_closure.trans hDU) hδ hsep
  have hslices : ∀ᵐ t ∂volume.restrict I,
      MemLp (fun x => u (t, x)) 2 (volume.restrict D) := by
    have hi := hL2.integrable_sq
    rw [spacetime_restrict_eq_prod] at hi
    filter_upwards [hi.prod_right_ae] with t ht
    exact (memLp_two_iff_integrable_sq
      ((hu.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable)).mpr ht
  have hmass : (∫⁻ t in I, ∫⁻ x in D, ENNReal.ofReal (u (t, x) ^ 2)) < ∞ := by
    have hi := hL2.integrable_sq
    have hfin : (∫⁻ z, ‖u z ^ 2‖ₑ ∂volume.restrict (I ×ˢ D)) < ∞ := hi.2
    rw [spacetime_restrict_eq_prod] at hfin
    have hnn : (fun z : SpaceTime d => ‖u z ^ 2‖ₑ) =
        (fun z => ENNReal.ofReal (u z ^ 2)) := by
      funext z
      rw [Real.eNorm_eq_ofReal (sq_nonneg _)]
    rw [hnn, lintegral_prod _ ((hu.pow_const 2).ennreal_ofReal.aemeasurable)] at hfin
    exact hfin
  have hm : Measurable (fun t => ∫⁻ x in D, ENNReal.ofReal (u (t, x) ^ 2)) :=
    ((hu.pow_const 2).ennreal_ofReal).lintegral_prod_right
  have hlocal : Measurable (fun t => fractionalEnergy s D U (fun x => u (t, x))) :=
    (by
      unfold fractionalEnergy
      exact ((by fun_prop : Measurable (fun z : ℝ × Space d × Space d =>
        ENNReal.ofReal ((u (z.1, z.2.1) - u (z.1, z.2.2)) ^ 2 /
          ‖z.2.1 - z.2.2‖ ^ ((d : ℝ) + 2 * s))))).lintegral_prod_right)
  have hle : (∫⁻ t in I, fractionalEnergy s D univ (fun x => u (t, x))) ≤
      (∫⁻ t in I, fractionalEnergy s D U (fun x => u (t, x))) +
        ENNReal.ofReal C * (∫⁻ t in I, ∫⁻ x in D, ENNReal.ofReal (u (t, x) ^ 2)) := by
    calc
      _ ≤ ∫⁻ t in I, fractionalEnergy s D U (fun x => u (t, x)) +
          ENNReal.ofReal C * (∫⁻ x in D, ENNReal.ofReal (u (t, x) ^ 2)) := by
        apply lintegral_mono_ae
        filter_upwards [hslices] with t ht
        exact hbound _ ht (hz t)
      _ = _ := by
        rw [lintegral_add_left hlocal, lintegral_const_mul _ hm]
  exact hle.trans_lt (ENNReal.add_lt_top.mpr
    ⟨hE, ENNReal.mul_lt_top ENNReal.ofReal_lt_top hmass⟩)


/-- Cutting off only outside the public buffer recovers finite full interaction
energy while leaving every original interior value unchanged. The original
function has only buffered energy, and need not belong to global L² or Hs. -/
theorem bufferCutoff_integratedInteractionEnergy {d : ℕ} (hd : 0 < d)
    {s : ℝ} (hs : 0 < s) {I : Set ℝ} {D U : Set (Space d)}
    (hD : IsOpen D) (hb : Bornology.IsBounded D)
    (hU : IsOpen U) (hDU : closure D ⊆ U)
    (u : SpaceTime d → ℝ)
    (hu : AEStronglyMeasurable u (volume.restrict (I ×ˢ univ)))
    (hL2 : MemLp u 2 (volume.restrict (I ×ˢ D)))
    (hE : (∫⁻ t in I, fractionalEnergy s D U (fun x => u (t, x))) < ∞) :
    let w := (univ ×ˢ U).indicator u
    (∫⁻ t in I, fractionalEnergy s D univ (fun x => w (t, x))) < ∞ := by
  classical
  let S : Set (SpaceTime d) := univ ×ˢ U
  let w := S.indicator u
  let Φ := S.indicator (hu.mk u)
  have hS : MeasurableSet S := MeasurableSet.univ.prod hU.measurableSet
  have hΦ : Measurable Φ := hu.measurable_mk.indicator hS
  have heq : w =ᵐ[volume.restrict (I ×ˢ univ)] Φ := by
    filter_upwards [hu.ae_eq_mk] with z hz
    by_cases hzS : z ∈ S
    · simpa only [w, Φ, indicator_of_mem hzS] using hz
    · simp only [w, Φ, indicator_of_notMem hzS]
  have huD : u =ᵐ[volume.restrict (I ×ˢ D)] Φ := by
    have hm := hu.ae_eq_mk.filter_mono (ae_mono
      (Measure.restrict_mono (prod_mono_right (subset_univ D)) le_rfl))
    have hmem : ∀ᵐ z ∂volume.restrict (I ×ˢ D), z.2 ∈ D := by
      have hset : I ×ˢ D ⊆ univ ×ˢ D := prod_mono (subset_univ I) Subset.rfl
      exact (ae_restrict_of_ae_restrict_of_subset hset
        (ae_restrict_mem (MeasurableSet.univ.prod hD.measurableSet))).mono fun _ hz => hz.2
    filter_upwards [hm, hmem] with z hz hzD
    have hzS : z ∈ S := ⟨mem_univ _, hDU (subset_closure hzD)⟩
    simpa only [Φ, indicator_of_mem hzS] using hz
  have hΦL2 : MemLp Φ 2 (volume.restrict (I ×ˢ D)) := hL2.ae_eq huD
  have huslices : ∀ᵐ t ∂volume.restrict I,
      (fun x => u (t, x)) =ᵐ[volume] (fun x => hu.mk u (t, x)) := by
    simpa only [Measure.restrict_univ, Filter.EventuallyEq] using
      ae_slices_of_ae_spacetime_restrict hu.ae_eq_mk
  have hlocalEq : (fun t => fractionalEnergy s D U (fun x => Φ (t, x))) =ᵐ[
      volume.restrict I] (fun t => fractionalEnergy s D U (fun x => u (t, x))) := by
    filter_upwards [huslices] with t ht
    apply fractionalEnergy_congr_ae_restrict
    filter_upwards [ae_restrict_of_ae ht, ae_restrict_mem hU.measurableSet] with x hx hxU
    have htS : (t, x) ∈ S := ⟨mem_univ _, hxU⟩
    simpa only [Φ, indicator_of_mem htS] using hx.symm
  have hΦE : (∫⁻ t in I, fractionalEnergy s D U (fun x => Φ (t, x))) < ∞ := by
    rwa [lintegral_congr_ae hlocalEq]
  have hΦzero : ∀ t x, x ∉ U → Φ (t, x) = 0 := by
    intro t x hx
    simp [Φ, S, hx]
  have hfull := bufferSupported_integratedInteractionEnergy hd hs hD hb hU hDU
    Φ hΦ hΦL2 hΦE hΦzero
  have hwslices : ∀ᵐ t ∂volume.restrict I,
      (fun x => w (t, x)) =ᵐ[volume] (fun x => Φ (t, x)) := by
    simpa only [Measure.restrict_univ, Filter.EventuallyEq] using
      ae_slices_of_ae_spacetime_restrict heq
  have hfullEq : (fun t => fractionalEnergy s D univ (fun x => w (t, x))) =ᵐ[
      volume.restrict I] (fun t => fractionalEnergy s D univ (fun x => Φ (t, x))) := by
    filter_upwards [hwslices] with t ht
    exact fractionalEnergy_congr_ae s D univ ht
  change (∫⁻ t in I, fractionalEnergy s D univ (fun x => w (t, x))) < ∞
  rwa [lintegral_congr_ae hfullEq]

end MathLeanDirichletHeatKernelBounds.Internal.Variational
