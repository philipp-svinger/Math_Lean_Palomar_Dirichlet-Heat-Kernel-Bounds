/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.LocalEnergyPairing
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.MixedNormsSections
public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.Topology.MetricSpace.Bounded

/-! Recovery of the omitted exterior interactions in the public energy class. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal
open MathLeanDirichletHeatKernelBounds.Internal

/-- Compact closure inside the public buffer gives one separation radius. -/
theorem publicBuffer_separation {d : ℕ} {D U : Set (Space d)}
    (hD : Bornology.IsBounded D) (hU : IsOpen U) (hDU : closure D ⊆ U) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ D, ∀ y ∈ Uᶜ, δ ≤ ‖x - y‖ := by
  have hc : IsCompact (closure D) :=
    hD.isCompact_closure
  obtain ⟨δ, hδ, hsub⟩ := hc.exists_thickening_subset_open hU hDU
  refine ⟨δ, hδ, ?_⟩
  intro x hx y hy
  by_contra h
  have hyball : y ∈ Metric.ball x δ := by
    simpa only [Metric.mem_ball, dist_eq_norm, norm_sub_rev] using lt_of_not_ge h
  exact hy (hsub ((Metric.ball_subset_thickening (subset_closure hx) δ) hyball))

/-- With zero exterior values, the omitted interactions are bounded by the
interior squared mass. The constant is chosen before the function. -/
theorem zeroExterior_energy_buffer_bound {d : ℕ} (hd : 0 < d)
    {s : ℝ} (hs : 0 < s) {D U : Set (Space d)} (hD : MeasurableSet D)
    (hU : MeasurableSet U) (hDU : D ⊆ U) {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ x ∈ D, ∀ y ∈ Uᶜ, δ ≤ ‖x - y‖) :
    ∃ C : ℝ, 0 < C ∧ ∀ (v : Space d → ℝ),
      MemLp v 2 (volume.restrict D) → (∀ x ∉ D, v x = 0) →
      fractionalEnergy s univ univ v ≤ fractionalEnergy s D U v +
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
      simpa only [energyInteraction, mem_sdiff, mem_prod, mem_univ, true_and,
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
      have hyD : z.2 ∉ D := fun hy => hzB.2 (hDU hy)
      simp only [F, fractionalEnergyIntegrand, hz _ hyD, sub_zero,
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
    fractionalEnergy s univ univ v = fractionalEnergy s D univ v :=
      (fractionalEnergy_zeroExterior_eq_global s D hD v hz).symm
    _ ≤ ∫⁻ z in A ∪ B ∪ E, F z := lintegral_mono_set hcover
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

/-- A measurable zero-exterior function with the public local energy and
interior product L² bounds has finite integrated global energy. -/
theorem zeroExterior_integratedEnergy {d : ℕ} (hd : 0 < d)
    {s : ℝ} (hs : 0 < s) {I : Set ℝ} {D U : Set (Space d)}
    (hD : IsOpen D) (hb : Bornology.IsBounded D)
    (hU : IsOpen U) (hDU : closure D ⊆ U)
    (u : SpaceTime d → ℝ) (hu : Measurable u)
    (hL2 : MemLp u 2 (volume.restrict (I ×ˢ D)))
    (hE : (∫⁻ t in I, fractionalEnergy s D U (fun x => u (t, x))) < ∞)
    (hz : ∀ t x, x ∉ D → u (t, x) = 0) :
    (∫⁻ t in I, fractionalEnergy s univ univ (fun x => u (t, x))) < ∞ := by
  obtain ⟨δ, hδ, hsep⟩ := publicBuffer_separation hb hU hDU
  obtain ⟨C, hC, hbound⟩ := zeroExterior_energy_buffer_bound hd hs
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
  have hle : (∫⁻ t in I, fractionalEnergy s univ univ (fun x => u (t, x))) ≤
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

/-- Recover full-space L² and global integrated energy from exactly the public
predicate and an a.e. zero exterior condition. No equation or kernel bound is
needed for this spatial recovery. -/
theorem publicZeroExterior_fullEnergy {d : ℕ} (hd : 0 < d) {s : ℝ}
    (hs : 0 < s) {I : Set ℝ} {D : Set (Space d)} {K : Kernel d}
    {u f : SpaceTime d → ℝ} (hu : IsWeakSolution s K I D u f)
    (hz : u =ᵐ[volume.restrict (I ×ˢ Dᶜ)] 0) :
    MemLp u 2 (volume.restrict (I ×ˢ univ)) ∧
      (∫⁻ t in I, fractionalEnergy s univ univ (fun x => u (t, x))) < ∞ := by
  classical
  rcases hu with ⟨hI, hD, hb, hum, _, _, h22, ⟨U, hU, hDU, hE⟩, _, _⟩
  let μ : Measure (SpaceTime d) := volume.restrict (I ×ˢ univ)
  let S : Set (SpaceTime d) := univ ×ˢ D
  have hS : MeasurableSet S := MeasurableSet.univ.prod hD.measurableSet
  have hμD : μ.restrict S = volume.restrict (I ×ˢ D) := by
    rw [Measure.restrict_restrict hS]
    congr 1
    ext z
    simp [S, and_comm]
  have hμDc : μ.restrict Sᶜ = volume.restrict (I ×ˢ Dᶜ) := by
    rw [Measure.restrict_restrict hS.compl]
    congr 1
    ext z
    simp [S, and_comm]
  let Φ : SpaceTime d → ℝ := S.indicator (hum.mk u)
  have hΦ : Measurable Φ := hum.measurable_mk.indicator hS
  have hz' : u =ᵐ[μ.restrict Sᶜ] 0 := by rwa [hμDc]
  have heq : u =ᵐ[μ] Φ := by
    filter_upwards [(indicator_ae_eq_of_restrict_compl_ae_eq_zero hS hz'),
      hum.ae_eq_mk] with z hi hm
    by_cases hzS : z ∈ S
    · simpa [Φ, hzS] using hm
    · simpa [Φ, hzS] using hi.symm
  have heqD : u =ᵐ[volume.restrict (I ×ˢ D)] Φ := by
    rw [← hμD]
    exact heq.filter_mono (ae_mono Measure.restrict_le_self)
  have hΦ22 : mixedLpNorm 2 2 I D Φ < ∞ := by
    rw [← mixedLpNorm_congr_ae 2 2 I D heqD]
    exact h22
  have hΦL2D : MemLp Φ 2 (volume.restrict (I ×ˢ D)) := by
    rw [mixedLpNorm_two_two_eq_prod I D Φ hΦ] at hΦ22
    exact (memLp_iff_eLpNorm_of_ne_zero (by norm_num)).2 hΦ22
  have hΦzero : ∀ t x, x ∉ D → Φ (t, x) = 0 := by
    intro t x hx
    simp [Φ, S, hx]
  have hΦL2 : MemLp Φ 2 μ := by
    have hi := (memLp_indicator_iff_restrict hS.nullMeasurableSet).mpr (hμD ▸ hΦL2D)
    have hid : S.indicator Φ = Φ := by
      simp only [Φ, Set.indicator_indicator, inter_self]
    rwa [hid] at hi
  have hslices : ∀ᵐ t ∂volume.restrict I,
      (fun x => u (t, x)) =ᵐ[volume] (fun x => Φ (t, x)) := by
    simpa only [Measure.restrict_univ, Filter.EventuallyEq] using
      ae_slices_of_ae_spacetime_restrict heq
  have hΦE : (∫⁻ t in I, fractionalEnergy s D U (fun x => Φ (t, x))) < ∞ := by
    convert hE using 1
    apply lintegral_congr_ae
    filter_upwards [hslices] with t ht
    exact (fractionalEnergy_congr_ae s D U ht).symm
  have hfull := zeroExterior_integratedEnergy hd hs hD hb hU hDU
    Φ hΦ hΦL2D hΦE hΦzero
  refine ⟨hΦL2.ae_eq heq.symm, ?_⟩
  convert hfull using 1
  apply lintegral_congr_ae
  filter_upwards [hslices] with t ht
  exact fractionalEnergy_congr_ae s univ univ ht

end MathLeanDirichletHeatKernelBounds.Internal.Variational
