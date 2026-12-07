/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.FractionalEnergy

/-! Regional energy from local zero exterior data.

Local zero exterior data transfers actual interaction energy and spatial L²
mass to a regional set. The interaction-energy comparison keeps both
orientations present in `energyInteraction`. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory MeasureTheory.Measure Set
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ENNReal

variable {d : ℕ}

private theorem localZero_indicator_ae (D N : Set (Space d))
    (hD : MeasurableSet D) (v : Space d → ℝ)
    (hzero : v =ᵐ[(volume : Measure (Space d)).restrict (N \ D)] 0) :
    v =ᵐ[(volume : Measure (Space d)).restrict N] D.indicator v := by
  have hrestrict :
      ((volume : Measure (Space d)).restrict N).restrict Dᶜ =
        (volume : Measure (Space d)).restrict (N \ D) := by
    rw [Measure.restrict_restrict hD.compl]
    congr 1
    ext x
    simp [and_comm]
  have hzero' : v =ᵐ[((volume : Measure (Space d)).restrict N).restrict Dᶜ] 0 := by
    rw [hrestrict]
    exact hzero
  exact (indicator_ae_eq_of_restrict_compl_ae_eq_zero hD hzero').symm

private theorem fractionalEnergy_regional_eq_integral (s : ℝ)
    (N : Set (Space d)) (v : Space d → ℝ) :
    fractionalEnergy s N N v =
      ∫⁻ z in N ×ˢ N, fractionalEnergyIntegrand s v z
        ∂(volume : Measure (Space d × Space d)) := by
  have hset : energyInteraction N N = N ×ˢ N := by
    ext z
    simp only [energyInteraction, Set.mem_sdiff, Set.mem_prod, Set.mem_compl_iff]
    tauto
  change (∫⁻ z in energyInteraction N N, fractionalEnergyIntegrand s v z
      ∂(volume : Measure (Space d × Space d))) = _
  rw [hset]

private theorem regional_indicator_interaction_le
    (s : ℝ) (D N U : Set (Space d))
    (hD : MeasurableSet D) (hN : MeasurableSet N)
    (hNU : N ⊆ U) (v : Space d → ℝ)
    (hrep : v =ᵐ[(volume : Measure (Space d)).restrict N] D.indicator v) :
    (∫⁻ z in N ×ˢ N, fractionalEnergyIntegrand s (D.indicator v) z
        ∂(volume : Measure (Space d × Space d))) ≤
      fractionalEnergy s D U v := by
  let A : Set (Space d × Space d) := N ×ˢ N
  let B : Set (Space d × Space d) := energyInteraction D U
  let E : Set (Space d × Space d) := (N \ D) ×ˢ (N \ D)
  let C : Set (Space d × Space d) := A \ E
  have hE : MeasurableSet E := (hN.diff hD).prod (hN.diff hD)
  have hDisjointCE : Disjoint C E := by
    apply Set.disjoint_left.mpr
    intro z hzC hzE
    exact hzC.2 hzE
  have hUnion : C ∪ E = A := by
    ext z
    simp only [C, E, A, Set.mem_union, Set.mem_sdiff, Set.mem_prod]
    tauto
  have hOffZero :
      (∫⁻ z in E, fractionalEnergyIntegrand s (D.indicator v) z
        ∂(volume : Measure (Space d × Space d))) = 0 := by
    apply setLIntegral_eq_zero hE
    intro z hz
    have hzD₁ : z.1 ∉ D := hz.1.2
    have hzD₂ : z.2 ∉ D := hz.2.2
    simp [fractionalEnergyIntegrand, hzD₁, hzD₂]
  have hsplit := lintegral_union
    (μ := (volume : Measure (Space d × Space d)))
    (f := fractionalEnergyIntegrand s (D.indicator v)) hE hDisjointCE
  rw [hUnion, hOffZero, add_zero] at hsplit
  have hCB : C ⊆ B := by
    intro z hz
    have hzN : z.1 ∈ N ∧ z.2 ∈ N := by
      simpa only [A, Set.mem_prod] using hz.1
    have hzU : z ∈ U ×ˢ U := ⟨hNU hzN.1, hNU hzN.2⟩
    have hzD : z.1 ∈ D ∨ z.2 ∈ D := by
      by_contra h
      push Not at h
      have hzE : z ∈ E := by
        exact ⟨⟨hzN.1, h.1⟩, ⟨hzN.2, h.2⟩⟩
      exact hz.2 hzE
    exact ⟨hzU, by
      intro hzComp
      have hzComp' : z.1 ∉ D ∧ z.2 ∉ D := by
        simpa only [Set.mem_prod, Set.mem_compl_iff] using hzComp
      exact hzD.elim (fun hx => hzComp'.1 hx) (fun hy => hzComp'.2 hy)⟩
  have hpair := ae_pair_of_ae_restrict (D := N) (U := N) hrep hrep
  have hpairC := ae_restrict_of_ae_restrict_of_subset
    (show C ⊆ N ×ˢ N by exact Set.sdiff_subset) hpair
  have hintegrand :
      fractionalEnergyIntegrand s (D.indicator v) =ᵐ[
        (volume : Measure (Space d × Space d)).restrict C]
        fractionalEnergyIntegrand s v := by
    filter_upwards [hpairC] with z hz
    simp [fractionalEnergyIntegrand, hz.1, hz.2]
  calc
    (∫⁻ z in N ×ˢ N, fractionalEnergyIntegrand s (D.indicator v) z
        ∂(volume : Measure (Space d × Space d))) =
        ∫⁻ z in C, fractionalEnergyIntegrand s (D.indicator v) z
          ∂(volume : Measure (Space d × Space d)) := by
            simpa only [A] using hsplit
    _ = ∫⁻ z in C, fractionalEnergyIntegrand s v z
          ∂(volume : Measure (Space d × Space d)) :=
      lintegral_congr_ae hintegrand
    _ ≤ ∫⁻ z in B, fractionalEnergyIntegrand s v z
          ∂(volume : Measure (Space d × Space d)) :=
      lintegral_mono_set hCB
    _ = fractionalEnergy s D U v := by
      rfl

/-- A local zero-exterior condition makes the regional energy on `N` no larger
than the actual interaction energy on `U`. Pairs in `N × N` outside the active
interaction set have zero cutoff integrand; on the retained pairs, the original
representative is used via its a.e. equality on `N`. -/
theorem fractionalEnergy_localZero_regional_le_interaction
    (s : ℝ) (D N U : Set (Space d))
    (hD : MeasurableSet D) (hN : MeasurableSet N)
    (hNU : N ⊆ U) (v : Space d → ℝ)
    (hzero : v =ᵐ[(volume : Measure (Space d)).restrict (N \ D)] 0) :
    fractionalEnergy s N N v ≤ fractionalEnergy s D U v := by
  have hrep := localZero_indicator_ae D N hD v hzero
  calc
    fractionalEnergy s N N v = fractionalEnergy s N N (D.indicator v) :=
      fractionalEnergy_congr_ae_restrict s N N hrep
    _ = ∫⁻ z in N ×ˢ N, fractionalEnergyIntegrand s (D.indicator v) z
          ∂(volume : Measure (Space d × Space d)) :=
      fractionalEnergy_regional_eq_integral s N (D.indicator v)
    _ ≤ fractionalEnergy s D U v :=
      regional_indicator_interaction_le s D N U hD hN hNU v hrep

/-- The spatial L² norm on `N` is controlled by the original norm on `D`
under local zero exterior data. This estimate also applies when either set has
zero measure. -/
theorem eLpNorm_localZero_le
    (D N : Set (Space d)) (hD : MeasurableSet D) (v : Space d → ℝ)
    (hzero : v =ᵐ[(volume : Measure (Space d)).restrict (N \ D)] 0) :
    eLpNorm v 2 ((volume : Measure (Space d)).restrict N) ≤
      eLpNorm v 2 ((volume : Measure (Space d)).restrict D) := by
  have hrep := localZero_indicator_ae D N hD v hzero
  calc
    eLpNorm v 2 ((volume : Measure (Space d)).restrict N) =
        eLpNorm (D.indicator v) 2 ((volume : Measure (Space d)).restrict N) :=
      eLpNorm_congr_ae hrep
    _ = eLpNorm v 2
        (((volume : Measure (Space d)).restrict N).restrict D) :=
      eLpNorm_indicator_eq_eLpNorm_restrict hD.nullMeasurableSet
    _ = eLpNorm v 2 ((volume : Measure (Space d)).restrict (N ∩ D)) := by
      rw [Measure.restrict_restrict hD, Set.inter_comm D N]
    _ ≤ eLpNorm v 2 ((volume : Measure (Space d)).restrict D) :=
      eLpNorm_mono_measure v
        (Measure.restrict_mono_set (volume : Measure (Space d)) Set.inter_subset_right)

/-- Local zero exterior data transfers finite spatial L² mass and finite actual
interaction energy into `MemLocalEnergy s N N v`, without a global Sobolev
assumption or a finiteness assumption on the regional energy. -/
theorem memLocalEnergy_of_localZero_interaction_finite
    (s : ℝ) (D N U : Set (Space d))
    (hD : MeasurableSet D) (hN : MeasurableSet N)
    (hNU : N ⊆ U) (v : Space d → ℝ)
    (hvN : AEStronglyMeasurable v ((volume : Measure (Space d)).restrict N))
    (hL2 : MemLp v 2 ((volume : Measure (Space d)).restrict D))
    (hEnergy : fractionalEnergy s D U v < ∞)
    (hzero : v =ᵐ[(volume : Measure (Space d)).restrict (N \ D)] 0) :
    MemLocalEnergy s N N v := by
  have hAEM : AEMeasurable v ((volume : Measure (Space d)).restrict N) :=
    hvN.aemeasurable
  have hnorm := eLpNorm_localZero_le D N hD v hzero
  have hnormD : eLpNorm v 2 ((volume : Measure (Space d)).restrict D) < ∞ :=
    hL2.eLpNorm_lt_top
  have hnormN : eLpNorm v 2 ((volume : Measure (Space d)).restrict N) < ∞ :=
    lt_of_le_of_lt hnorm hnormD
  have hL2N : MemLp v 2 ((volume : Measure (Space d)).restrict N) := by
    rwa [memLp_iff_eLpNorm_of_ne_zero (p := 2) (by norm_num)]
  refine ⟨hAEM, hL2N, ?_⟩
  exact lt_of_le_of_lt
    (fractionalEnergy_localZero_regional_le_interaction s D N U hD hN hNU v hzero)
    hEnergy

end MathLeanDirichletHeatKernelBounds.Internal.Variational
