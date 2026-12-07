/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.OnePhaseContinuousRepresentative
import Mathlib.MeasureTheory.Measure.OpenPos

/-! A bounded one-phase interaction-lift minimum has a globally bounded raw
representative that is continuous on its open domain and remains a minimum in
the original same-exterior interaction-lift class. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open MeasureTheory Set
open Variational
open scoped ENNReal

/-- A bounded one-phase interaction-lift minimum admits a raw representative
that is continuous on the domain, pointwise between zero and one globally,
and still minimizes the original active-energy functional against every
same-exterior interaction lift. -/
theorem onePhase_bounded_minimizer_continuous_interactionLift_exists
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ}
    (hs : 0 < s) (hs1 : s < 1) (hlower : 0 < lower) (hupper : lower ≤ upper) :
      ∀ (K0 : Space d → Space d → ℝ≥0∞),
        IsEllipticKernel s lower upper (fun _ => K0) →
      (∀ x y a : Space d, K0 (x+a) (y+a) = K0 x y) →
      ∀ (D : Set (Space d)), IsOpen D → Bornology.IsBounded D →
      ∀ (u : InteractionLift d s D),
      (∀ᵐ x ∂volume, 0 ≤ u x ∧ u x ≤ 1) →
      ∀ M : ℝ, 0 ≤ M →
      (∀ z : InteractionLift d s D,
        (z : Space d → ℝ) =ᵐ[volume.restrict Dᶜ] (u : Space d → ℝ) →
        (∫ y in (Dᶜ ×ˢ Dᶜ)ᶜ,
            energyIntegrand (fun _ => K0) 0 u u y) +
            M * (volume (D ∩ {x | 0 < u x})).toReal ≤
          (∫ y in (Dᶜ ×ˢ Dᶜ)ᶜ,
            energyIntegrand (fun _ => K0) 0 z z y) +
            M * (volume (D ∩ {x | 0 < z x})).toReal) →
      ∃ v : InteractionLift d s D,
        (v : Space d → ℝ) =ᵐ[volume] (u : Space d → ℝ) ∧
        ContinuousOn (v : Space d → ℝ) D ∧
        (∀ x, 0 ≤ v x ∧ v x ≤ 1) ∧
        ∀ z : InteractionLift d s D,
          (z : Space d → ℝ) =ᵐ[volume.restrict Dᶜ] (v : Space d → ℝ) →
          (∫ y in (Dᶜ ×ˢ Dᶜ)ᶜ,
              energyIntegrand (fun _ => K0) 0 v v y) +
              M * (volume (D ∩ {x | 0 < v x})).toReal ≤
            (∫ y in (Dᶜ ×ˢ Dᶜ)ᶜ,
              energyIntegrand (fun _ => K0) 0 z z y) +
              M * (volume (D ∩ {x | 0 < z x})).toReal := by
  classical
  intro K0 hK htrans D hD hbD u hu M hM hminimum
  obtain ⟨w, hwcont, hwrep⟩ :=
    onePhase_bounded_minimizer_continuous_representative_exists
      hd hs hs1 hlower hupper K0 hK htrans D hD hbD u hu M hM hminimum
  let μD : Measure D :=
    (volume : Measure (Space d)).comap (Subtype.val : D → Space d)
  have hμDopen : μD.IsOpenPosMeasure := by
    dsimp [μD]
    exact Measure.IsOpenPosMeasure.comap (volume : Measure (Space d))
      hD.isOpenEmbedding_subtypeVal
  let : μD.IsOpenPosMeasure := hμDopen
  have huD : ∀ᵐ x : D ∂μD, 0 ≤ u x.val ∧ u x.val ≤ 1 := by
    have hrestrict : ∀ᵐ x ∂(volume : Measure (Space d)).restrict D,
        0 ≤ u x ∧ u x ≤ 1 := ae_restrict_of_ae hu
    have hsub := (ae_restrict_iff_subtype hD.measurableSet).mp hrestrict
    filter_upwards [hsub] with x hx
    exact hx
  have hwbound : ∀ᵐ x : D ∂μD, 0 ≤ w x ∧ w x ≤ 1 := by
    filter_upwards [hwrep, huD] with x hx hu'
    rw [← hx]
    exact hu'
  let wlo : D → ℝ := fun x => (0 : ℝ) ⊔ w x
  have hwloCont : Continuous wlo := by
    dsimp [wlo]
    exact continuous_const.sup hwcont
  have hwloAE : wlo =ᵐ[μD] w := by
    filter_upwards [hwbound] with x hx
    change (0 : ℝ) ⊔ w x = w x
    apply le_antisymm
    · exact sup_le_iff.mpr ⟨hx.1, le_rfl⟩
    · exact le_sup_right
  have hwloEq : wlo = w :=
    Measure.eq_of_ae_eq (μ := μD) hwloAE hwloCont hwcont
  let whi : D → ℝ := fun x => (1 : ℝ) ⊓ w x
  have hwhiCont : Continuous whi := by
    dsimp [whi]
    exact continuous_const.inf hwcont
  have hwhiAE : whi =ᵐ[μD] w := by
    filter_upwards [hwbound] with x hx
    change (1 : ℝ) ⊓ w x = w x
    apply le_antisymm
    · exact inf_le_right
    · exact le_inf hx.2 le_rfl
  have hwhiEq : whi = w :=
    Measure.eq_of_ae_eq (μ := μD) hwhiAE hwhiCont hwcont
  have hwlo_nonneg (x : D) : 0 ≤ w x := by
    calc
      0 ≤ (0 : ℝ) ⊔ w x := le_sup_left
      _ = w x := congrFun hwloEq x
  have hwhi_le_one (x : D) : w x ≤ 1 := by
    calc
      w x = (1 : ℝ) ⊓ w x := (congrFun hwhiEq x).symm
      _ ≤ 1 := inf_le_left
  let v : Space d → ℝ := fun x =>
    if hx : x ∈ D then w ⟨x, hx⟩ else max 0 (min (u x) 1)
  have hrepRestrict : ∀ᵐ x ∂(volume : Measure (Space d)).restrict D,
      ∀ hx : x ∈ D, u x = w ⟨x, hx⟩ := by
    apply (ae_restrict_iff_subtype hD.measurableSet).2
    filter_upwards [hwrep] with x hx
    intro hxD
    exact hx
  have hinside : v =ᵐ[(volume : Measure (Space d)).restrict D] u := by
    filter_upwards [hrepRestrict, ae_restrict_mem hD.measurableSet] with x hxrep hxD
    simpa only [v, dite_eq_left hxD] using (hxrep hxD).symm
  have houtside : v =ᵐ[(volume : Measure (Space d)).restrict Dᶜ] u := by
    filter_upwards [ae_restrict_of_ae hu, ae_restrict_mem hD.measurableSet.compl] with x hxrange hxD
    have hxnot : x ∉ D := hxD
    simp only [v, dite_eq_right hxnot, min_eq_left hxrange.2,
      max_eq_right hxrange.1]
  have hglobal : v =ᵐ[volume] u :=
    ae_of_ae_restrict_of_ae_restrict_compl D hinside houtside
  have hphaseSet : (D ∩ {x | 0 < v x}) =ᵐ[volume]
      (D ∩ {x | 0 < u x}) := by
    filter_upwards [hglobal] with x hx
    simp only [mem_inter_iff, mem_ofPred_eq, hx]
  have hphase : (volume (D ∩ {x | 0 < v x})).toReal =
      (volume (D ∩ {x | 0 < u x})).toReal :=
    congrArg ENNReal.toReal (measure_congr hphaseSet)
  have henergy :
      (∫ y in (Dᶜ ×ˢ Dᶜ)ᶜ, energyIntegrand (fun _ => K0) 0 v v y) =
        (∫ y in (Dᶜ ×ˢ Dᶜ)ᶜ, energyIntegrand (fun _ => K0) 0 u u y) := by
    have hp := ae_pair_of_ae hglobal hglobal
    rw [← space_pair_volume_eq_prod] at hp
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae hp] with y hy
    simp only [energyIntegrand, hy.1, hy.2]
  refine ⟨⟨v, ⟨?_, ?_, ?_⟩, ?_⟩, ?_, ?_, ?_, ?_⟩
  · have hglobalUniv : v =ᵐ[(volume : Measure (Space d)).restrict Set.univ] u := by
      simpa only [Measure.restrict_univ] using hglobal
    exact u.localEnergy.1.congr hglobalUniv.symm
  · exact (memLp_congr_ae (ae_restrict_of_ae hglobal)).2 u.localEnergy.2.1
  · rw [fractionalEnergy_congr_ae s D Set.univ hglobal]
    exact u.localEnergy.2.2
  · rw [weightedTailNorm_congr_ae s hglobal]
    exact u.tail
  · exact hglobal
  · apply continuousOn_iff_continuous_domRestrict.mpr
    have hdom : D.domRestrict v = w := by
      funext x
      exact dite_eq_left x.property
    rw [hdom]
    exact hwcont
  · intro x
    by_cases hx : x ∈ D
    · simp only [v, dite_eq_left hx]
      exact ⟨hwlo_nonneg ⟨x, hx⟩, hwhi_le_one ⟨x, hx⟩⟩
    · simp only [v, dite_eq_right hx]
      constructor
      · exact le_max_left _ _
      · exact max_le_iff.mpr ⟨by norm_num, min_le_right _ _⟩
  · intro z hz
    have hz' : (z : Space d → ℝ) =ᵐ[volume.restrict Dᶜ]
        (u : Space d → ℝ) := hz.trans (ae_restrict_of_ae hglobal)
    have hminz := hminimum z hz'
    rw [← henergy, ← hphase] at hminz
    exact hminz

end MathLeanDirichletHeatKernelBounds.Internal
