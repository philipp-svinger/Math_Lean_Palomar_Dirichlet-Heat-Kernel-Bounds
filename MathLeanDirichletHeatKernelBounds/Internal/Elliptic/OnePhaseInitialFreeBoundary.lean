/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.OnePhaseInitialZeroSet
public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.OnePhaseInitialNontriviality
public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.OnePhaseContinuousRepresentative
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.OnePhaseIntervalGeometry
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.OnePhaseInteractionEulerOrder
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.ContinuousAEBounds
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Constructions
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith

/-! The initial interval minimizer has an interior free-boundary point.
This assembles the actual variational producers for Step 1 of the pinned
Ros-Oton--Weidner one-dimensional barrier construction. No canonical minimizer
or globally chosen representative is defined. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open MeasureTheory Set
open scoped ENNReal Topology

private theorem initial_interval_preconnected :
    IsPreconnected {x : Space 1 | (-1 : ℝ) < x 0 ∧ x 0 < 0} := by
  let e : Space 1 ≃L[ℝ] ℝ := PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 => ℝ)
  have he (x : Space 1) : e x = x 0 := rfl
  have hset : {x : Space 1 | (-1 : ℝ) < x 0 ∧ x 0 < 0} =
      e.symm '' Ioo (-1 : ℝ) 0 := by
    ext x
    constructor
    · intro hx
      exact ⟨e x, hx, e.symm_apply_apply x⟩
    · rintro ⟨y, hy, rfl⟩
      change -1 < e (e.symm y) ∧ e (e.symm y) < 0
      rw [e.apply_symm_apply]
      exact ⟨hy.1, hy.2⟩
  rw [hset]
  exact isPreconnected_Ioo.image e.symm e.symm.continuous.continuousOn

private theorem continuous_nonnegative_has_positive_phase_boundary
    {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    (w : X → ℝ) (hw : Continuous w) (hnonneg : ∀ x, 0 ≤ w x)
    (hpositive : ∃ x, 0 < w x) (hzero : ∃ x, w x = 0) :
    ∃ x ∈ frontier {y | 0 < w y}, w x = 0 := by
  have hopen : IsOpen {y | 0 < w y} := isOpen_lt continuous_const hw
  have hproper : {y | 0 < w y} ≠ (univ : Set X) := by
    intro hall
    obtain ⟨x, hx⟩ := hzero
    have hpos : 0 < w x := by
      have hmem : x ∈ ({y | 0 < w y} : Set X) := by rw [hall]; trivial
      exact hmem
    rw [hx] at hpos
    exact (lt_irrefl (0 : ℝ)) hpos
  have hboundary : (frontier ({y | 0 < w y} : Set X)).Nonempty :=
    nonempty_frontier_iff.mpr ⟨hpositive, hproper⟩
  obtain ⟨x, hx⟩ := hboundary
  refine ⟨x, hx, le_antisymm ?_ (hnonneg x)⟩
  have hxnot : x ∉ {y | 0 < w y} := by
    have hx' : x ∈ closure {y | 0 < w y} \ {y | 0 < w y} :=
      hopen.frontier_eq ▸ hx
    exact hx'.2
  exact le_of_not_gt hxnot

/-- A uniform penalty threshold produces an actual initial interval minimum,
its continuous AE representative, and a zero on the relative frontier of its
positive phase, both relative to the interval and in the ambient line.
All fractional orders between zero and one are included. -/
theorem exists_one_phase_initial_interval_free_boundary
    {s lower upper : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hlower : 0 < lower) (hupper : lower ≤ upper) :
    ∃ M₀ : ℝ, 1 < M₀ ∧
      ∀ (K0 : Space 1 → Space 1 → ℝ≥0∞),
        IsEllipticKernel s lower upper (fun _ => K0) →
        (∀ x y a : Space 1, K0 (x + a) (y + a) = K0 x y) →
      ∀ M : ℝ, M₀ < M →
      let D : Set (Space 1) := {x | (-1 : ℝ) < x 0 ∧ x 0 < 0}
      ∃ (u : Variational.InteractionLift 1 s D) (w : D → ℝ),
        (∀ᵐ x ∂volume.restrict Dᶜ,
          u x = if 0 ≤ x 0 then 1 else 0) ∧
        (∀ᵐ x ∂volume, 0 ≤ u x ∧ u x ≤ 1) ∧
        (∀ v : Variational.InteractionLift 1 s D,
          (v : Space 1 → ℝ) =ᵐ[volume.restrict Dᶜ] (u : Space 1 → ℝ) →
          (∫ z in (Dᶜ ×ˢ Dᶜ)ᶜ, energyIntegrand (fun _ => K0) 0 u u z) +
              M * (volume (D ∩ {x | 0 < u x})).toReal ≤
            (∫ z in (Dᶜ ×ˢ Dᶜ)ᶜ, energyIntegrand (fun _ => K0) 0 v v z) +
              M * (volume (D ∩ {x | 0 < v x})).toReal) ∧
        Continuous w ∧
        (∀ᵐ x ∂(volume : Measure (Space 1)).comap (Subtype.val : D → Space 1),
          u x.val = w x) ∧
        (∀ x, 0 ≤ w x ∧ w x ≤ 1) ∧
        ∃ x ∈ frontier {y : D | 0 < w y}, w x = 0 ∧
          x.val ∈ frontier (Subtype.val '' {y : D | 0 < w y}) := by
  obtain ⟨M₀, hM₀, hfamily⟩ :=
    exists_one_phase_initial_interval_minimizer_zero_set hs0 hs1 hlower hupper
  refine ⟨M₀, hM₀, ?_⟩
  intro K0 hK htrans M hM
  dsimp only
  let D : Set (Space 1) := {x | (-1 : ℝ) < x 0 ∧ x 0 < 0}
  have hD : IsOpen D := onePhase_initialInterval_geometry.1
  have hbD : Bornology.IsBounded D := onePhase_initialInterval_geometry.2.1
  have hMnonneg : 0 ≤ M := by linarith only [hM₀, hM]
  obtain ⟨g, u, hg, hext, hnonneg, hminimum, hzeroMeasure⟩ :=
    hfamily (fun _ => K0) hK 0 M hM
  have hleft (x : Space 1) (hx : x 0 ≤ -1) : g x = 0 := by
    rw [hg x]
    simp only [clip]
    have hle : x 0 + 1 ≤ 0 := by linarith only [hx]
    rw [min_eq_left (hle.trans (by norm_num)), max_eq_right hle]
  have hright (x : Space 1) (hx : 0 ≤ x 0) : g x = 1 := by
    rw [hg x]
    simp only [clip]
    rw [min_eq_right (by linarith only [hx]), max_eq_left (by norm_num)]
  have hstep := onePhase_initial_interval_exterior_step g u hleft hright hext
  have hupperExterior : ∀ᵐ x ∂volume.restrict Dᶜ, u x ≤ 1 := by
    filter_upwards [hstep] with x hx
    rw [hx]
    split_ifs <;> norm_num
  have heuler := onePhase_interactionLift_minimizer_subsolution
    (by norm_num : 0 < 1) hs0 hs1 hK hlower hupper 0 D hD hbD M hMnonneg u hminimum
  have hle := onePhase_interactionLift_minimizer_le_const
    (by norm_num : 0 < 1) hs0 D hD hbD hK hlower hupper 0 1 u hupperExterior heuler
  have hrange : ∀ᵐ x ∂volume, 0 ≤ u x ∧ u x ≤ 1 := by
    filter_upwards [hnonneg, hle] with x hn hl
    exact ⟨hn, hl⟩
  have hnotZero := onePhase_initial_interval_minimizer_not_ae_zero
    hs0 hs1 hK hlower hupper 0 M hMnonneg u hnonneg hle hstep hminimum
  obtain ⟨w, hw, hrep⟩ := onePhase_bounded_minimizer_continuous_representative_exists
    (by norm_num : 0 < 1) hs0 hs1 hlower hupper K0 hK htrans
    D hD hbD u hrange M hMnonneg hminimum
  let μ : Measure D := volume.comap (Subtype.val : D → Space 1)
  have hrangeD : ∀ᵐ x : D ∂μ, 0 ≤ w x ∧ w x ≤ 1 := by
    have huD := (ae_restrict_iff_subtype hD.measurableSet).mp
      (ae_restrict_of_ae hrange)
    filter_upwards [hrep, huD] with x hx hu
    simpa only [hx] using hu
  have hregular : D ⊆ closure (interior D) := by
    rw [hD.interior_eq]
    exact subset_closure
  have hwupper := Foundations.Regularity.continuous_le_of_ae_le
    volume D hD.measurableSet hregular w hw 1 (hrangeD.mono fun _ h => h.2)
  have hwneg := Foundations.Regularity.continuous_le_of_ae_le
    volume D hD.measurableSet hregular (fun x => -w x) hw.neg 0
    (hrangeD.mono fun _ h => neg_nonpos.mpr h.1)
  have hwnonneg (x : D) : 0 ≤ w x := neg_nonpos.mp (hwneg x)
  have hpositive : ∃ x : D, 0 < w x := by
    by_contra hnone
    apply hnotZero
    apply (ae_restrict_iff_subtype hD.measurableSet).mpr
    filter_upwards [hrep] with x hx
    exact hx.trans (le_antisymm (le_of_not_gt (fun h => hnone ⟨x, h⟩)) (hwnonneg x))
  have hzero : ∃ x : D, w x = 0 := by
    by_contra hnone
    have haeSubtype : ∀ᵐ x : D ∂μ, u x.val ≠ 0 := by
      filter_upwards [hrep] with x hx
      intro huZero
      exact hnone ⟨x, hx.symm.trans huZero⟩
    have haeRestrict : ∀ᵐ x ∂volume.restrict D, u x ≠ 0 :=
      (ae_restrict_iff_subtype hD.measurableSet).mpr haeSubtype
    have hae := (ae_restrict_iff' hD.measurableSet).mp haeRestrict
    rw [ae_iff] at hae
    have hset : {x : Space 1 | ¬ (x ∈ D → u x ≠ 0)} = D ∩ {x | u x = 0} := by
      ext x
      simp only [mem_ofPred_eq, mem_inter_iff, not_imp, not_not]
    rw [hset] at hae
    exact hzeroMeasure.ne' hae
  let : PreconnectedSpace D := Subtype.preconnectedSpace initial_interval_preconnected
  obtain ⟨x, hx, hwzero⟩ := continuous_nonnegative_has_positive_phase_boundary
    w hw hwnonneg hpositive hzero
  have hfrontier : (Subtype.val : D → Space 1) ⁻¹'
      frontier (Subtype.val '' {y : D | 0 < w y}) =
        frontier {y : D | 0 < w y} := by
    rw [hD.isOpenMap_subtypeVal.preimage_frontier_eq_frontier_preimage
      continuous_subtypeVal, Set.preimage_image_eq _ Subtype.val_injective]
  have hxAmbient : x.val ∈ frontier (Subtype.val '' {y : D | 0 < w y}) := by
    change x ∈ (Subtype.val : D → Space 1) ⁻¹'
      frontier (Subtype.val '' {y : D | 0 < w y})
    rw [hfrontier]
    exact hx
  exact ⟨u, w, hstep, hrange, hminimum, hw, hrep,
    (fun x => ⟨hwnonneg x, hwupper x⟩), x, hx, hwzero, hxAmbient⟩

end MathLeanDirichletHeatKernelBounds.Internal
