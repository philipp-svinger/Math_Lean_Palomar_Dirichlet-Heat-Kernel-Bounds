/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.Representatives
import Mathlib.MeasureTheory.Measure.OpenPos

/-! Gluing continuous representatives on a relatively open cover. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open Filter MeasureTheory Set
open scoped Topology

/-- Intersecting with an open set preserves density of the interior. -/
theorem inter_subset_closure_interior_of_isOpen {X : Type*} [TopologicalSpace X]
    {S U : Set X} (hS : S ⊆ closure (interior S)) (hU : IsOpen U) :
    U ∩ S ⊆ closure (interior (U ∩ S)) := by
  rw [interior_inter, hU.interior_eq]
  exact (inter_subset_inter_right U hS).trans hU.inter_closure

/-- Representatives on relatively open patches of a measurable set with
dense interior agree on overlaps and glue on the full set. -/
theorem continuousRepresentative_glue_relative_openCover
    {d : ℕ} {ι : Type*} {S : Set (SpaceTime d)}
    (hSm : MeasurableSet S) (hSd : S ⊆ closure (interior S))
    (U : ι → Set (SpaceTime d)) (hU : ∀ i, IsOpen (U i))
    (hCover : S ⊆ ⋃ i, U i)
    (u : SpaceTime d → ℝ) (v : ι → SpaceTime d → ℝ)
    (hv : ∀ i, IsContinuousRepresentativeOn (U i ∩ S) u (v i)) :
    ∃ w : SpaceTime d → ℝ, IsContinuousRepresentativeOn S u w ∧
      ∀ i, EqOn w (v i) (U i ∩ S) := by
  classical
  let index (z : SpaceTime d) (hz : z ∈ S) := Classical.choose (mem_iUnion.mp (hCover hz))
  have hIndex (z : SpaceTime d) (hz : z ∈ S) : z ∈ U (index z hz) :=
    Classical.choose_spec (mem_iUnion.mp (hCover hz))
  let w (z : SpaceTime d) := if hz : z ∈ S then v (index z hz) z else u z
  have hAgree (i j : ι) : EqOn (v i) (v j) ((U i ∩ U j) ∩ S) := by
    have hi : (U i ∩ U j) ∩ S ⊆ U i ∩ S := fun _ h => ⟨h.1.1, h.2⟩
    have hj : (U i ∩ U j) ∩ S ⊆ U j ∩ S := fun _ h => ⟨h.1.2, h.2⟩
    have hvi := continuousRepresentative_restrict hi (hv i)
    have hvj := continuousRepresentative_restrict hj (hv j)
    exact Measure.eqOn_of_ae_eq (hvi.2.symm.trans hvj.2) hvi.1 hvj.1
      (inter_subset_closure_interior_of_isOpen hSd ((hU i).inter (hU j)))
  have hPatch (i : ι) : EqOn w (v i) (U i ∩ S) := by
    intro z hz
    rw [show w z = v (index z hz.2) z from dite_eq_left hz.2]
    exact hAgree (index z hz.2) i ⟨⟨hIndex z hz.2, hz.1⟩, hz.2⟩
  refine ⟨w, ⟨?_, ?_⟩, hPatch⟩
  · intro z hz
    let i := index z hz
    have hzu : z ∈ U i := hIndex z hz
    have hLocal := ((hv i).1.congr (hPatch i)).continuousWithinAt ⟨hzu, hz⟩
    change Tendsto w (𝓝[U i ∩ S] z) (𝓝 (w z)) at hLocal
    rw [nhdsWithin_inter_of_mem (mem_nhdsWithin_of_mem_nhds ((hU i).mem_nhds hzu))] at hLocal
    exact hLocal
  · have hL : IsLindelof S := HereditarilyLindelofSpace.isLindelof S
    obtain ⟨J, hJ, hSubcover⟩ := hL.elim_countable_subcover U hU hCover
    let V (i : ι) := U i ∩ S
    have hSub : S ⊆ ⋃ i ∈ J, V i := by
      intro z hz
      obtain ⟨i, hi, hui⟩ : ∃ i ∈ J, z ∈ U i := by
        simpa only [mem_iUnion, exists_prop] using hSubcover hz
      exact mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨hi, ⟨hui, hz⟩⟩⟩
    apply ae_restrict_of_ae_restrict_of_subset hSub
    apply (ae_eq_restrict_biUnion_iff V hJ u w).mpr
    intro i _
    exact (hv i).2.trans ((hPatch i).symm.aeEq_restrict ((hU i).measurableSet.inter hSm))

end MathLeanDirichletHeatKernelBounds.Internal
