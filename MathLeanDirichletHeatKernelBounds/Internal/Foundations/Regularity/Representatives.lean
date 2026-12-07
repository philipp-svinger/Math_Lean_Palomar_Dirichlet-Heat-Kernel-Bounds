/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.HolderTools
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.DomainDensity
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.Topology.Compactness.Lindelof
public import Mathlib.Topology.Piecewise

/-! Uniqueness and gluing of continuous space-time representatives. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open Set MeasureTheory

variable {d : ℕ}

/-- A continuous representative of an almost-everywhere class is unique on an open set. -/
theorem continuousRepresentative_unique
    {A : Set (SpaceTime d)} (hA : IsOpen A)
    {u v w : SpaceTime d → ℝ}
    (hv : IsContinuousRepresentativeOn A u v)
    (hw : IsContinuousRepresentativeOn A u w) :
    Set.EqOn v w A := by
  exact Measure.eqOn_open_of_ae_eq (hv.2.symm.trans hw.2) hA hv.1 hw.1

/-- Restriction of a representative keeps the same almost-everywhere class. -/
theorem continuousRepresentative_restrict
    {A B : Set (SpaceTime d)} (hBA : B ⊆ A)
    {u v : SpaceTime d → ℝ}
    (hv : IsContinuousRepresentativeOn A u v) :
    IsContinuousRepresentativeOn B u v := by
  exact ⟨hv.1.mono hBA, ae_restrict_of_ae_restrict_of_subset hBA hv.2⟩

/-- Local representatives of the same function coincide on every open overlap. -/
theorem continuousRepresentative_overlap
    {A B : Set (SpaceTime d)} (hA : IsOpen A) (hB : IsOpen B)
    {u v w : SpaceTime d → ℝ}
    (hv : IsContinuousRepresentativeOn A u v)
    (hw : IsContinuousRepresentativeOn B u w) :
    Set.EqOn v w (A ∩ B) := by
  exact continuousRepresentative_unique (hA.inter hB)
    (continuousRepresentative_restrict inter_subset_left hv)
    (continuousRepresentative_restrict inter_subset_right hw)

/-- A countable open family of local representatives has one representative on its union. -/
theorem continuousRepresentative_glue
    {ι : Type*} [Countable ι]
    (U : ι → Set (SpaceTime d)) (hU : ∀ i, IsOpen (U i))
    (u : SpaceTime d → ℝ) (v : ι → SpaceTime d → ℝ)
    (hv : ∀ i, IsContinuousRepresentativeOn (U i) u (v i)) :
    ∃ w : SpaceTime d → ℝ,
      IsContinuousRepresentativeOn (⋃ i, U i) u w ∧
      ∀ i, Set.EqOn w (v i) (U i) := by
  classical
  let idx (z : SpaceTime d) (hz : z ∈ ⋃ i, U i) : ι := Classical.choose (mem_iUnion.mp hz)
  have hidx (z : SpaceTime d) (hz : z ∈ ⋃ i, U i) : z ∈ U (idx z hz) :=
    Classical.choose_spec (mem_iUnion.mp hz)
  let w : SpaceTime d → ℝ := fun z => if hz : z ∈ ⋃ i, U i then v (idx z hz) z else 0
  have hw_eq (i : ι) : Set.EqOn w (v i) (U i) := by
    intro z hz
    have hzu : z ∈ ⋃ i, U i := mem_iUnion.mpr ⟨i, hz⟩
    dsimp [w]
    rw [dite_eq_left hzu]
    exact continuousRepresentative_overlap (hU (idx z hzu)) (hU i)
      (hv (idx z hzu)) (hv i) ⟨hidx z hzu, hz⟩
  refine ⟨w, ⟨?_, ?_⟩, hw_eq⟩
  · apply ContinuousOn.iUnion_of_isOpen (s := U)
    · intro i
      exact (hv i).1.congr (hw_eq i)
    · exact hU
  · apply (ae_eq_restrict_iUnion_iff U u w).2
    intro i
    exact (hv i).2.trans ((hw_eq i).symm.aeEq_restrict (hU i).measurableSet)

/-- An arbitrary open cover can be reduced to a countable cover before gluing. -/
theorem continuousRepresentative_glue_openCover
    {ι : Type*} {A : Set (SpaceTime d)}
    (U : ι → Set (SpaceTime d)) (hU : ∀ i, IsOpen (U i))
    (hUA : ∀ i, U i ⊆ A) (hcover : A ⊆ ⋃ i, U i)
    (u : SpaceTime d → ℝ) (v : ι → SpaceTime d → ℝ)
    (hv : ∀ i, IsContinuousRepresentativeOn (U i) u (v i)) :
    ∃ w : SpaceTime d → ℝ,
      IsContinuousRepresentativeOn A u w ∧
      ∀ i, Set.EqOn w (v i) (U i) := by
  classical
  have hL : IsLindelof A := HereditarilyLindelofSpace.isLindelof A
  obtain ⟨J, hJ, hcovJ⟩ := hL.elim_countable_subcover U hU hcover
  let : Countable J := hJ.to_subtype
  let W : J → Set (SpaceTime d) := fun j => U j.val
  have hW : A = ⋃ j : J, W j := by
    apply Set.Subset.antisymm
    · intro z hz
      obtain ⟨i, hiJ, hzi⟩ := by simpa only [Set.mem_iUnion, exists_prop] using hcovJ hz
      exact Set.mem_iUnion.mpr ⟨⟨i, hiJ⟩, hzi⟩
    · intro z hz
      obtain ⟨j, hzj⟩ := Set.mem_iUnion.mp hz
      exact hUA j.val hzj
  obtain ⟨w, hw, hwloc⟩ := continuousRepresentative_glue W (fun j => hU j.val) u
    (fun j => v j.val) (fun j => hv j.val)
  refine ⟨w, hW ▸ hw, ?_⟩
  intro i z hz
  have hzA : z ∈ A := hUA i hz
  obtain ⟨j, hzj⟩ := Set.mem_iUnion.mp (hW ▸ hzA)
  exact (hwloc j hzj).trans
    (continuousRepresentative_overlap (hU j.val) (hU i) (hv j.val) (hv i) ⟨hzj, hz⟩)

open Classical in
/-- Zero extension across an open physical region, with a pointwise boundary trace.
Continuity of the inside function on the local closure supplies time control. -/
theorem continuousRepresentative_zeroExtension
    {A B : Set (SpaceTime d)} (hA : IsOpen A) (hB : IsOpen B) (hAB : A ⊆ B)
    {u v : SpaceTime d → ℝ}
    (hv : ContinuousOn v (B ∩ closure A))
    (htrace : ∀ z ∈ B ∩ frontier A, v z = 0)
    (hinside : u =ᵐ[volume.restrict A] v)
    (houtside : u =ᵐ[volume.restrict (B \ A)] (fun _ => (0 : ℝ))) :
    IsContinuousRepresentativeOn B u (fun z => if z ∈ A then v z else 0) := by
  classical
  refine ⟨?_, ?_⟩
  · apply ContinuousOn.if (s := B) (p := fun z => z ∈ A)
    · intro z hz
      have hznot : z ∉ A := by
        intro hza
        exact hz.2.2 (mem_interior_iff_mem_nhds.mpr (hA.mem_nhds hza))
      simp [htrace z hz]
    · simpa using hv
    · exact continuousOn_const
  · have hBA : B = A ∪ (B \ A) := by
      ext z
      simp only [mem_union, mem_sdiff]
      constructor
      · intro hz
        by_cases hza : z ∈ A
        · exact Or.inl hza
        · exact Or.inr ⟨hz, hza⟩
      · rintro (hza | ⟨hz, _⟩)
        · exact hAB hza
        · exact hz
    rw [hBA]
    apply (ae_restrict_union_iff A (B \ A)
      (fun z => u z = if z ∈ A then v z else 0)).2
    constructor
    · exact hinside.trans ((show Set.EqOn v (fun z => if z ∈ A then v z else 0) A
          from fun z hz => by simp [hz]).aeEq_restrict hA.measurableSet)
    · exact houtside.trans ((show Set.EqOn (fun _ => (0 : ℝ))
          (fun z => if z ∈ A then v z else 0) (B \ A)
          from fun z hz => by simp [hz.2]).aeEq_restrict
            (show MeasurableSet (B \ A) from by
              exact hB.measurableSet.diff hA.measurableSet))

open Classical in
/-- A local inside representative with zero spatial boundary trace extends by zero
through the physical boundary on the same open time interval. -/
theorem continuousRepresentative_zeroExterior
    {I : Set ℝ} {Ω : Set (Space d)} (hI : IsOpen I) (hΩ : IsOpen Ω)
    {u v : SpaceTime d → ℝ}
    (hv : ContinuousOn v (I ×ˢ closure Ω))
    (htrace : ∀ t ∈ I, ∀ x ∈ frontier Ω, v (t, x) = 0)
    (hinside : u =ᵐ[volume.restrict (I ×ˢ Ω)] v)
    (houtside : u =ᵐ[volume.restrict (I ×ˢ Ωᶜ)] (fun _ => (0 : ℝ))) :
    IsContinuousRepresentativeOn (I ×ˢ (univ : Set (Space d))) u
      (fun z => if z ∈ I ×ˢ Ω then v z else 0) := by
  classical
  have hregion : (I ×ˢ Ω : Set (SpaceTime d)) ⊆ I ×ˢ (univ : Set (Space d)) := by
    intro z hz
    exact ⟨hz.1, mem_univ _⟩
  have hclosure : (I ×ˢ (univ : Set (Space d))) ∩ closure (I ×ˢ Ω) =
      I ×ˢ closure Ω := by
    ext z
    constructor
    · intro hz
      exact ⟨hz.1.1, (show z ∈ closure I ×ˢ closure Ω by
        simpa only [closure_prod_eq] using hz.2).2⟩
    · intro hz
      exact ⟨⟨hz.1, mem_univ _⟩, by
        rw [closure_prod_eq]
        exact ⟨subset_closure hz.1, hz.2⟩⟩
  have hfront : ∀ z ∈ (I ×ˢ (univ : Set (Space d))) ∩ frontier (I ×ˢ Ω),
      v z = 0 := by
    intro z hz
    have ht : z.1 ∈ I := hz.1.1
    rw [frontier_prod_eq] at hz
    rcases hz.2 with hz | hz
    · exact htrace z.1 ht z.2 hz.2
    · have hnot : z.1 ∉ frontier I := by
        intro hf
        exact hf.2 (mem_interior_iff_mem_nhds.mpr (hI.mem_nhds ht))
      exact False.elim (hnot hz.1)
  have hdiff : ((I ×ˢ (univ : Set (Space d))) \ (I ×ˢ Ω)) = I ×ˢ Ωᶜ := by
    ext z
    simp only [mem_sdiff, mem_prod, mem_univ, and_true, mem_compl_iff]
    tauto
  have h := continuousRepresentative_zeroExtension (hI.prod hΩ)
    (hI.prod isOpen_univ) hregion
    (hclosure ▸ hv) hfront hinside (hdiff ▸ houtside)
  convert h using 1
  funext z
  by_cases hz : z ∈ I ×ˢ Ω <;> simp [hz]

end MathLeanDirichletHeatKernelBounds.Internal
