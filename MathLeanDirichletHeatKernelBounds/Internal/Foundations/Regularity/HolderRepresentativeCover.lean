/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.HolderTools
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.Representatives
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.CompactHolderGluing

/-! Quantitative gluing of local Hölder representatives on a compact cover. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open Filter MeasureTheory Set
open scoped ENNReal

/-- Local representatives of the same a.e. field on a cover of a compact
closure give one Hölder representative, with a constant fixed by the cover. -/
theorem parabolicHolder_representative_of_compact_local_cover_exists
    {d : ℕ} {s β : ℝ} (hs : 0 < s) (hβ : 0 < β)
    (A : Set (SpaceTime d)) (hA : IsOpen A) (hCompact : IsCompact (closure A))
    {ι : Type*} (W P : ι → Set (SpaceTime d)) (hW : ∀ i, IsOpen (W i))
    (hCover : closure A ⊆ ⋃ i, W i) (hFit : ∀ i, A ∩ W i ⊆ P i) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (u : SpaceTime d → ℝ) (M : ℝ), 0 ≤ M →
        (∀ i, ∃ v : SpaceTime d → ℝ, IsContinuousRepresentativeOn (P i) u v ∧
          parabolicHolderNorm s β (closure (P i)) v ≤ ENNReal.ofReal M) →
        ∃ v : SpaceTime d → ℝ, IsContinuousRepresentativeOn A u v ∧
          ContinuousOn v (closure A) ∧
          parabolicHolderNorm s β (closure A) v ≤ ENNReal.ofReal (C * M) := by
  obtain ⟨C, hC, hGlue⟩ := parabolicHolderNorm_on_subset_of_compact_local_bounds_exists
    hs hβ hCompact (subset_closure : A ⊆ closure A) W hW hCover
  refine ⟨C, hC, ?_⟩
  intro u M hM hLocal
  choose w hw hNorm using hLocal
  let U (i : ι) := A ∩ W i
  have hCoverA : A ⊆ ⋃ i, U i := by
    intro z hz
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hCover (subset_closure hz))
    exact mem_iUnion.mpr ⟨i, hz, hi⟩
  obtain ⟨v, hv, hEq⟩ := continuousRepresentative_glue_openCover U
    (fun i => hA.inter (hW i)) (fun _ => inter_subset_left) hCoverA u w
    (fun i => continuousRepresentative_restrict (hFit i) (hw i))
  have hFin (i : ι) : parabolicHolderNorm s β (closure (P i)) (w i) ≠ ∞ :=
    ((hNorm i).trans_lt ENNReal.ofReal_lt_top).ne
  have hReal (i : ι) : (parabolicHolderNorm s β (closure (P i)) (w i)).toReal ≤ M :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hNorm i)).trans_eq (ENNReal.toReal_ofReal hM)
  have hIn (i : ι) : U i ⊆ closure (P i) := (hFit i).trans subset_closure
  have hBound (z : SpaceTime d) (hz : z ∈ A) : |v z| ≤ M := by
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hCoverA hz)
    rw [hEq i hi]
    exact ((parabolicHolder_pointwise_of_finite s β _ _ (hFin i)).1 z (hIn i hi)).trans (hReal i)
  have hDiff (i : ι) (z : SpaceTime d) (hz : z ∈ A ∩ W i)
      (z' : SpaceTime d) (hz' : z' ∈ A ∩ W i) :
      |v z - v z'| ≤ M * (|z.1 - z'.1| ^ (β / (2 * s)) + ‖z.2 - z'.2‖ ^ β) := by
    rw [hEq i hz, hEq i hz']
    exact (parabolicHolder_difference_of_finite s β hs hβ _ _ (hFin i) (hIn i hz)
      (hIn i hz')).trans (mul_le_mul_of_nonneg_right (hReal i) (by positivity))
  have hFull := hGlue v M hM hBound hDiff
  obtain ⟨V, hCont, hV, _, _, hVNorm, _⟩ := parabolicHolder_extend_closure s β hs hβ A v
    (hFull.trans_lt ENNReal.ofReal_lt_top).ne
  exact ⟨V, ⟨hCont.mono subset_closure, hv.2.trans (hV.symm.aeEq_restrict hA.measurableSet)⟩,
    hCont, hVNorm.trans hFull⟩

/-- If each point of the closure has a neighborhood with a bound for all
admissible data, a finite subcover gives one bound before those data. -/
theorem parabolicHolder_representative_of_local_data_bounds_exists
    {d : ℕ} {s β : ℝ} (hs : 0 < s) (hβ : 0 < β)
    (A : Set (SpaceTime d)) (hA : IsOpen A) (hCompact : IsCompact (closure A))
    {Data : Type*} (u : Data → SpaceTime d → ℝ)
    (hLocal : ∀ z ∈ closure A, ∃ (W P : Set (SpaceTime d)) (C : ℝ),
      IsOpen W ∧ z ∈ W ∧ A ∩ W ⊆ P ∧ 0 < C ∧
      ∀ a : Data, ∃ v : SpaceTime d → ℝ,
        IsContinuousRepresentativeOn P (u a) v ∧
        parabolicHolderNorm s β (closure P) v ≤ ENNReal.ofReal C) :
    ∃ C : ℝ, 0 < C ∧ ∀ a : Data, ∃ v : SpaceTime d → ℝ,
      IsContinuousRepresentativeOn A (u a) v ∧ ContinuousOn v (closure A) ∧
      parabolicHolderNorm s β (closure A) v ≤ ENNReal.ofReal C := by
  classical
  let S := closure A
  have hAt (z : S) := hLocal z.val z.property
  choose W P c hW hPoint hFit hc hRep using hAt
  have hCover : S ⊆ ⋃ z, W z := fun z hz => mem_iUnion.mpr ⟨⟨z, hz⟩, hPoint ⟨z, hz⟩⟩
  obtain ⟨F, hF⟩ := hCompact.elim_finite_subcover W hW hCover
  let ι := {z // z ∈ F}
  let W' (i : ι) := W i.val
  let P' (i : ι) := P i.val
  have hCover' : S ⊆ ⋃ i, W' i := by
    intro z hz
    obtain ⟨i, hi, hzᵢ⟩ := mem_iUnion₂.mp (hF hz)
    exact mem_iUnion.mpr ⟨⟨i, hi⟩, hzᵢ⟩
  let C₀ := 1 + ∑ i ∈ F, c i
  have hC₀ : 0 < C₀ := add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg (fun i _ => (hc i).le))
  have hci (i : ι) : c i.val ≤ C₀ :=
    (Finset.single_le_sum (fun j _ => (hc j).le) i.property).trans
      (le_add_of_nonneg_left zero_le_one)
  obtain ⟨C, hC, hGlue⟩ := parabolicHolder_representative_of_compact_local_cover_exists
    hs hβ A hA hCompact W' P' (fun i => hW i.val) hCover' (fun i => hFit i.val)
  refine ⟨C * C₀, mul_pos hC hC₀, fun a => hGlue (u a) C₀ hC₀.le ?_⟩
  intro i
  obtain ⟨v, hv, hV⟩ := hRep i.val a
  exact ⟨v, hv, hV.trans (ENNReal.ofReal_le_ofReal (hci i))⟩

end MathLeanDirichletHeatKernelBounds.Internal

end
