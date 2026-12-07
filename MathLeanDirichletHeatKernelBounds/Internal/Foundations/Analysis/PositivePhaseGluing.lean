/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Measure.AEMeasurable
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.Tactic.Linarith

/-! Generic finite-measure estimates for convex gluing of positive phases. -/

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace MathLeanDirichletHeatKernelBounds.Internal

/-- The phase increment of a convex gluing is bounded by its inner phase
increment and the volume of the only possible new positive phase outside the
inner set. No measurability of the functions or their level sets is needed. -/
theorem positive_phase_convex_gluing_increment_le
    {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (D A : Set α) (hA_meas : MeasurableSet A) (hAD : A ⊆ D)
    (hD_finite : μ D ≠ ∞) (a b η : α → ℝ)
    (hη_bounds : ∀ x ∈ D, 0 ≤ η x ∧ η x ≤ 1)
    (hη_zero : ∀ x ∈ A, η x = 0) :
    (μ (D ∩ {x | 0 < η x * a x + (1 - η x) * b x})).toReal -
        (μ (D ∩ {x | 0 < a x})).toReal ≤
      (μ (A ∩ {x | 0 < b x})).toReal -
        (μ (A ∩ {x | 0 < a x})).toReal +
          (μ (((D \ A) ∩ {x | 0 < b x}) ∩ {x | a x ≤ 0})).toReal := by
  let P := D ∩ {x | 0 < η x * a x + (1 - η x) * b x}
  let Q := D ∩ {x | 0 < a x}
  let B := A ∩ {x | 0 < b x}
  let C := A ∩ {x | 0 < a x}
  let E := ((D \ A) ∩ {x | 0 < b x}) ∩ {x | a x ≤ 0}
  change (μ P).toReal - (μ Q).toReal ≤ (μ B).toReal - (μ C).toReal + (μ E).toReal
  have hfinite (S : Set α) (hSD : S ⊆ D) : μ S ≠ ∞ :=
    measure_ne_top_of_subset hSD hD_finite
  have hPsubsetD : P ⊆ D := fun _ hx => hx.1
  have hQsubsetD : Q ⊆ D := fun _ hx => hx.1
  have hEsubsetD : E ⊆ D := by
    intro x hx
    exact hx.1.1.1
  have hPinner : P ∩ A = B := by
    ext x
    simp only [P, B, Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨_, hxglued⟩, hxA⟩
      refine ⟨hxA, ?_⟩
      simpa [hη_zero x hxA] using hxglued
    · rintro ⟨hxA, hxb⟩
      refine ⟨⟨hAD hxA, ?_⟩, hxA⟩
      simpa [hη_zero x hxA] using hxb
  have hQinner : Q ∩ A = C := by
    ext x
    simp only [Q, C, Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨_, hxa⟩, hxA⟩
      exact ⟨hxA, hxa⟩
    · rintro ⟨hxA, hxa⟩
      exact ⟨⟨hAD hxA, hxa⟩, hxA⟩
  have houter_subset : P \ A ⊆ (Q \ A) ∪ E := by
    intro x hx
    have hxP : x ∈ P := hx.1
    have hxD : x ∈ D := hxP.1
    have hxglued : 0 < η x * a x + (1 - η x) * b x := hxP.2
    have hxnotA : x ∉ A := hx.2
    by_cases hxa : 0 < a x
    · exact Or.inl ⟨⟨hxD, hxa⟩, hxnotA⟩
    · have hxa_nonpos : a x ≤ 0 := le_of_not_gt hxa
      have hxb : 0 < b x := by
        by_contra hxb
        have hxb_nonpos : b x ≤ 0 := le_of_not_gt hxb
        have hηx := hη_bounds x hxD
        have hmix_nonpos : η x * a x + (1 - η x) * b x ≤ 0 :=
          add_nonpos
            (mul_nonpos_of_nonneg_of_nonpos hηx.1 hxa_nonpos)
            (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hηx.2) hxb_nonpos)
        exact (not_lt_of_ge hmix_nonpos) hxglued
      exact Or.inr ⟨⟨⟨hxD, hxnotA⟩, hxb⟩, hxa_nonpos⟩
  have houter_union_subset : (Q \ A) ∪ E ⊆ D :=
    Set.union_subset (Set.sdiff_subset.trans hQsubsetD) hEsubsetD
  have houter_real : (μ (P \ A)).toReal ≤ (μ (Q \ A)).toReal + (μ E).toReal := by
    calc
      (μ (P \ A)).toReal ≤ (μ ((Q \ A) ∪ E)).toReal :=
        ENNReal.toReal_mono (hfinite _ houter_union_subset)
          (measure_mono houter_subset)
      _ ≤ (μ (Q \ A)).toReal + (μ E).toReal := by
        simpa only [Measure.real] using
          (measureReal_union_le (μ := μ) (Q \ A) E)
  have hsplitP : (μ P).toReal = (μ B).toReal + (μ (P \ A)).toReal := by
    have hsplit := measureReal_inter_add_sdiff (μ := μ) (s := P) (t := A)
      hA_meas (hfinite P hPsubsetD)
    simpa [Measure.real, hPinner] using hsplit.symm
  have hsplitQ : (μ Q).toReal = (μ C).toReal + (μ (Q \ A)).toReal := by
    have hsplit := measureReal_inter_add_sdiff (μ := μ) (s := Q) (t := A)
      hA_meas (hfinite Q hQsubsetD)
    simpa [Measure.real, hQinner] using hsplit.symm
  calc
    (μ P).toReal - (μ Q).toReal =
        ((μ B).toReal + (μ (P \ A)).toReal) -
          ((μ C).toReal + (μ (Q \ A)).toReal) := by rw [hsplitP, hsplitQ]
    _ ≤ (μ B).toReal - (μ C).toReal + (μ E).toReal := by linarith only [houter_real]

/-- If measurable real functions converge pointwise almost everywhere on a finite
measurable domain, the volume of points where the limit is positive but the
approximants are nonpositive tends to zero. -/
theorem positive_phase_missed_volume_tendsto_zero
    {α : Type*} [MeasurableSpace α] (μ : Measure α) (D : Set α)
    (hD_meas : MeasurableSet D) (hD_finite : μ D ≠ ∞)
    (a : ℕ → α → ℝ) (b : α → ℝ)
    (ha_meas : ∀ n, AEMeasurable (a n) (μ.restrict D))
    (hb_meas : AEMeasurable b (μ.restrict D))
    (hconv : ∀ᵐ x ∂μ.restrict D, Tendsto (fun n => a n x) atTop (𝓝 (b x))) :
    Tendsto
      (fun n => (μ (D ∩ {x | 0 < b x} ∩ {x | a n x ≤ 0})).toReal)
      atTop (𝓝 0) := by
  let ν := μ.restrict D
  let E : ℕ → Set α := fun n => {x | 0 < b x} ∩ {x | a n x ≤ 0}
  let T : ℕ → Set α := fun N => ⋃ n ∈ Set.Ici N, E n
  have hν_finite : ν univ ≠ ∞ := by
    change (μ.restrict D) univ ≠ ∞
    rw [Measure.restrict_apply_univ]
    exact hD_finite
  have hE_null (n : ℕ) : NullMeasurableSet (E n) ν := by
    dsimp [E, ν]
    exact (hb_meas.nullMeasurableSet_preimage measurableSet_Ioi).inter
      ((ha_meas n).nullMeasurableSet_preimage measurableSet_Iic)
  have hT_null (N : ℕ) : NullMeasurableSet (T N) ν := by
    dsimp [T]
    exact NullMeasurableSet.biUnion (Set.to_countable (Set.Ici N)) (fun n _ => hE_null n)
  have hT_antitone : Antitone T := by
    intro N M hNM x hx
    simp only [T, Set.mem_iUnion, Set.mem_Ici] at hx ⊢
    rcases hx with ⟨n, hn, hxE⟩
    exact ⟨n, le_trans hNM hn, hxE⟩
  have hT_finite : ∃ N, ν (T N) ≠ ∞ := by
    refine ⟨0, measure_ne_top_of_subset (Set.subset_univ _) hν_finite⟩
  have htail_inter_null : ν (⋂ N, T N) = 0 := by
    apply measure_mono_null_ae (t := (∅ : Set α))
    · filter_upwards [hconv] with x hxconv
      intro hx_inter
      by_cases hxb : 0 < b x
      · have hpos : ∀ᶠ n : ℕ in atTop, 0 < a n x :=
          hxconv.eventually (isOpen_Ioi.mem_nhds hxb)
        obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hpos
        have hx_tail : x ∈ T N := Set.mem_iInter.1 hx_inter N
        simp only [T, E, Set.mem_iUnion, Set.mem_Ici, Set.mem_inter_iff,
          Set.mem_ofPred_eq] at hx_tail
        rcases hx_tail with ⟨n, hn, hxE⟩
        exact False.elim ((not_lt_of_ge hxE.2) (hN n hn))
      · have hx_tail : x ∈ T 0 := Set.mem_iInter.1 hx_inter 0
        simp only [T, E, Set.mem_iUnion, Set.mem_Ici, Set.mem_inter_iff,
          Set.mem_ofPred_eq] at hx_tail
        rcases hx_tail with ⟨_, _, hxE⟩
        exact False.elim (hxb hxE.1)
    · simp
  have htail_measure : Tendsto (fun N => ν (T N)) atTop (𝓝 (0 : ℝ≥0∞)) := by
    have h := tendsto_measure_iInter_atTop (μ := ν) (s := T) hT_null hT_antitone hT_finite
    simpa only [Function.comp_def, htail_inter_null] using h
  have htail_real : Tendsto (fun N => (ν (T N)).toReal) atTop (𝓝 (0 : ℝ)) := by
    refine tendsto_order.2 ⟨?_, ?_⟩
    · intro c hc
      filter_upwards with N
      exact lt_of_lt_of_le hc ENNReal.toReal_nonneg
    · intro c hc
      have hIio : Set.Iio (ENNReal.ofReal (c / 2)) ∈ 𝓝 (0 : ℝ≥0∞) := by
        apply Iio_mem_nhds
        exact ENNReal.ofReal_pos.mpr (half_pos hc)
      filter_upwards [htail_measure.eventually hIio] with N hN
      have hle : (ν (T N)).toReal ≤ c / 2 := by
        calc
          (ν (T N)).toReal ≤ (ENNReal.ofReal (c / 2)).toReal :=
            ENNReal.toReal_mono (by simp) hN.le
          _ = c / 2 := ENNReal.toReal_ofReal (half_pos hc).le
      exact lt_of_le_of_lt hle (half_lt_self hc)
  have herror_bound (n : ℕ) : (ν (E n)).toReal ≤ (ν (T n)).toReal := by
    apply ENNReal.toReal_mono
      (measure_ne_top_of_subset (Set.subset_univ _) hν_finite)
    apply measure_mono
    intro x hx
    simp only [T, Set.mem_iUnion, Set.mem_Ici]
    exact ⟨n, le_rfl, hx⟩
  have herror_tendsto : Tendsto (fun n => (ν (E n)).toReal) atTop (𝓝 (0 : ℝ)) :=
    squeeze_zero (fun _ => ENNReal.toReal_nonneg) herror_bound htail_real
  have hrestrict (n : ℕ) :
      ν (E n) = μ (D ∩ {x | 0 < b x} ∩ {x | a n x ≤ 0}) := by
    change (μ.restrict D) (E n) = _
    rw [Measure.restrict_apply' hD_meas]
    congr 1
    ext x
    simp only [E, Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨hxb, hxa⟩, hxD⟩
      exact ⟨⟨hxD, hxb⟩, hxa⟩
    · rintro ⟨⟨hxD, hxb⟩, hxa⟩
      exact ⟨⟨hxb, hxa⟩, hxD⟩
  simpa only [hrestrict] using herror_tendsto

end MathLeanDirichletHeatKernelBounds.Internal
