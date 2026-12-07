/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.MeasureBasics
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.Sequences

/-! A continuous spacetime representative agrees with every section of an
L²-continuous evolution path, once the path agrees with the original solution
on every spatial section. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

open Filter MeasureTheory Set
open scoped Topology

/-- The continuous representative has the original energy section at
every time of its continuity set, including the closed terminal time.
The spacetime almost-everywhere identity is used on the open interval. -/
theorem continuous_evolution_sections_eq_on
    {d : ℕ} {a b : ℝ} (hab : a < b) (Ω : Set (Space d)) (hΩ : IsOpen Ω)
    (J : Set ℝ) (hIJ : Ioo a b ⊆ J) (hJ : J ⊆ Icc a b)
    (h : ℝ → Lp ℝ 2 (volume.restrict Ω))
    (hh : ContinuousOn h J)
    (u U : SpaceTime d → ℝ)
    (hUcont : ContinuousOn U (J ×ˢ Ω))
    (hUrep : U =ᵐ[volume.restrict (Ioo a b ×ˢ Ω)] u)
    (hsections : ∀ t ∈ J,
      (h t : Space d → ℝ) =ᵐ[volume.restrict Ω] (fun x => u (t, x))) :
    ∀ t ∈ J,
      (fun x => U (t, x)) =ᵐ[volume.restrict Ω] (fun x => u (t, x)) ∧
      ∃ hm : MemLp (fun x => U (t, x)) 2 (volume.restrict Ω),
        hm.toLp (fun x => U (t, x)) = h t := by
  let I : Set ℝ := Ioo a b
  let G : ℝ → Prop := fun t =>
    (fun x => U (t, x)) =ᵐ[volume.restrict Ω] (fun x => u (t, x))
  have hUrepProd : U =ᵐ[(volume.restrict I).prod (volume.restrict Ω)] u := by
    rw [← MathLeanDirichletHeatKernelBounds.Internal.spacetime_restrict_eq_prod I Ω]
    exact hUrep
  have hSlices : ∀ᵐ t ∂(volume : Measure ℝ).restrict I, G t := by
    filter_upwards [Measure.ae_ae_of_ae_prod hUrepProd] with t ht
    exact ht
  have hSlicesAll : ∀ᵐ t ∂(volume : Measure ℝ), t ∈ I → G t :=
    (ae_restrict_iff' measurableSet_Ioo).mp hSlices
  have hGoodOrOutside : ∀ᵐ t ∂(volume : Measure ℝ), t ∉ I ∨ G t := by
    filter_upwards [hSlicesAll] with t ht
    by_cases htI : t ∈ I
    · exact Or.inr (ht htI)
    · exact Or.inl htI
  have hDense := Measure.dense_of_ae (μ := (volume : Measure ℝ)) hGoodOrOutside
  have hDenseClosure : closure {t : ℝ | t ∉ I ∨ G t} = Set.univ :=
    dense_iff_closure_eq.mp hDense
  let S : Set ℝ := {t | t ∈ I ∧ G t}
  have hLoc : I ⊆ closure S := by
    intro t ht
    have hCt : t ∈ closure {s : ℝ | s ∉ I ∨ G s} := by
      rw [hDenseClosure]
      exact mem_univ _
    obtain ⟨ts, hGood, hts⟩ := mem_closure_iff_seq_limit.mp hCt
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hts.eventually (isOpen_Ioo.mem_nhds ht))
    refine mem_closure_iff_seq_limit.mpr
      ⟨fun n => ts (n + N), ?_, hts.comp (tendsto_add_atTop_nat N)⟩
    intro n
    have hi := hN (n + N) (Nat.le_add_left N n)
    exact ⟨hi, (hGood (n + N)).resolve_left (not_not_intro hi)⟩
  have hAll : J ⊆ closure S := by
    have hCl := closure_minimal hLoc isClosed_closure
    rw [show closure I = Icc a b from closure_Ioo hab.ne] at hCl
    exact hJ.trans hCl
  intro t ht
  obtain ⟨τ, hτS, hτ⟩ := mem_closure_iff_seq_limit.mp (hAll ht)
  have hτJ (n : ℕ) : τ n ∈ J := hIJ (hτS n).1
  have hτG (n : ℕ) : G (τ n) := (hτS n).2
  have hτWithin : Tendsto τ atTop (𝓝[J] t) :=
    tendsto_nhdsWithin_iff.mpr ⟨hτ, Eventually.of_forall hτJ⟩
  have hLpConv : Tendsto (fun n => h (τ n)) atTop (𝓝 (h t)) :=
    (hh.continuousWithinAt ht).tendsto.comp hτWithin
  obtain ⟨ns, hns, hpoint⟩ :=
    (tendstoInMeasure_of_tendsto_Lp hLpConv).exists_seq_tendsto_ae
  have hSeqEq (n : ℕ) :
      (h (τ (ns n)) : Space d → ℝ) =ᵐ[volume.restrict Ω]
        (fun x => U (τ (ns n), x)) := by
    exact (hsections (τ (ns n)) (hτJ (ns n))).trans (hτG (ns n)).symm
  have hSeqEqAll : ∀ᵐ x ∂(volume : Measure (Space d)).restrict Ω,
      ∀ n, (h (τ (ns n)) : Space d → ℝ) x = U (τ (ns n), x) :=
    ae_all_iff.mpr hSeqEq
  have hTimeSubseq : Tendsto (fun n => τ (ns n)) atTop (𝓝 t) :=
    hτ.comp hns.tendsto_atTop
  have hUlim (x : Space d) (hx : x ∈ Ω) :
      Tendsto (fun n => U (τ (ns n), x)) atTop (𝓝 (U (t, x))) := by
    have hPair : Tendsto (fun n => (τ (ns n), x)) atTop (𝓝 (t, x)) :=
      hTimeSubseq.prodMk_nhds tendsto_const_nhds
    have hPairWithin :
        Tendsto (fun n => (τ (ns n), x)) atTop (𝓝[J ×ˢ Ω] (t, x)) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨hPair, Eventually.of_forall (fun n => ⟨hτJ (ns n), hx⟩)⟩
    exact (hUcont.continuousWithinAt ⟨ht, hx⟩).tendsto.comp hPairWithin
  have hSectionToU :
      (h t : Space d → ℝ) =ᵐ[volume.restrict Ω] (fun x => U (t, x)) := by
    filter_upwards [hpoint, hSeqEqAll, ae_restrict_mem hΩ.measurableSet]
      with x hconv hall hx
    have hconvU : Tendsto (fun n => U (τ (ns n), x)) atTop (𝓝 (h t x)) :=
      hconv.congr' (Eventually.of_forall hall)
    exact tendsto_nhds_unique hconvU (hUlim x hx)
  have hRepSection :
      (fun x => U (t, x)) =ᵐ[volume.restrict Ω] (fun x => u (t, x)) :=
    hSectionToU.symm.trans (hsections t ht)
  have hUmem : MemLp (fun x => U (t, x)) 2 (volume.restrict Ω) :=
    (Lp.memLp (h t)).ae_eq hSectionToU
  have hLpEq : (hUmem.toLp (fun x => U (t, x))) = h t := by
    apply Lp.ext
    filter_upwards [hUmem.coeFn_toLp, hSectionToU] with x hto hval
    calc
      hUmem.toLp (fun x => U (t, x)) x = U (t, x) := hto
      _ = h t x := hval.symm
  exact ⟨hRepSection, ⟨hUmem, hLpEq⟩⟩

/-- Upgrade the almost-everywhere spacetime representative to an exact
almost-everywhere section identity at each interior time. The final component
records the resulting canonical L² section. -/
theorem continuousEvolution_sections_eq
    {d : ℕ} {a b : ℝ} (_hab : a < b) (Ω : Set (Space d)) (hΩ : IsOpen Ω)
    (h : ℝ → Lp ℝ 2 (volume.restrict Ω))
    (hh : ContinuousOn h (Ioo a b))
    (u U : SpaceTime d → ℝ)
    (hUcont : ContinuousOn U (Ioo a b ×ˢ Ω))
    (hUrep : U =ᵐ[volume.restrict (Ioo a b ×ˢ Ω)] u)
    (hsections : ∀ t ∈ Ioo a b,
      (h t : Space d → ℝ) =ᵐ[volume.restrict Ω] (fun x => u (t, x))) :
    ∀ t ∈ Ioo a b,
      (fun x => U (t, x)) =ᵐ[volume.restrict Ω] (fun x => u (t, x)) ∧
      ∃ hm : MemLp (fun x => U (t, x)) 2 (volume.restrict Ω),
        hm.toLp (fun x => U (t, x)) = h t :=
  continuous_evolution_sections_eq_on _hab Ω hΩ (Ioo a b) Subset.rfl Ioo_subset_Icc_self
    h hh u U hUcont hUrep hsections

end MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

end
