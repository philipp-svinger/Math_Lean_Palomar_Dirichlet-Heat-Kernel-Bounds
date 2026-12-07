/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.MeasureTheory.Measure.Restrict
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.Topology.Bases
import Mathlib.Algebra.Order.Archimedean.Basic

/-! A generic simultaneous selection lemma for local almost-everywhere ranges.
No PDE estimate is asserted, and the original function need not be measurable. -/

public section

namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open MeasureTheory Set

/-- One full-measure set realizes every closed real interval that bounds `u`
almost everywhere on an open neighborhood. The set is chosen before the open
neighborhood and the interval. No measurability of `u` or support hypothesis on
the measure is needed. -/
theorem exists_ae_set_forall_open_interval_bounds
    {X : Type*} [TopologicalSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [OpensMeasurableSpace X]
    (μ : Measure X) (u : X → ℝ) :
    ∃ G : Set X, (∀ᵐ x ∂μ, x ∈ G) ∧
      ∀ U : Set X, IsOpen U → ∀ a b : ℝ,
        (∀ᵐ x ∂μ.restrict U, a ≤ u x ∧ u x ≤ b) →
        ∀ z ∈ U, z ∈ G → a ≤ u z ∧ u z ≤ b := by
  classical
  obtain ⟨V, hV⟩ := TopologicalSpace.exists_seq_basis X
  have hVopen (n : ℕ) : IsOpen (V n) := hV.isOpen ⟨n, rfl⟩
  have hLower (n : ℕ) (q : ℚ) :
      ∀ᵐ z ∂μ,
        (∀ᵐ x ∂μ.restrict (V n), (q : ℝ) ≤ u x) →
          z ∈ V n → (q : ℝ) ≤ u z := by
    by_cases h : ∀ᵐ x ∂μ.restrict (V n), (q : ℝ) ≤ u x
    · have h' : ∀ᵐ z ∂μ, z ∈ V n → (q : ℝ) ≤ u z :=
        (ae_restrict_iff' (hVopen n).measurableSet).mp h
      exact h'.mono fun _ hz _ => hz
    · exact Filter.Eventually.of_forall fun _ hh _ => (h hh).elim
  have hUpper (n : ℕ) (q : ℚ) :
      ∀ᵐ z ∂μ,
        (∀ᵐ x ∂μ.restrict (V n), u x ≤ (q : ℝ)) →
          z ∈ V n → u z ≤ (q : ℝ) := by
    by_cases h : ∀ᵐ x ∂μ.restrict (V n), u x ≤ (q : ℝ)
    · have h' : ∀ᵐ z ∂μ, z ∈ V n → u z ≤ (q : ℝ) :=
        (ae_restrict_iff' (hVopen n).measurableSet).mp h
      exact h'.mono fun _ hz _ => hz
    · exact Filter.Eventually.of_forall fun _ hh _ => (h hh).elim
  let G : Set X := {z | ∀ (n : ℕ) (q : ℚ),
    ((∀ᵐ x ∂μ.restrict (V n), (q : ℝ) ≤ u x) →
      z ∈ V n → (q : ℝ) ≤ u z) ∧
    ((∀ᵐ x ∂μ.restrict (V n), u x ≤ (q : ℝ)) →
      z ∈ V n → u z ≤ (q : ℝ))}
  have hG : ∀ᵐ z ∂μ, z ∈ G := by
    exact ae_all_iff.mpr fun n =>
      ae_all_iff.mpr fun q => (hLower n q).and (hUpper n q)
  refine ⟨G, hG, ?_⟩
  intro U hU a b hab z hzU hzG
  obtain ⟨W, hW, hzW, hWU⟩ := hV.exists_subset_of_mem_open hzU hU
  obtain ⟨n, rfl⟩ := hW
  have habV : ∀ᵐ x ∂μ.restrict (V n), a ≤ u x ∧ u x ≤ b :=
    ae_restrict_of_ae_restrict_of_subset hWU hab
  constructor
  · by_contra h
    obtain ⟨q, hzq, hqa⟩ := exists_rat_btwn (lt_of_not_ge h)
    have hq : ∀ᵐ x ∂μ.restrict (V n), (q : ℝ) ≤ u x :=
      habV.mono fun _ hx => hqa.le.trans hx.1
    exact (not_le_of_gt hzq) ((hzG n q).1 hq hzW)
  · by_contra h
    obtain ⟨q, hbq, hqz⟩ := exists_rat_btwn (lt_of_not_ge h)
    have hq : ∀ᵐ x ∂μ.restrict (V n), u x ≤ (q : ℝ) :=
      habV.mono fun _ hx => hx.2.trans hbq.le
    exact (not_le_of_gt hqz) ((hzG n q).2 hq hzW)

end MathLeanDirichletHeatKernelBounds.Internal.Interior
