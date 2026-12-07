/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Order.DenselyOrdered

/-! Endpoint extension for a scalar interval balance from a strict interior. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped Interval

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

/-- A continuous scalar path whose interval balance is known strictly inside a
closed interval has the same balance on every ordered closed subinterval. -/
theorem interiorBalance_extend_closedInterval
    (a b : ℝ) (hab : a < b) (E f : ℝ → ℝ)
    (hE : ContinuousOn E (Icc a b))
    (hf : IntegrableOn f (Ioo a b))
    (hbal : ∀ r t : ℝ, a < r → r ≤ t → t < b →
      E t - E r = ∫ τ in r..t, f τ) :
    ∀ r t : ℝ, a ≤ r → r ≤ t → t ≤ b →
      E t - E r = ∫ τ in r..t, f τ := by
  have hfInterval : IntervalIntegrable f volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).2 hf
  have hprimitiveContinuous :
      ContinuousOn (fun x => ∫ τ in a..x, f τ) (Icc a b) := by
    have h := intervalIntegral.continuousOn_primitive_interval'
      hfInterval left_mem_uIcc
    simpa [uIcc_of_le hab.le] using h
  let P : ℝ → ℝ := fun x => ∫ τ in a..x, f τ
  have hprimitive (r t : ℝ) (hr : r ∈ Icc a b) (ht : t ∈ Icc a b)
      (_hrt : r ≤ t) : P t - P r = ∫ τ in r..t, f τ := by
    have hfr : IntervalIntegrable f volume a r :=
      hfInterval.mono_set (by
        simpa [uIcc_of_le hr.1, uIcc_of_le (hr.1.trans hr.2)] using
          (Icc_subset_Icc_right hr.2 : Icc a r ⊆ Icc a b))
    have hft : IntervalIntegrable f volume a t :=
      hfInterval.mono_set (by
        simpa [uIcc_of_le ht.1, uIcc_of_le (ht.1.trans ht.2)] using
          (Icc_subset_Icc_right ht.2 : Icc a t ⊆ Icc a b))
    exact intervalIntegral.integral_interval_sub_left hft hfr
  let G : ℝ → ℝ := fun x => E x - P x
  have hGcontinuous : ContinuousOn G (Icc a b) := by
    dsimp [G, P]
    exact hE.sub hprimitiveContinuous
  let c : ℝ := (a + b) / 2
  have hc : c ∈ Ioo a b := by
    constructor <;> dsimp [c] <;> linarith
  have hGinterior : ∀ x ∈ Ioo a b, G x = G c := by
    intro x hx
    by_cases hcx : c ≤ x
    · have hbalance := hbal c x hc.1 hcx hx.2
      have hprimitive' := hprimitive c x (Ioo_subset_Icc_self hc)
        (Ioo_subset_Icc_self hx) hcx
      dsimp [G, P] at hbalance hprimitive' ⊢
      linarith
    · have hxc : x ≤ c := le_of_not_ge hcx
      have hbalance := hbal x c hx.1 hxc hc.2
      have hprimitive' := hprimitive x c (Ioo_subset_Icc_self hx)
        (Ioo_subset_Icc_self hc) hxc
      dsimp [G, P] at hbalance hprimitive' ⊢
      linarith
  let S : Set ℝ := Icc a b ∩ G ⁻¹' {G c}
  have hSclosed : IsClosed S := by
    change IsClosed (Icc a b ∩ G ⁻¹' {G c})
    exact hGcontinuous.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  have hIooSubset : Ioo a b ⊆ S := by
    intro x hx
    change x ∈ Icc a b ∧ G x ∈ ({G c} : Set ℝ)
    exact ⟨Ioo_subset_Icc_self hx, by simp [hGinterior x hx]⟩
  have hclosure : closure (Ioo a b) ⊆ S := closure_minimal hIooSubset hSclosed
  have hGclosed (x : ℝ) (hx : x ∈ Icc a b) : G x = G c := by
    have hxclosure : x ∈ closure (Ioo a b) := by
      rw [closure_Ioo hab.ne]
      exact hx
    have hxS : x ∈ S := hclosure hxclosure
    change x ∈ Icc a b ∧ G x ∈ ({G c} : Set ℝ) at hxS
    simpa using hxS.2
  intro r t hr hrt ht
  have hGr := hGclosed r ⟨hr, le_trans hrt ht⟩
  have hGt := hGclosed t ⟨le_trans hr hrt, ht⟩
  have hprimitive' := hprimitive r t ⟨hr, le_trans hrt ht⟩
    ⟨le_trans hr hrt, ht⟩ hrt
  dsimp [G, P] at hGr hGt hprimitive'
  linarith

end MathLeanDirichletHeatKernelBounds.Internal.Variational
