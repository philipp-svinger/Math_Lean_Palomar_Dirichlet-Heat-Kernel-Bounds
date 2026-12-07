/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Order.DenselyOrdered

/-! Extend a genuine scalar interval inequality to its trace endpoints. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set
open scoped Interval

private theorem antitoneOn_Icc_of_continuousOn_Ioo
    (a b : ℝ) (G : ℝ → ℝ) (hG : ContinuousOn G (Icc a b))
    (hanti : AntitoneOn G (Ioo a b)) : AntitoneOn G (Icc a b) := by
  intro r hr t ht hrt
  rcases hrt.eq_or_lt with heq | hrt
  · exact heq ▸ le_rfl
  have hright (x : ℝ) (hx : x ∈ Ioo r t) : G x ≤ G r := by
    have hrx : r < x := hx.1
    have hsub : Icc r x ⊆ Icc a b :=
      Icc_subset_Icc hr.1 (hx.2.le.trans ht.2)
    have hcont : ContinuousOn G (closure (Ioo r x)) := by
      rw [closure_Ioo hrx.ne]
      exact hG.mono hsub
    have hbound (y : ℝ) (hy : y ∈ Ioo r x) : G x ≤ G y :=
      hanti ⟨hr.1.trans_lt hy.1, hy.2.trans (hx.2.trans_le ht.2)⟩
        ⟨hr.1.trans_lt hx.1, hx.2.trans_le ht.2⟩ hy.2.le
    exact le_on_closure hbound continuousOn_const hcont
      (by rw [closure_Ioo hrx.ne]; exact left_mem_Icc.mpr hrx.le)
  have hcont : ContinuousOn G (closure (Ioo r t)) := by
    rw [closure_Ioo hrt.ne]
    exact hG.mono (Icc_subset_Icc hr.1 ht.2)
  exact le_on_closure hright hcont continuousOn_const
    (by rw [closure_Ioo hrt.ne]; exact right_mem_Icc.mpr hrt.le)

/-- An integrable density and a continuous scalar path extend an inequality
known on all strict interior intervals to every ordered closed subinterval.
The values at the original endpoints are retained. -/
theorem interiorOrder_extend_closedInterval
    (a b : ℝ) (hab : a < b) (E f : ℝ → ℝ)
    (hE : ContinuousOn E (Icc a b))
    (hf : IntegrableOn f (Ioo a b))
    (hbal : ∀ r t : ℝ, a < r → r ≤ t → t < b →
      E t - E r ≤ ∫ τ in r..t, f τ) :
    ∀ r t : ℝ, a ≤ r → r ≤ t → t ≤ b →
      E t - E r ≤ ∫ τ in r..t, f τ := by
  have hfInterval : IntervalIntegrable f volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).2 hf
  let P : ℝ → ℝ := fun x => ∫ τ in a..x, f τ
  have hP : ContinuousOn P (Icc a b) := by
    have h := intervalIntegral.continuousOn_primitive_interval'
      hfInterval left_mem_uIcc
    simpa only [P, uIcc_of_le hab.le] using h
  have hprimitive (r t : ℝ) (hr : r ∈ Icc a b) (ht : t ∈ Icc a b) :
      P t - P r = ∫ τ in r..t, f τ := by
    have hfr : IntervalIntegrable f volume a r :=
      hfInterval.mono_set (by
        simpa only [uIcc_of_le hr.1, uIcc_of_le hab.le] using
          (Icc_subset_Icc_right hr.2 : Icc a r ⊆ Icc a b))
    have hft : IntervalIntegrable f volume a t :=
      hfInterval.mono_set (by
        simpa only [uIcc_of_le ht.1, uIcc_of_le hab.le] using
          (Icc_subset_Icc_right ht.2 : Icc a t ⊆ Icc a b))
    exact intervalIntegral.integral_interval_sub_left hft hfr
  let G : ℝ → ℝ := fun x => E x - P x
  have hG : ContinuousOn G (Icc a b) := hE.sub hP
  have hinterior : AntitoneOn G (Ioo a b) := by
    intro r hr t ht hrt
    have hb := hbal r t hr.1 hrt ht.2
    have hp := hprimitive r t (Ioo_subset_Icc_self hr) (Ioo_subset_Icc_self ht)
    change E t - P t ≤ E r - P r
    linarith only [hb, hp]
  have hclosed := antitoneOn_Icc_of_continuousOn_Ioo a b G hG hinterior
  intro r t hr hrt ht
  have hrc : r ∈ Icc a b := ⟨hr, hrt.trans ht⟩
  have htc : t ∈ Icc a b := ⟨hr.trans hrt, ht⟩
  have horder : E t - P t ≤ E r - P r := hclosed hrc htc hrt
  have hp := hprimitive r t hrc htc
  linarith only [horder, hp]

end MathLeanDirichletHeatKernelBounds.Internal.Variational
