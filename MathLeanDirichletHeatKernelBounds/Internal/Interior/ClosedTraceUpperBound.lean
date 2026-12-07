/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Interval
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.ContinuousOn

import Mathlib.MeasureTheory.Function.LpOrder
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.PositivePartPotential
import Mathlib.Tactic.Linarith

/-! A continuous `L²`-valued path inherits an almost-everywhere spatial upper
bound at every time in a closed interval from that bound at almost every
interior time. This is an abstract trace lemma; it makes no assertion about
pointwise representatives of an underlying space-time function. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped Topology

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

private theorem positivePartL2_sub_eq_zero_of_ae_le
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f c : Lp ℝ 2 μ)
    (hfc : (f : α → ℝ) ≤ᵐ[μ] (c : α → ℝ)) :
    positivePartL2 (f - c) = 0 := by
  have hzero : ((0 : Lp ℝ 2 μ) : α → ℝ) =ᵐ[μ] (fun _ => 0) :=
    Lp.coeFn_zero (E := ℝ) (p := 2) (μ := μ)
  apply Lp.ext
  filter_upwards [positivePartL2_ae (f - c), Lp.coeFn_sub f c, hfc, hzero]
    with x hpart hsub hle hz
  rw [hpart, hsub, hz]
  exact max_eq_right (sub_nonpos.mpr hle)

/-- An almost-everywhere spatial upper bound for a continuous `L²` trace on
almost every interior time holds for every time in the closed interval. -/
theorem continuousOn_lp_ae_upper_bound
    {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    {a b M : ℝ} (hab : a < b) (h : ℝ → Lp ℝ 2 μ)
    (hh : ContinuousOn h (Icc a b))
    (hupper : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo a b)),
      ∀ᵐ x ∂μ, (h t : α → ℝ) x ≤ M) :
    ∀ t ∈ Icc a b, ∀ᵐ x ∂μ, (h t : α → ℝ) x ≤ M := by
  have hM : MemLp (fun _ : α => M) 2 μ := memLp_const M
  let c : Lp ℝ 2 μ := hM.toLp (fun _ => M)
  have hc : (c : α → ℝ) =ᵐ[μ] (fun _ => M) := hM.coeFn_toLp
  let w : ℝ → Lp ℝ 2 μ := fun t => positivePartL2 (h t - c)
  have hwcont : ContinuousOn w (Icc a b) := by
    exact positivePartL2_continuous.comp_continuousOn (hh.sub continuousOn_const)
  have hwzeroAt : ∀ t, (∀ᵐ x ∂μ, (h t : α → ℝ) x ≤ M) → w t = 0 := by
    intro t ht
    have htc : (h t : α → ℝ) ≤ᵐ[μ] (c : α → ℝ) := by
      filter_upwards [ht, hc] with x htx hcx
      exact htx.trans_eq hcx.symm
    exact positivePartL2_sub_eq_zero_of_ae_le (h t) c htc
  have hwzero : w =ᵐ[(volume : Measure ℝ).restrict (Ioo a b)] fun _ => 0 := by
    filter_upwards [hupper] with t ht
    exact hwzeroAt t ht
  have hwzeroOn : EqOn w (fun _ => 0) (Icc a b) := by
    apply Measure.eqOn_Icc_of_ae_eq (volume : Measure ℝ) hab.ne
    · exact ae_restrict_of_ae_eq_of_ae_restrict Ioo_ae_eq_Icc hwzero
    · exact hwcont
    · exact continuousOn_const
  intro t ht
  have hwt : w t = 0 := hwzeroOn ht
  have hpartzero : positivePartL2 (h t - c) = 0 := by
    simpa only [w] using hwt
  have hpartAE : (positivePartL2 (h t - c) : α → ℝ) =ᵐ[μ] (fun _ => 0) := by
    rw [hpartzero]
    exact Lp.coeFn_zero (E := ℝ) (p := 2) (μ := μ)
  have htcAE : (h t : α → ℝ) ≤ᵐ[μ] (c : α → ℝ) := by
    filter_upwards [hpartAE, positivePartL2_ae (h t - c), Lp.coeFn_sub (h t) c]
      with x hp hpart hsub
    have hpartx := hpart
    rw [hsub] at hpartx
    have hmax : max ((h t : α → ℝ) x - (c : α → ℝ) x) 0 = 0 :=
      hpartx.symm.trans hp
    have hdiff : (h t : α → ℝ) x - (c : α → ℝ) x ≤ 0 := by
      by_contra hnot
      have hpos : 0 < (h t : α → ℝ) x - (c : α → ℝ) x := lt_of_not_ge hnot
      rw [max_eq_left hpos.le] at hmax
      linarith
    exact sub_nonpos.mp hdiff
  filter_upwards [htcAE, hc] with x htx hcx
  exact htx.trans_eq hcx

/-- Spatial nonnegativity at almost every interior time persists to both endpoints. -/
theorem continuousOn_lp_ae_nonneg
    {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    {a b : ℝ} (hab : a < b) (h : ℝ → Lp ℝ 2 μ)
    (hh : ContinuousOn h (Icc a b))
    (hnonneg : ∀ᵐ t ∂volume.restrict (Ioo a b), ∀ᵐ x ∂μ, 0 ≤ (h t : α → ℝ) x) :
    ∀ t ∈ Icc a b, ∀ᵐ x ∂μ, 0 ≤ (h t : α → ℝ) x := by
  have hu : ∀ᵐ t ∂volume.restrict (Ioo a b),
      ∀ᵐ x ∂μ, ((-(h t) : Lp ℝ 2 μ) : α → ℝ) x ≤ 0 := by
    filter_upwards [hnonneg] with t ht
    filter_upwards [ht, Lp.coeFn_neg (h t)] with x hx he
    rw [he]
    exact neg_nonpos.mpr hx
  intro t ht
  filter_upwards [continuousOn_lp_ae_upper_bound μ hab (fun t => -h t) hh.neg hu t ht,
    Lp.coeFn_neg (h t)] with x hx he
  rw [he] at hx
  exact neg_nonpos.mp hx

end MathLeanDirichletHeatKernelBounds.Internal.Variational
