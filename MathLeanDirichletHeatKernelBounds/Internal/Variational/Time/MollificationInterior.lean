/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.Mollification
import Mathlib.Topology.UniformSpace.HeineCantor

/-! Uniform recovery of continuous traces on strict interior time intervals. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Zero-extended time averages recover a continuous trace uniformly on every
strict interior closed interval. No assertion is made at the extension jumps. -/
theorem timeMollify_indicator_tendstoUniformlyOn
    {a b c d : ℝ} (hac : a < c) (hdb : d < b)
    {h : ℝ → E} (hh : ContinuousOn h (Icc a b)) :
    TendstoUniformlyOn
      (fun n => timeMollify (timeMollifyRadius n) (timeMollifyRadius_pos n)
        ((Ioo a b).indicator h)) h atTop (Icc c d) := by
  have hm : AEStronglyMeasurable ((Ioo a b).indicator h) volume :=
    (aestronglyMeasurable_indicator_iff measurableSet_Ioo).mpr
      (hh.aestronglyMeasurable_of_subset_isCompact isCompact_Icc
        measurableSet_Ioo Ioo_subset_Icc_self)
  have huc := isCompact_Icc.uniformContinuousOn_of_continuous hh
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  obtain ⟨δ, hδ, hclose⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / 2)
    (half_pos hε)
  have hrad : Tendsto timeMollifyRadius atTop (𝓝 (0 : ℝ)) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hsmall : ∀ᶠ n in atTop,
      timeMollifyRadius n < min δ (min (c - a) (b - d)) :=
    hrad.eventually (gt_mem_nhds (lt_min hδ (lt_min (sub_pos.mpr hac)
      (sub_pos.mpr hdb))))
  filter_upwards [hsmall] with n hn
  intro t ht
  have htI : t ∈ Ioo a b := ⟨hac.trans_le ht.1, ht.2.trans_lt hdb⟩
  have hbound :=
    (timeBump (timeMollifyRadius n) (timeMollifyRadius_pos n)).dist_normed_convolution_le
      (μ := volume) (x₀ := t) (ε := ε / 2) hm
  have hlocal : ∀ x ∈ Metric.ball t (timeMollifyRadius n),
      dist ((Ioo a b).indicator h x) ((Ioo a b).indicator h t) ≤ ε / 2 := by
    intro x hx
    have hxt : dist x t < timeMollifyRadius n := hx
    have hxt' : |x - t| < timeMollifyRadius n := by
      simpa only [Real.dist_eq] using hxt
    have hleft := (abs_lt.mp hxt').1
    have hright := (abs_lt.mp hxt').2
    have hna : timeMollifyRadius n < c - a := (lt_min_iff.mp
      (lt_min_iff.mp hn).2).1
    have hnb : timeMollifyRadius n < b - d := (lt_min_iff.mp
      (lt_min_iff.mp hn).2).2
    have hxI : x ∈ Ioo a b := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    rw [indicator_of_mem hxI, indicator_of_mem htI]
    exact (hclose x (Ioo_subset_Icc_self hxI) t (Ioo_subset_Icc_self htI)
      (hxt.trans (lt_min_iff.mp hn).1)).le
  have hdist : dist
      (timeMollify (timeMollifyRadius n) (timeMollifyRadius_pos n)
        ((Ioo a b).indicator h) t) (h t) ≤ ε / 2 := by
    simpa only [timeMollify, timeMollifier, timeBump, indicator_of_mem htI] using
      hbound hlocal
  simpa only [dist_comm] using hdist.trans_lt (half_lt_self hε)

/-- Interior uniform convergence retains the literal original representative
when it agrees almost everywhere with the continuous trace. -/
theorem timeMollify_indicator_tendstoUniformlyOn_of_ae_eq
    {a b c d : ℝ} (hac : a < c) (hdb : d < b)
    {f h : ℝ → E} (hh : ContinuousOn h (Icc a b))
    (hfh : f =ᵐ[volume.restrict (Ioo a b)] h) :
    TendstoUniformlyOn
      (fun n => timeMollify (timeMollifyRadius n) (timeMollifyRadius_pos n)
        ((Ioo a b).indicator f)) h atTop (Icc c d) := by
  have heq : (Ioo a b).indicator f =ᵐ[volume] (Ioo a b).indicator h := by
    filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp hfh] with t ht
    by_cases hmem : t ∈ Ioo a b
    · simp only [indicator_of_mem hmem, ht hmem]
    · simp only [indicator_of_notMem hmem]
  have havg (n : ℕ) := timeMollify_congr_ae (timeMollifyRadius n)
    (timeMollifyRadius_pos n) heq
  have hfunctions : (fun n => timeMollify (timeMollifyRadius n)
      (timeMollifyRadius_pos n) ((Ioo a b).indicator f)) =
      (fun n => timeMollify (timeMollifyRadius n)
        (timeMollifyRadius_pos n) ((Ioo a b).indicator h)) := funext havg
  rw [hfunctions]
  exact timeMollify_indicator_tendstoUniformlyOn hac hdb hh

end MathLeanDirichletHeatKernelBounds.Internal.Variational
