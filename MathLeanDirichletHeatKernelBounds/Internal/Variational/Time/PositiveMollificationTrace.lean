/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.MollificationInterior
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.PositivePartPotential

/-! Uniform bounds and interior traces of positive parts of actual time averages. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Filter Set
open scoped ENNReal Topology

variable {X : Type*} [MeasurableSpace X] {ν : Measure X}

/-- Taking the positive part does not increase the spatial L² norm. -/
theorem positivePartL2_norm_le (v : Lp ℝ 2 ν) : ‖positivePartL2 v‖ ≤ ‖v‖ := by
  have hz : positivePartL2 (0 : Lp ℝ 2 ν) = 0 :=
    Lp.lipschitzWith_pos_part.compLp_zero (max_eq_right le_rfl)
  simpa only [hz, sub_zero] using positivePartL2_norm_sub_le v 0

/-- An essential bound on the original interior Hilbert path bounds the
positive part of every actual zero-extended time average, at every time. -/
theorem positivePart_timeMollify_indicator_norm_le
    (I : Set ℝ) (hI : MeasurableSet I) (f : ℝ → Lp ℝ 2 ν)
    (hf : AEStronglyMeasurable f (volume.restrict I))
    (M : ℝ) (hM : 0 ≤ M) (hb : ∀ᵐ t ∂volume.restrict I, ‖f t‖ ≤ M)
    (ε : ℝ) (hε : 0 < ε) (t : ℝ) :
    ‖positivePartL2 (timeMollify ε hε (I.indicator f) t)‖ ≤ M := by
  have hm : AEStronglyMeasurable (I.indicator f) volume :=
    (aestronglyMeasurable_indicator_iff hI).2 hf
  have hbound : ∀ᵐ t ∂volume, ‖I.indicator f t‖ ≤ M := by
    filter_upwards [(ae_restrict_iff' hI).mp hb] with t ht
    by_cases hmem : t ∈ I
    · simpa only [indicator_of_mem hmem] using ht hmem
    · simpa only [indicator_of_notMem hmem, norm_zero] using hM
  exact (positivePartL2_norm_le _).trans
    (timeMollify_norm_le_of_ae ε hε (I.indicator f) hm M hM hbound t)

/-- Positive parts of literal time averages recover the positive continuous
trace uniformly on every strict interior closed interval. -/
theorem positivePart_timeMollify_indicator_tendstoUniformlyOn
    {a b c d : ℝ} (hac : a < c) (hdb : d < b)
    {f h : ℝ → Lp ℝ 2 ν} (hh : ContinuousOn h (Icc a b))
    (hfh : f =ᵐ[volume.restrict (Ioo a b)] h) :
    TendstoUniformlyOn
      (fun n t => positivePartL2
        (timeMollify (timeMollifyRadius n) (timeMollifyRadius_pos n)
          ((Ioo a b).indicator f) t))
      (fun t => positivePartL2 (h t)) atTop (Icc c d) :=
  positivePartL2_lipschitz.uniformContinuous.comp_tendstoUniformlyOn
    (timeMollify_indicator_tendstoUniformlyOn_of_ae_eq hac hdb hh hfh)

end MathLeanDirichletHeatKernelBounds.Internal.Variational
