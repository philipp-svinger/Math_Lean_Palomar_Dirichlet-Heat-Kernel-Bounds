/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.TailDecomposition
import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.SharpL2Tail
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.Tails

/-! Uniform section energy controls the extended temporal tail norm. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

open Filter MeasureTheory Set
open scoped ENNReal

/-- A uniform spatial L² bound and literal exterior zero suffice for the
actual extended time supremum of the ordinary tail at any positive radius. -/
theorem tailTimeNorm_top_lt_top_of_uniform_sections
    {d : ℕ} (hd : 0 < d) {s : ℝ} (hs : 0 < s)
    (I : Set ℝ) (hI : MeasurableSet I) (Ω : Set (Space d)) (hΩ : MeasurableSet Ω)
    (R : ℝ) (hR : 0 < R) (x : Space d) (u : SpaceTime d → ℝ)
    (hu : AEStronglyMeasurable u (volume.restrict (I ×ˢ (univ : Set (Space d)))))
    (hZero : ∀ z, z.2 ∉ Ω → u z = 0)
    (M : ℝ) (_hM : 0 ≤ M)
    (hSections : ∀ t ∈ I, MemLp (fun y => u (t, y)) 2 (volume.restrict Ω) ∧
      (eLpNorm (fun y => u (t, y)) 2 (volume.restrict Ω)).toReal ≤ M) :
    tailTimeNorm ∞ I s R x u < ∞ := by
  obtain ⟨C, hC, hBound⟩ := ordinary_tail_global_l2_bound_exists hd hs
  let A := ENNReal.ofReal (C * R ^ (-(d : ℝ) / 2)) * ENNReal.ofReal M
  have hA : A < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  have hTail : ∀ᵐ t ∂volume.restrict I, tail s R x u t ≤ A := by
    filter_upwards [ae_restrict_mem hI] with t ht
    let f (y : Space d) := u (t, y)
    have hf := hSections t ht
    have hInd : Ω.indicator f = f := by
      funext y
      by_cases hy : y ∈ Ω
      · exact indicator_of_mem hy f
      · exact (indicator_of_notMem hy f).trans (hZero (t, y) hy).symm
    have hMem : MemLp f 2 volume :=
      hInd ▸ (memLp_indicator_iff_restrict hΩ.nullMeasurableSet).2 hf.1
    have hNorm : eLpNorm f 2 volume = eLpNorm f 2 (volume.restrict Ω) := by
      conv_lhs => rw [← hInd]
      exact eLpNorm_indicator_eq_eLpNorm_restrict hΩ.nullMeasurableSet
    have hN : eLpNorm f 2 volume ≤ ENNReal.ofReal M := by
      rw [hNorm, ← ENNReal.ofReal_toReal hf.1.eLpNorm_ne_top]
      exact ENNReal.ofReal_le_ofReal hf.2
    exact (hBound R hR x f hMem).trans (mul_le_mul' le_rfl hN)
  let u' := hu.mk u
  have hu' : u =ᵐ[volume.restrict (I ×ˢ (univ : Set (Space d)))] u' := hu.ae_eq_mk
  have hTailMeas : AEStronglyMeasurable (fun t => tail s R x u t) (volume.restrict I) := by
    apply ((measurable_tail_time s R x hu.measurable_mk).aestronglyMeasurable.restrict).congr
    filter_upwards [ae_slices_of_ae_spacetime_restrict hu'] with t ht
    have hSpace : (fun y => u (t, y)) =ᵐ[volume] (fun y => u' (t, y)) := by
      simpa only [Measure.restrict_univ, Filter.EventuallyEq] using ht
    exact (tail_congr_ae s R x t hSpace).symm
  unfold tailTimeNorm
  rw [eLpNorm_exponent_top hTailMeas]
  have hNorm : ∀ᵐ t ∂volume.restrict I, ‖tail s R x u t‖ₑ ≤ A := by
    filter_upwards [hTail] with t ht
    change tail s R x u t ≤ A
    exact ht
  exact (eLpNormEssSup_le_of_ae_eNorm_bound hNorm).trans_lt hA

end MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

end
