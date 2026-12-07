/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.TailDecomposition

/-! A lower bound for a time-integrated tail from a separated set of spatial
points, as used in the off-diagonal heat kernel estimate. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

open MeasureTheory Metric Set
open scoped ENNReal

/-- On a set outside the tail ball, a uniform lower bound for (u) and an
upper bound for distance give an explicit contribution to the tail. -/
theorem tailTimeNorm_one_ge_of_uniform_lower_on_set
    {d : ℕ} {s r : ℝ} {x : Space d} {u : SpaceTime d → ℝ}
    {I : Set ℝ} (hI : MeasurableSet I) {E : Set (Space d)} (hEmeas : MeasurableSet E)
    (hr : 0 < r) (hE : E ⊆ (ball x r)ᶜ) {m M : ℝ} (hm : 0 ≤ m) (_hM : 0 < M)
    (hq : 0 ≤ (d : ℝ) + 2 * s)
    (hDist : ∀ y ∈ E, ‖y - x‖ ≤ M)
    (hValues : ∀ t ∈ I, ∀ y ∈ E, m ≤ u (t, y)) :
    ENNReal.ofReal (r ^ (2 * s)) *
        (ENNReal.ofReal (m / M ^ ((d : ℝ) + 2 * s)) * volume E) * volume I ≤
      tailTimeNorm 1 I s r x u := by
  let q : ℝ := (d : ℝ) + 2 * s
  let c : ℝ≥0∞ :=
    ENNReal.ofReal (r ^ (2 * s)) * (ENNReal.ofReal (m / M ^ q) * volume E)
  have hPoint (t : ℝ) (ht : t ∈ I) : c ≤ tail s r x u t := by
    unfold c tail
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc
      _ = ∫⁻ y in E, ENNReal.ofReal (m / M ^ q) := by
        rw [lintegral_const, Measure.restrict_apply_univ]
      _ ≤ ∫⁻ y in E, ENNReal.ofReal (|u (t, y)| / ‖y - x‖ ^ q) := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem hEmeas] with y hy
        have hyr : r ≤ ‖y - x‖ := by
          simpa only [Set.mem_compl_iff, mem_ball, dist_eq_norm, not_lt] using hE hy
        have hy0 : 0 < ‖y - x‖ := hr.trans_le hyr
        apply ENNReal.ofReal_le_ofReal
        calc
          m / M ^ q ≤ m / ‖y - x‖ ^ q :=
            div_le_div_of_nonneg_left hm (Real.rpow_pos_of_pos hy0 q)
              (Real.rpow_le_rpow hy0.le (hDist y hy) hq)
          _ ≤ |u (t, y)| / ‖y - x‖ ^ q :=
            div_le_div_of_nonneg_right ((hValues t ht y hy).trans (le_abs_self _))
              (Real.rpow_nonneg hy0.le q)
      _ ≤ _ := lintegral_mono_set hE
  have hC : AEStronglyMeasurable (fun _ : ℝ => c) (volume.restrict I) :=
    aestronglyMeasurable_const
  have hAE : ∀ᵐ t ∂volume.restrict I, ‖(fun _ : ℝ => c) t‖ₑ ≤ ‖tail s r x u t‖ₑ := by
    filter_upwards [ae_restrict_mem hI] with t ht
    simpa only [eNorm_eq_self] using hPoint t ht
  have hNorm := eLpNorm_mono_eNorm_ae (p := (1 : ℝ≥0∞)) hC hAE
  rw [eLpNorm_const' c one_ne_zero ENNReal.one_ne_top, eNorm_eq_self,
    Measure.restrict_apply_univ] at hNorm
  simpa only [tailTimeNorm, ENNReal.toReal_one, div_one, ENNReal.rpow_one, c, q] using hNorm

end MathLeanDirichletHeatKernelBounds.Internal.HeatKernel
