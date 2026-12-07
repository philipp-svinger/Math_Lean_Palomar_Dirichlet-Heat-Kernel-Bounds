/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.NormDominatedConvergence

/-! Strong vector-valued convergence controlled by a scalar varying majorant.
This form is used when the original interior and interaction graph norms
control a nonlinear energy test in a different ambient space. -/

@[expose] public section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Filter Set
open scoped ENNReal Topology

/-- A scalar Lᵖ-convergent family controlling the norms of vector differences
turns pointwise convergence into strong Lᵖ convergence, also on infinite
measure spaces. No common integrable pointwise majorant is assumed. -/
theorem tendsto_eLpNorm_of_ae_of_real_difference_majorant
    {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ∞)
    {f : ℕ → α → E} {f₀ : α → E} {g : ℕ → α → ℝ} {g₀ : α → ℝ}
    (hf : ∀ n, AEStronglyMeasurable (f n) μ)
    (hf₀ : AEStronglyMeasurable f₀ μ)
    (hg : ∀ n, MemLp (g n) p μ) (hg₀ : MemLp g₀ p μ)
    (hbound : ∀ n, ∀ᵐ x ∂μ, ‖f n x - f₀ x‖ ≤ ‖g n x‖)
    (hfg : ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 (f₀ x)))
    (hgg : Tendsto (fun n => eLpNorm (g n - g₀) p μ) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (f n - f₀) p μ) atTop (𝓝 0) := by
  have hdiff (n : ℕ) : AEStronglyMeasurable (f n - f₀) μ := (hf n).sub hf₀
  have hpoint : ∀ᵐ x ∂μ,
      Tendsto (fun n => ‖f n x - f₀ x‖) atTop (𝓝 (0 : ℝ)) := by
    filter_upwards [hfg] with x hx
    simpa only [sub_self, norm_zero] using (hx.sub_const (f₀ x)).norm
  have hscalar := tendsto_eLpNorm_of_ae_of_convergent_majorant
    (f := fun n x => ‖f n x - f₀ x‖) (f₀ := (0 : α → ℝ)) hp hp_top
    (fun n => (hdiff n).norm) MemLp.zero hg hg₀
    (fun n => by
      filter_upwards [hbound n] with x hx
      simpa only [norm_norm] using hx) hpoint hgg
  have heq : (fun n => eLpNorm ((fun x => ‖f n x - f₀ x‖) - (0 : α → ℝ)) p μ) =
      (fun n => eLpNorm (f n - f₀) p μ) := by
    funext n
    simpa only [sub_zero, Pi.sub_apply] using eLpNorm_norm (f n - f₀) (hdiff n)
  exact Eq.mp (congrArg (fun F : ℕ → ℝ≥0∞ => Tendsto F atTop (𝓝 0)) heq) hscalar

end MathLeanDirichletHeatKernelBounds.Internal.Variational
