/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Strong L² convergence from the actual representatives' squared errors. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Filter
open scoped Topology

/-- Convergence of the integral squared error gives strong convergence of the
corresponding L² classes, independently of the representatives chosen by `Lp`. -/
theorem l2_tendsto_of_integral_norm_sub_sq
    {α V : Type*} [MeasurableSpace α] [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (μ : Measure α)
    (v : ℕ → α → V) (u : α → V)
    (hv : ∀ n, MemLp (v n) 2 μ) (hu : MemLp u 2 μ)
    (hlim : Tendsto (fun n => ∫ t, ‖v n t - u t‖ ^ 2 ∂μ) atTop (𝓝 (0 : ℝ))) :
    Tendsto (fun n => (hv n).toLp (v n)) atTop (𝓝 (hu.toLp u)) := by
  have heq (n : ℕ) :
      ‖(hv n).toLp (v n) - hu.toLp u‖ ^ 2 = ∫ t, ‖v n t - u t‖ ^ 2 ∂μ := by
    calc
      _ = ∫ t, ‖((hv n).toLp (v n) - hu.toLp u : Lp V 2 μ) t‖ ^ 2 ∂μ := by
        simpa only [L2.inner_def, real_inner_self_eq_norm_sq] using
          (real_inner_self_eq_norm_sq ((hv n).toLp (v n) - hu.toLp u)).symm
      _ = _ := by
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_sub ((hv n).toLp (v n)) (hu.toLp u),
          (hv n).coeFn_toLp, hu.coeFn_toLp] with t ht hvt hut
        rw [ht, Pi.sub_apply, hvt, hut]
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hsq : Tendsto (fun n => ‖(hv n).toLp (v n) - hu.toLp u‖ ^ 2)
      atTop (𝓝 (0 : ℝ)) := by
    simpa only [heq] using hlim
  have hsqrt := Real.continuous_sqrt.continuousAt.tendsto.comp hsq
  simpa only [Function.comp_def, Real.sqrt_sq_eq_abs, abs_norm, Real.sqrt_zero] using hsqrt

end MathLeanDirichletHeatKernelBounds.Internal.Variational
