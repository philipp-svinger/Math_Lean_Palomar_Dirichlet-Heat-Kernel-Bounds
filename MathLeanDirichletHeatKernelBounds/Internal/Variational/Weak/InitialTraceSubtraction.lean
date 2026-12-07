/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Interface.Definitions
public import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
public import Mathlib.Topology.Instances.ENNReal.Lemmas

/-! Subtract two actual traces approaching the same initial datum. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Filter Set
open scoped ENNReal Topology

/-- Two functions approaching the same datum in an extended `Lp` norm have a
difference approaching zero. The triangle inequality in the pinned Mathlib
version needs no separate measurability or finiteness premise. -/
theorem eLpNorm_sub_tendsto_zero_of_common_limit
    {α β : Type*} [MeasurableSpace α] (μ : Measure α) (l : Filter β)
    (p : ℝ≥0∞) (hp : 1 ≤ p) (u v : β → α → ℝ) (g : α → ℝ)
    (hu : Tendsto (fun t => eLpNorm (fun x => u t x - g x) p μ) l (𝓝 0))
    (hv : Tendsto (fun t => eLpNorm (fun x => v t x - g x) p μ) l (𝓝 0)) :
    Tendsto (fun t => eLpNorm (fun x => u t x - v t x) p μ) l (𝓝 0) := by
  have hsum : Tendsto (fun t =>
      eLpNorm (fun x => u t x - g x) p μ +
        eLpNorm (fun x => v t x - g x) p μ) l (𝓝 0) := by
    simpa only [zero_add] using hu.add hv
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (Eventually.of_forall fun _ => bot_le) ?_
  exact Eventually.of_forall fun t => by
    calc
      eLpNorm (fun x => u t x - v t x) p μ =
          eLpNorm ((fun x => u t x - g x) - (fun x => v t x - g x)) p μ := by
        apply eLpNorm_congr_ae
        exact Eventually.of_forall fun x => by simp only [Pi.sub_apply]; ring
      _ ≤ eLpNorm (fun x => u t x - g x) p μ +
          eLpNorm (fun x => v t x - g x) p μ := eLpNorm_sub_le hp

/-- The literal difference of two functions with the same public initial trace
has zero public initial trace. No change of representatives is made. -/
theorem hasInitialTrace_sub_common
    {d : ℕ} (D : Set (Space d)) (u v : SpaceTime d → ℝ) (g : Space d → ℝ)
    (hu : HasInitialTrace D u g) (hv : HasInitialTrace D v g) :
    HasInitialTrace D (fun z => u z - v z) (0 : Space d → ℝ) := by
  intro A hA hAD
  have h := eLpNorm_sub_tendsto_zero_of_common_limit (volume.restrict A)
    (𝓝[>] (0 : ℝ)) 2 (by norm_num)
    (fun t x => u (t, x)) (fun t x => v (t, x)) g (hu A hA hAD) (hv A hA hAD)
  simpa only [Pi.zero_apply, sub_zero] using h

end MathLeanDirichletHeatKernelBounds.Internal.Variational
