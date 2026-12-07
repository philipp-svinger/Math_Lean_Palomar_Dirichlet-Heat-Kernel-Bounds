/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Interface.Definitions
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.NormNum

/-! The actual one-dimensional interval used in the initial barrier problem.
The ambient spatial carrier remains `Space 1` throughout.
-/

@[expose] public section
noncomputable section
namespace MathLeanDirichletHeatKernelBounds.Internal

open Set Metric

/-- The interval `(-1,0)` in the unique spatial coordinate is a nonempty,
open, bounded domain in the project's actual one-dimensional carrier. -/
theorem onePhase_initialInterval_geometry :
    IsOpen {x : Space 1 | (-1 : ℝ) < x 0 ∧ x 0 < 0} ∧
    Bornology.IsBounded {x : Space 1 | (-1 : ℝ) < x 0 ∧ x 0 < 0} ∧
    Set.Nonempty {x : Space 1 | (-1 : ℝ) < x 0 ∧ x 0 < 0} := by
  let e : Space 1 ≃L[ℝ] ℝ := PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 => ℝ)
  let D : Set (Space 1) := {x | (-1 : ℝ) < x 0 ∧ x 0 < 0}
  have he (x : Space 1) : e x = x 0 := rfl
  have hpre : D = e ⁻¹' Ioo (-1 : ℝ) 0 := by
    ext x
    simp only [D, mem_ofPred_eq, mem_preimage, mem_Ioo, he]
  have himage : D = e.symm '' Ioo (-1 : ℝ) 0 := by
    rw [hpre]
    ext x
    constructor
    · intro hx
      exact ⟨e x, hx, e.symm_apply_apply x⟩
    · rintro ⟨y, hy, rfl⟩
      change e (e.symm y) ∈ Ioo (-1 : ℝ) 0
      simpa only [e.apply_symm_apply] using hy
  have hopen : IsOpen D := by
    rw [hpre]
    exact isOpen_Ioo.preimage e.continuous
  have hbounded : Bornology.IsBounded D := by
    rw [himage]
    exact e.symm.toContinuousLinearMap.lipschitzWith.isBounded_image (isBounded_Ioo (-1 : ℝ) 0)
  refine ⟨hopen, hbounded, e.symm (-1 / 2), ?_⟩
  change e.symm (-1 / 2) ∈ D
  rw [hpre]
  change (-1 : ℝ) < e (e.symm (-1 / 2)) ∧ e (e.symm (-1 / 2)) < 0
  rw [e.apply_symm_apply]
  norm_num

end MathLeanDirichletHeatKernelBounds.Internal
