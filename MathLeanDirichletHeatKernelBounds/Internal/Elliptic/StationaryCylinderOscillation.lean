/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.CylinderAverages
public import Mathlib.MeasureTheory.Function.L2Space
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.MeasureBasics
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Ring

/-! The genuine cylinder average and quadratic oscillation of a stationary
raw profile, with actual local L² membership. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open MeasureTheory Set Metric
open scoped ENNReal

private theorem stationaryCylinder_average_cancel (T V A : ℝ) (hT : T ≠ 0) :
    (T * V)⁻¹ * (T * A) = V⁻¹ * A := by
  rw [mul_inv_rev]
  calc
    V⁻¹ * T⁻¹ * (T * A) = V⁻¹ * (T⁻¹ * T) * A := by ring
    _ = V⁻¹ * A := by rw [inv_mul_cancel₀ hT, mul_one]

/-- A stationary cylinder's average is its actual ball average, and its
quadratic oscillation is the spatial oscillation multiplied by the positive
time length. All integrals come from the given local L² carrier. -/
theorem stationary_cylinder_quadratic_oscillation
    {d : ℕ} (s t0 : ℝ) (x0 : Space d) (r : ℝ) (hr : 0 < r)
    (u : Space d → ℝ)
    (hu : MemLp u 2 ((volume : Measure (Space d)).restrict (ball x0 r))) :
    let U : SpaceTime d → ℝ := fun z => u z.2
    let Q := centeredCylinder s univ t0 x0 r
    let m := ⨍ x in ball x0 r, u x
    MemLp U 2 ((volume : Measure (SpaceTime d)).restrict Q) ∧
    cylinderAverage s univ t0 x0 r U = m ∧
    Integrable (fun z => (U z - cylinderAverage s univ t0 x0 r U) ^ 2)
      ((volume : Measure (SpaceTime d)).restrict Q) ∧
    (∫ z in Q, (U z - cylinderAverage s univ t0 x0 r U) ^ 2) =
      r ^ (2 * s) * ∫ x in ball x0 r, (u x - m) ^ 2 := by
  intro U Q m
  let I : Set ℝ := Ioo (t0 - r ^ (2 * s)) t0
  let B : Set (Space d) := ball x0 r
  let μI : Measure ℝ := volume.restrict I
  let μB : Measure (Space d) := volume.restrict B
  let : IsFiniteMeasure μI := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure μB := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have hpow : 0 < r ^ (2 * s) := Real.rpow_pos_of_pos hr _
  have hQ : Q = I ×ˢ B := by
    simp only [Q, I, B, centeredCylinder, backwardInterval, univ_inter]
  have htime : (volume : Measure ℝ).real I = r ^ (2 * s) := by
    have hlength : t0 - (t0 - r ^ (2 * s)) = r ^ (2 * s) := by ring
    simp only [I, Measure.real_def, Real.volume_Ioo, hlength,
      ENNReal.toReal_ofReal hpow.le]
  have htime' : μI.real univ = r ^ (2 * s) := by
    simpa only [μI, Measure.real_def, Measure.restrict_apply_univ] using htime
  have hvolume : (volume : Measure (SpaceTime d)).real Q =
      r ^ (2 * s) * (volume : Measure (Space d)).real B := by
    rw [Measure.real_def, hQ, spacetime_volume_eq_prod, Measure.prod_prod,
      ENNReal.toReal_mul]
    change (volume : Measure ℝ).real I * (volume : Measure (Space d)).real B = _
    rw [htime]
  have hLpProd : MemLp (fun z : SpaceTime d => u z.2) 2 (μI.prod μB) :=
    hu.comp_snd μI
  have hULp : MemLp U 2 ((volume : Measure (SpaceTime d)).restrict Q) := by
    rw [hQ, spacetime_restrict_eq_prod]
    exact hLpProd
  have hraw : (∫ z in Q, U z) = r ^ (2 * s) * ∫ x in B, u x := by
    rw [hQ, spacetime_restrict_eq_prod]
    change (∫ z, u z.2 ∂μI.prod μB) = _
    rw [integral_fun_snd (μ := μI) (ν := μB) u, htime', smul_eq_mul]
  have hmean : cylinderAverage s univ t0 x0 r U = m := by
    change (⨍ z in Q, U z) = (⨍ x in B, u x)
    simp only [setAverage_eq, smul_eq_mul]
    rw [hvolume, hraw]
    exact stationaryCylinder_average_cancel _ _ _ hpow.ne'
  have hcenter : MemLp (fun x => u x - m) 2 μB := hu.sub (memLp_const m)
  have hcenterProd : MemLp (fun z : SpaceTime d => u z.2 - m) 2 (μI.prod μB) :=
    hcenter.comp_snd μI
  have hsq : Integrable (fun z => (U z - m) ^ 2)
      ((volume : Measure (SpaceTime d)).restrict Q) := by
    rw [hQ, spacetime_restrict_eq_prod]
    exact hcenterProd.integrable_sq
  refine ⟨hULp, hmean, ?_, ?_⟩
  · rw [hmean]
    exact hsq
  · rw [hmean, hQ, spacetime_restrict_eq_prod]
    change (∫ z, (u z.2 - m) ^ 2 ∂μI.prod μB) = _
    rw [integral_fun_snd (μ := μI) (ν := μB) (fun x => (u x - m) ^ 2),
      htime', smul_eq_mul]

end MathLeanDirichletHeatKernelBounds.Internal

end
