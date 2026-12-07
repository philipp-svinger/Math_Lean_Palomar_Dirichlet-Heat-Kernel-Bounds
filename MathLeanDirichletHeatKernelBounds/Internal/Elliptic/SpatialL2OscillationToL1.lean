/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.FractionalPoincare
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A finite-ball Cauchy--Schwarz step for actual spatial Campanato budgets. -/
@[expose] public section
noncomputable section
namespace MathLeanDirichletHeatKernelBounds.Internal
open MeasureTheory Metric
open scoped ENNReal

private theorem finiteMeasure_l2_power_budget_to_l1
    {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {r A beta D V : ℝ} (hr : 0 < r) (hA : 0 ≤ A) (hV : 0 ≤ V)
    (f : X → ℝ) (hf : MemLp f 2 μ) (hfinite : μ Set.univ < ∞)
    (hvolume : μ.real Set.univ = r ^ D * V)
    (hbudget : (∫ x, |f x| ^ 2 ∂μ) ≤ A * r ^ (D + 2 * beta)) :
    (∫ x, |f x| ∂μ) ≤ (A * V) ^ (1 / 2 : ℝ) * r ^ (D + beta) := by
  let : IsFiniteMeasure μ := ⟨hfinite⟩
  have hf' : MemLp (fun x => |f x|) (ENNReal.ofReal (2 : ℝ)) μ := by
    simpa only [ENNReal.ofReal_ofNat, Real.norm_eq_abs] using hf.norm
  have hg : MemLp (fun _ : X => (1 : ℝ)) (ENNReal.ofReal (2 : ℝ)) μ := by
    simpa only [ENNReal.ofReal_ofNat] using (memLp_const (1 : ℝ) : MemLp _ 2 μ)
  have hCS := integral_mul_le_Lp_mul_Lq_of_nonneg
    (μ := μ) (f := fun x => |f x|) (g := fun _ : X => (1 : ℝ))
    Real.HolderConjugate.two_two
    (Filter.Eventually.of_forall fun x => abs_nonneg (f x))
    (Filter.Eventually.of_forall fun _ => show (0 : ℝ) ≤ 1 by norm_num) hf' hg
  have hCS' : (∫ x, |f x| ∂μ) ≤ (∫ x, |f x|^2 ∂μ)^(1/2 : ℝ) *
      (μ.real Set.univ)^(1/2 : ℝ) := by
    simpa only [mul_one, Real.rpow_two, one_pow, integral_const, smul_eq_mul] using hCS
  have hroot := Real.rpow_le_rpow
    (integral_nonneg fun x => sq_nonneg (|f x|)) hbudget (by norm_num : (0 : ℝ) ≤ 1/2)
  calc
    _ ≤ (∫ x, |f x|^2 ∂μ)^(1/2 : ℝ)*(μ.real Set.univ)^(1/2 : ℝ) := hCS'
    _ ≤ (A*r^(D+2*beta))^(1/2 : ℝ)*(μ.real Set.univ)^(1/2 : ℝ) :=
      mul_le_mul_of_nonneg_right hroot (Real.rpow_nonneg ENNReal.toReal_nonneg _)
    _ = (A * V) ^ (1 / 2 : ℝ) * r ^ (D + beta) := by
      rw [hvolume,Real.mul_rpow hA (Real.rpow_nonneg hr.le _),
        Real.mul_rpow (Real.rpow_nonneg hr.le _) hV,
        ←Real.rpow_mul hr.le,←Real.rpow_mul hr.le,Real.mul_rpow hA hV]
      calc
        _ = (A^(1/2 : ℝ)*V^(1/2 : ℝ))*
            (r^((D+2*beta)*(1/2 : ℝ))*r^(D*(1/2 : ℝ))) := by ring
        _ = _ := by
          rw [←Real.rpow_add hr]
          congr 2
          ring

/-- Convert an actual quadratic integral budget on a ball into the literal
L1 Campanato budget, preserving its radius power and square-root coefficient. -/
theorem spatial_l2_ball_budget_to_l1
    {d : ℕ} (hd : 0 < d) (x₀ : Space d) {r A beta : ℝ} (hr : 0 < r)
    (hA : 0 ≤ A) (f : Space d → ℝ)
    (hf : MemLp f 2 (volume.restrict (ball x₀ r)))
    (hbudget : (∫ x in ball x₀ r, |f x| ^ 2) ≤ A * r ^ ((d : ℝ) + 2 * beta)) :
    (∫ x in ball x₀ r, |f x|) ≤
      (A * (volume : Measure (Space d)).real (ball (0 : Space d) 1)) ^ (1 / 2 : ℝ) *
        r ^ ((d : ℝ) + beta) := by
  refine finiteMeasure_l2_power_budget_to_l1 hr hA ENNReal.toReal_nonneg f hf ?_ ?_ hbudget
  · simpa only [Measure.restrict_apply_univ] using
      (measure_ball_lt_top : (volume : Measure (Space d)) (ball x₀ r) < ∞)
  · simpa only [measureReal_restrict_apply_univ, Real.rpow_natCast, Measure.real_def,
      Measure.restrict_apply_univ] using
      ball_volume_real_eq_radius_pow hd x₀ hr

end MathLeanDirichletHeatKernelBounds.Internal
