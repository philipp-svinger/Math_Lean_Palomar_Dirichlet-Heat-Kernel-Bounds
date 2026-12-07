/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.InnerProductSpace.Dual
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.PositivePotentialOrder

/-! A positive, bounded L² evaluation has a nonnegative measurable density. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

open Filter MeasureTheory
open Variational
open scoped ENNReal InnerProductSpace

/-- Fréchet–Riesz on the real Hilbert space identifies the density of a
positive L² point evaluation. Applying the functional to the negative
part of its representing vector proves nonnegativity of the density. -/
theorem positive_l2_evaluation_density_exists
    {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (ev : Lp ℝ 2 μ →L[ℝ] ℝ)
    (hPos : ∀ f : Lp ℝ 2 μ, (∀ᵐ x ∂μ, 0 ≤ f x) → 0 ≤ ev f) :
    ∃ k : X → ℝ, Measurable k ∧ (∀ x, 0 ≤ k x) ∧
      ∃ hk : MemLp k 2 μ, ‖hk.toLp k‖ = ‖ev‖ ∧
      ∀ f : Lp ℝ 2 μ, Integrable (fun x => k x * f x) μ ∧
        ev f = ∫ x, k x * f x ∂μ := by
  let p := (InnerProductSpace.toDual ℝ (Lp ℝ 2 μ)).symm ev
  have hInner (f : Lp ℝ 2 μ) : ⟪p, f⟫_ℝ = ev f :=
    InnerProductSpace.toDual_symm_apply
  let w := positivePartL2 (-p)
  have hw : ∀ᵐ x ∂μ, w x = max (-(p x)) 0 := by
    filter_upwards [positivePartL2_ae (-p), Lp.coeFn_neg p] with x hx hx'
    change w x = max ((-p) x) 0 at hx
    rw [hx, hx', Pi.neg_apply]
  have hwPos : ∀ᵐ x ∂μ, 0 ≤ w x := hw.mono fun x hx => hx.symm ▸ le_max_right _ _
  have hNeg : ⟪p, w⟫_ℝ = -⟪w, w⟫_ℝ := by
    rw [L2.inner_def, L2.inner_def, ← integral_neg]
    apply integral_congr_ae
    filter_upwards [hw] with x hx
    rw [Real.inner_apply, Real.inner_apply, hx]
    by_cases hp : 0 ≤ p x
    · simp only [max_eq_right (neg_nonpos.mpr hp), mul_zero, neg_zero]
    · rw [max_eq_left (neg_nonneg.mpr (le_of_not_ge hp))]
      ring
  have hpPos : ∀ᵐ x ∂μ, 0 ≤ p x := by
    have hv : 0 ≤ -(‖w‖ ^ 2) := by
      have h := hPos w hwPos
      rw [← hInner, hNeg, real_inner_self_eq_norm_sq] at h
      exact h
    have hv' : positivePartPotential (-p) ≤ 0 := by
      dsimp only [positivePartPotential]
      change (1 / 2 : ℝ) * ‖w‖ ^ 2 ≤ 0
      exact mul_nonpos_of_nonneg_of_nonpos (by norm_num) (neg_nonneg.mp hv)
    have h := (positivePartPotential_le_zero_iff (-p)).mp hv'
    filter_upwards [h, Lp.coeFn_neg p] with x hx hy
    change (-p) x ≤ 0 at hx
    rwa [hy, Pi.neg_apply, neg_nonpos] at hx
  have hpM := Lp.aestronglyMeasurable p
  let k : X → ℝ := fun x => max (hpM.mk p x) 0
  have hkM : Measurable k := hpM.measurable_mk.max measurable_const
  have hpk : (p : X → ℝ) =ᵐ[μ] k := by
    filter_upwards [hpM.ae_eq_mk, hpPos] with x hx hx'
    change p x = max (hpM.mk p x) 0
    rw [← hx, max_eq_left hx']
  let hk : MemLp k 2 μ := MemLp.ae_eq hpk (Lp.memLp p)
  have hkLP : hk.toLp k = p := Lp.ext (hk.coeFn_toLp.trans hpk.symm)
  refine ⟨k, hkM, fun _ => le_max_right _ _, hk, ?_, ?_⟩
  · rw [hkLP]
    exact (InnerProductSpace.toDual ℝ (Lp ℝ 2 μ)).symm.norm_map ev
  · intro f
    have hAE : (fun x => ⟪p x, f x⟫_ℝ) =ᵐ[μ] (fun x => k x * f x) := by
      filter_upwards [hpk] with x hx
      rw [Real.inner_apply, hx, mul_comm]
    exact ⟨(L2.integrable_inner p f).congr hAE,
      (hInner f).symm.trans ((L2.inner_def p f).trans (integral_congr_ae hAE))⟩

end MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

end
