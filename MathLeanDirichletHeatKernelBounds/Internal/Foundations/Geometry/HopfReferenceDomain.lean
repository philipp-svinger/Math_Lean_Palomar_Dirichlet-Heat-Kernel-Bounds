/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.NormPowerDerivativeHolder
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.BoundaryDistance
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.PathConnected

/-! A fixed C¹,α inner domain for comparison with normalized boundary caps. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.DomainClosing

open Metric Set
open scoped InnerProductSpace ENNReal NNReal

/-- A bounded reference domain tangent to the inward half-space at zero. -/
def hopfReferenceDomain {d : ℕ} (α : ℝ) (ν : Space d) : Set (Space d) :=
  {x | ‖x‖ ^ (1 + α) < inner ℝ x ν}

theorem hopf_reference_domain_subset_unit_ball {d : ℕ} {α : ℝ}
    (hα : 0 < α) (ν : Space d) (hν : ‖ν‖ = 1) :
    hopfReferenceDomain α ν ⊆ ball (0 : Space d) 1 := by
  intro x hx
  apply mem_ball_zero_iff.mpr
  by_contra! hxNorm
  have hPos : 0 < ‖x‖ := zero_lt_one.trans_le hxNorm
  have hPow : ‖x‖ ≤ ‖x‖ ^ (1 + α) := by
    calc
      _ ≤ ‖x‖ * ‖x‖ ^ α := by
        simpa only [mul_one] using
          mul_le_mul_of_nonneg_left (Real.one_le_rpow hxNorm hα.le) hPos.le
      _ = _ := by rw [Real.rpow_add hPos, Real.rpow_one]
  have hi := real_inner_le_norm x ν
  rw [hν, mul_one] at hi
  exact (not_lt_of_ge (hi.trans hPow)) hx

private theorem reference_domain_half_normal {d : ℕ} {α : ℝ}
    (hα : 0 < α) (ν : Space d) (hν : ‖ν‖ = 1) :
    (1 / 2 : ℝ) • ν ∈ hopfReferenceDomain α ν := by
  change ‖(1 / 2 : ℝ) • ν‖ ^ (1 + α) < inner ℝ ((1 / 2 : ℝ) • ν) ν
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), hν, mul_one,
    real_inner_smul_left, real_inner_self_eq_norm_sq, hν, one_pow, mul_one]
  exact Real.rpow_lt_self_of_lt_one (by norm_num) (by norm_num)
    (by linarith only [hα] : 1 < 1 + α)

/-- The fixed model has the exact C¹,α defining-function regularity and lies
in the unit ball. Its boundary gradient is nonzero also at the origin. -/
theorem hopf_reference_domain_isC1Alpha
    {d : ℕ} {α : ℝ} (hα : 0 < α) (hα₁ : α ≤ 1)
    (ν : Space d) (hν : ‖ν‖ = 1) :
    IsC1AlphaDomain α (hopfReferenceDomain α ν) ∧
      hopfReferenceDomain α ν ⊆ ball (0 : Space d) 1 := by
  let D := hopfReferenceDomain α ν
  let p := 1 + α
  let f : Space d → ℝ := fun x => ‖x‖ ^ p
  let ρ : Space d → ℝ := fun x => f x - inner ℝ x ν
  let L : Space d →L[ℝ] ℝ := innerSL ℝ ν
  have hp : 1 < p := by dsimp only [p]; linarith only [hα]
  have hf : ContDiff ℝ 1 f := contDiff_norm_rpow hp
  have hL (x : Space d) : L x = inner ℝ x ν := by
    simp only [L, innerSL_apply_apply, real_inner_comm]
  have hLf : (⇑L : Space d → ℝ) = fun x => inner ℝ x ν := funext hL
  have hLinear (x : Space d) : HasFDerivAt (fun x => inner ℝ x ν) L x :=
    hLf ▸ L.hasFDerivAt
  have hLC : ContDiff ℝ 1 (fun x : Space d => inner ℝ x ν) := hLf ▸ L.contDiff
  have hρ : ContDiff ℝ 1 ρ := hf.sub hLC
  have hSide (y : Space d) : y ∈ D ↔ ρ y < 0 := (sub_neg).symm
  have hOpen : IsOpen D := by
    change IsOpen {x | f x < inner ℝ x ν}
    exact isOpen_lt hf.continuous hLC.continuous
  have hConv : Convex ℝ D := by
    intro x hx y hy a b ha hb hab
    have hNorm : ‖a • x + b • y‖ ≤ a * ‖x‖ + b * ‖y‖ := by
      simpa only [norm_smul, Real.norm_eq_abs, abs_of_nonneg ha, abs_of_nonneg hb]
        using norm_add_le (a • x) (b • y)
    have hF : f (a • x + b • y) ≤ a * f x + b * f y := by
      exact (Real.rpow_le_rpow (norm_nonneg _) hNorm (show 0 ≤ p by linarith only [hp])).trans
        ((convexOn_rpow hp.le).2 (norm_nonneg x) (norm_nonneg y) ha hb hab)
    have hPos : a * (inner ℝ x ν - f x) + b * (inner ℝ y ν - f y) > 0 := by
      have hx' : f x < inner ℝ x ν := hx
      have hy' : f y < inner ℝ y ν := hy
      by_cases h : 0 < a
      · exact add_pos_of_pos_of_nonneg (mul_pos h (sub_pos.mpr hx'))
          (mul_nonneg hb (sub_nonneg.mpr hy'.le))
      · have hb' : 0 < b := by linarith only [not_lt.mp h, hab]
        exact add_pos_of_nonneg_of_pos (mul_nonneg ha (sub_nonneg.mpr hx'.le))
          (mul_pos hb' (sub_pos.mpr hy'))
    change f (a • x + b • y) < inner ℝ (a • x + b • y) ν
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
    linarith only [hF, hPos]
  have hNonempty : D.Nonempty := ⟨_, reference_domain_half_normal hα ν hν⟩
  have hClosed : closure D ⊆ {x | ρ x ≤ 0} := closure_minimal
    (fun x hx => ((hSide x).mp hx).le) (isClosed_le hρ.continuous continuous_const)
  have hFderiv (x : Space d) :
      HasFDerivAt ρ ((p * ‖x‖ ^ (p - 2)) • innerSL ℝ x - L) x :=
    (hasFDerivAt_norm_rpow x hp).sub (hLinear x)
  have hDiff (x : Space d) :
      fderiv ℝ ρ x = fderiv ℝ f x - L := by
    rw [(hFderiv x).fderiv, fderiv_norm_rpow x hp]
  refine ⟨⟨hOpen, ⟨hNonempty, hConv.isPreconnected⟩, ?_⟩,
    hopf_reference_domain_subset_unit_ball hα ν hν⟩
  intro x hx
  have hxClosed : x ∈ closure D := frontier_subset_closure hx
  have hxNot : x ∉ D := (hOpen.frontier_eq ▸ hx).2
  have hρx : ρ x = 0 :=
    le_antisymm (hClosed hxClosed) (le_of_not_gt (fun hn => hxNot ((hSide x).mpr hn)))
  have hReg : fderiv ℝ ρ x ≠ 0 := by
    intro hZero
    by_cases hx₀ : x = 0
    · subst x
      have hd := (hFderiv (0 : Space d)).fderiv
      have hEval := congrArg (fun M : Space d →L[ℝ] ℝ => M ν) (hd.symm.trans hZero)
      simp only [map_zero, smul_zero, zero_sub, neg_apply,
        hL, real_inner_self_eq_norm_sq, hν, one_pow, zero_apply] at hEval
      linarith only [hEval]
    · have hNorm : 0 < ‖x‖ := norm_pos_iff.mpr hx₀
      have hLinearAt : L x = ‖x‖ ^ p := by
        rw [hL]
        exact (sub_eq_zero.mp hρx).symm
      have hEval := congrArg (fun M : Space d →L[ℝ] ℝ => M x) ((hFderiv x).fderiv.symm.trans hZero)
      have hr : ‖x‖ ^ (p - 2) * ‖x‖ ^ 2 = ‖x‖ ^ p := by
        rw [← Real.rpow_natCast ‖x‖ 2, ← Real.rpow_add hNorm]
        congr 1
        ring
      simp only [sub_apply, smul_apply,
        smul_eq_mul, innerSL_apply_apply, real_inner_self_eq_norm_sq, hLinearAt,
        zero_apply, mul_assoc, hr] at hEval
      have hPos := mul_pos hα (Real.rpow_pos_of_pos hNorm p)
      dsimp only [p] at hPos hEval
      nlinarith only [hEval, hPos]
  let C : ℝ≥0 := (2 * (1 + α)).toNNReal
  have hC : 0 ≤ 2 * (1 + α) := by positivity
  refine ⟨1, one_pos, ρ, hρ.contDiffOn, hρx, hReg, ⟨C, ?_⟩, fun y _ => hSide y⟩
  intro y _ z _
  rw [edist_dist, edist_dist, Real.coe_toNNReal _ hα.le,
    ENNReal.ofReal_rpow_of_nonneg dist_nonneg hα.le,
    ← ENNReal.ofReal_coe_nnreal, show (C : ℝ) = 2 * (1 + α) from Real.coe_toNNReal _ hC,
    ← ENNReal.ofReal_mul hC]
  apply ENNReal.ofReal_le_ofReal
  rw [dist_eq_norm, hDiff y, hDiff z, sub_sub_sub_cancel_right, dist_eq_norm]
  exact norm_fderiv_norm_rpow_sub_le hα hα₁ y z

end MathLeanDirichletHeatKernelBounds.Internal.DomainClosing

end
