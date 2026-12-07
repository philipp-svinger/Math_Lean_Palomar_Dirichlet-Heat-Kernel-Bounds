/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A bounded globally Lipschitz signed-power test gradient.

Byun2023-main.tex:1268--1314 uses `g(x) = |x|^(p-1)*x` and
`G(x) = |x|^(p+1)/(p+1)`, with `p ≥ 2`, on actual finite differences.
Projection to `[-M,M]` gives a globally bounded Lipschitz gradient, and its
oriented-integral primitive agrees with `G` on that entire interval.

These are scalar analytic facts. No weak equation, finite-difference balance,
coercivity estimate, or higher regularity conclusion is asserted here.
-/

public section
noncomputable section

open Set MeasureTheory
open scoped Topology Interval NNReal

namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

private theorem hasDerivAt_signed_power_of_ne {p x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun y : ℝ => |y| ^ (p - 1) * y)
      (p * |x| ^ (p - 1)) x := by
  have hshift : |x| ^ (p - 1 - 1) * |x| = |x| ^ (p - 1) := by
    simpa only [sub_add_cancel] using
      (Real.rpow_add_one (abs_ne_zero.mpr hx) (p - 1 - 1)).symm
  rcases lt_or_gt_of_ne hx with hxneg | hxpos
  · have hd := ((hasDerivAt_abs_neg hxneg).rpow_const
        (p := p - 1) (Or.inl (abs_ne_zero.mpr hx))).mul (hasDerivAt_id x)
    have hvalue :
        (-1 * (p - 1) * |x| ^ (p - 1 - 1)) * x + |x| ^ (p - 1) * 1 =
          p * |x| ^ (p - 1) := by
      calc
        _ = (p - 1) * (|x| ^ (p - 1 - 1) * |x|) + |x| ^ (p - 1) := by
          rw [abs_of_neg hxneg]
          ring
        _ = p * |x| ^ (p - 1) := by rw [hshift]; ring
    simpa only [Pi.mul_def, id_eq, hvalue] using hd
  · have hd := ((hasDerivAt_abs_pos hxpos).rpow_const
        (p := p - 1) (Or.inl (abs_ne_zero.mpr hx))).mul (hasDerivAt_id x)
    have hvalue :
        (1 * (p - 1) * |x| ^ (p - 1 - 1)) * x + |x| ^ (p - 1) * 1 =
          p * |x| ^ (p - 1) := by
      calc
        _ = (p - 1) * (|x| ^ (p - 1 - 1) * |x|) + |x| ^ (p - 1) := by
          rw [abs_of_pos hxpos]
          ring
        _ = p * |x| ^ (p - 1) := by rw [hshift]; ring
    simpa only [Pi.mul_def, id_eq, hvalue] using hd

/-- The signed power has its expected derivative on all real inputs,
including zero and the endpoint exponent `p = 2`. -/
theorem hasDerivAt_signed_power {p : ℝ} (hp : 2 ≤ p) (x : ℝ) :
    HasDerivAt (fun y : ℝ => |y| ^ (p - 1) * y)
      (p * |x| ^ (p - 1)) x := by
  have hpow : Continuous (fun y : ℝ => |y| ^ (p - 1)) :=
    continuous_abs.rpow_const (fun _ => Or.inr (by linarith only [hp]))
  exact hasDerivAt_of_hasDerivAt_of_ne' (x := 0)
    (fun y hy => hasDerivAt_signed_power_of_ne (p := p) hy)
    (hpow.mul continuous_id).continuousAt
    (continuous_const.mul hpow).continuousAt x

/-- A data-only Lipschitz constant on the true symmetric bounded interval. -/
theorem signed_power_lipschitzOn_Icc {p M : ℝ} (hp : 2 ≤ p) (hM : 0 < M) :
    LipschitzOnWith (Real.toNNReal (p * M ^ (p - 1)))
      (fun x : ℝ => |x| ^ (p - 1) * x) (Icc (-M) M) := by
  have hp0 : 0 ≤ p := by linarith only [hp]
  have hp1 : 0 ≤ p - 1 := by linarith only [hp]
  have hC : 0 ≤ p * M ^ (p - 1) :=
    mul_nonneg hp0 (Real.rpow_nonneg hM.le _)
  refine (convex_Icc (-M) M).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
    (f' := fun x : ℝ => p * |x| ^ (p - 1)) ?_ ?_
  · intro x _
    exact (hasDerivAt_signed_power hp x).hasDerivWithinAt
  · intro x hx
    have hxM : |x| ≤ M := abs_le.mpr hx
    have hpow := Real.rpow_le_rpow (abs_nonneg x) hxM hp1
    have hnorm : ‖p * |x| ^ (p - 1)‖ ≤ p * M ^ (p - 1) := by
      rw [Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg hp0 (Real.rpow_nonneg (abs_nonneg x) _))]
      exact mul_le_mul_of_nonneg_left hpow hp0
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hC, coe_nnNorm]
    exact hnorm

/-- The source primitive differentiates to the signed gradient everywhere. -/
theorem hasDerivAt_signed_power_potential {p : ℝ} (hp : 2 ≤ p) (x : ℝ) :
    HasDerivAt (fun y : ℝ => |y| ^ (p + 1) / (p + 1))
      (|x| ^ (p - 1) * x) x := by
  have hp1 : p + 1 ≠ 0 := by linarith only [hp]
  have hd := (hasDerivAt_abs_rpow x (by linarith only [hp] : 1 < p + 1)).div_const
    (p + 1)
  have hvalue : ((p + 1) * |x| ^ (p + 1 - 2) * x) / (p + 1) =
      |x| ^ (p - 1) * x := by
    rw [show p + 1 - 2 = p - 1 by ring, mul_assoc, mul_div_cancel_left₀ _ hp1]
  simpa only [hvalue] using hd

/-- Explicit bounded signed-power test data. Both functions are characterized
on all of `ℝ`: the gradient is the literal projection formula, and the
potential is its oriented-integral primitive. The constants depend only on
`p,M` and precede every input. The two source formulas hold for every
`|x| ≤ M`, including both endpoints. -/
theorem signed_clipped_power_potential_exists {p M : ℝ}
    (hp : 2 ≤ p) (hM : 0 < M) :
    ∃ (Φ g : ℝ → ℝ) (L B : ℝ≥0),
      (∀ x, g x =
        |(projIcc (-M) M (le_trans (neg_nonpos.mpr hM.le) hM.le) x : ℝ)| ^ (p - 1) *
          (projIcc (-M) M (le_trans (neg_nonpos.mpr hM.le) hM.le) x : ℝ)) ∧
      (∀ x, Φ x = ∫ t in (0 : ℝ)..x, g t) ∧
      L = Real.toNNReal (p * M ^ (p - 1)) ∧
      B = Real.toNNReal (M ^ p) ∧
      (∀ x, HasDerivAt Φ (g x) x) ∧
      LipschitzWith L g ∧
      (∀ x, ‖g x‖ ≤ (B : ℝ)) ∧
      Φ 0 = 0 ∧
      (∀ x, |x| ≤ M →
        g x = |x| ^ (p - 1) * x ∧ Φ x = |x| ^ (p + 1) / (p + 1)) := by
  have hinterval : -M ≤ M := le_trans (neg_nonpos.mpr hM.le) hM.le
  let c : ℝ → ℝ := fun x => (projIcc (-M) M hinterval x : ℝ)
  let g : ℝ → ℝ := fun x => |c x| ^ (p - 1) * c x
  let Φ : ℝ → ℝ := fun x => ∫ t in (0 : ℝ)..x, g t
  let L : ℝ≥0 := Real.toNNReal (p * M ^ (p - 1))
  let B : ℝ≥0 := Real.toNNReal (M ^ p)
  have hp0 : 0 ≤ p := by linarith only [hp]
  have hpne : p ≠ 0 := by linarith only [hp]
  have hB : 0 ≤ M ^ p := Real.rpow_nonneg hM.le p
  have hc_mem : ∀ x, c x ∈ Icc (-M) M :=
    fun x => (projIcc (-M) M hinterval x).property
  have hc_eq : ∀ x, |x| ≤ M → c x = x := by
    intro x hx
    exact congrArg (fun z : Icc (-M) M => (z : ℝ))
      (projIcc_of_mem hinterval (abs_le.mp hx))
  have hcLip : LipschitzWith 1 c := by
    simpa only [c, coe_projIcc, id_eq] using
      ((LipschitzWith.id.const_min M).const_max (-M))
  have hbase := signed_power_lipschitzOn_Icc hp hM
  have hgLip : LipschitzWith L g := by
    refine lipschitzWith_iff_dist_le_mul.mpr fun x y => ?_
    have hcDist : dist (c x) (c y) ≤ dist x y := by
      simpa only [NNReal.coe_one, one_mul] using hcLip.dist_le_mul x y
    calc
      dist (g x) (g y) ≤ (L : ℝ) * dist (c x) (c y) :=
        hbase.dist_le_mul (c x) (hc_mem x) (c y) (hc_mem y)
      _ ≤ (L : ℝ) * dist x y :=
        mul_le_mul_of_nonneg_left hcDist L.coe_nonneg
  have hgcont : Continuous g := hgLip.continuous
  have hgBound : ∀ x, ‖g x‖ ≤ (B : ℝ) := by
    intro x
    change ‖|c x| ^ (p - 1) * c x‖ ≤ (Real.toNNReal (M ^ p) : ℝ)
    rw [Real.coe_toNNReal _ hB]
    calc
      ‖|c x| ^ (p - 1) * c x‖ = |c x| ^ p := by
        rw [Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (Real.rpow_nonneg (abs_nonneg (c x)) _)]
        simpa only [Real.rpow_one] using
          (Real.rpow_of_add_eq (abs_nonneg (c x)) hpne (sub_add_cancel p 1)).symm
      _ ≤ M ^ p := Real.rpow_le_rpow (abs_nonneg (c x))
        (abs_le.mpr (hc_mem x)) hp0
  have hΦderiv : ∀ x, HasDerivAt Φ (g x) x := by
    intro x
    exact intervalIntegral.integral_hasDerivAt_right (hgcont.intervalIntegrable 0 x)
      hgcont.aestronglyMeasurable.stronglyMeasurableAtFilter hgcont.continuousAt
  have hsource : ∀ x, |x| ≤ M →
      g x = |x| ^ (p - 1) * x ∧ Φ x = |x| ^ (p + 1) / (p + 1) := by
    intro x hx
    have hgx : g x = |x| ^ (p - 1) * x := by
      change |c x| ^ (p - 1) * c x = |x| ^ (p - 1) * x
      rw [hc_eq x hx]
    refine ⟨hgx, ?_⟩
    have hsub : uIcc (0 : ℝ) x ⊆ Icc (-M) M :=
      uIcc_subset_Icc ⟨neg_nonpos.mpr hM.le, hM.le⟩ (abs_le.mp hx)
    have hderiv : ∀ t ∈ uIcc (0 : ℝ) x,
        HasDerivAt (fun y : ℝ => |y| ^ (p + 1) / (p + 1)) (g t) t := by
      intro t ht
      have hct : c t = t := hc_eq t (abs_le.mpr (hsub ht))
      simpa only [g, hct] using hasDerivAt_signed_power_potential hp t
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (hgcont.intervalIntegrable 0 x)
    change (∫ t in (0 : ℝ)..x, g t) = |x| ^ (p + 1) / (p + 1)
    calc
      _ = |x| ^ (p + 1) / (p + 1) - |(0 : ℝ)| ^ (p + 1) / (p + 1) := hFTC
      _ = |x| ^ (p + 1) / (p + 1) := by
        simp only [abs_zero, Real.zero_rpow (by linarith only [hp] : p + 1 ≠ 0),
          zero_div, sub_zero]
  exact ⟨Φ, g, L, B, (fun _ => rfl), (fun _ => rfl), rfl, rfl,
    hΦderiv, hgLip, hgBound, intervalIntegral.integral_same, hsource⟩

end MathLeanDirichletHeatKernelBounds.Internal.Interior

end
