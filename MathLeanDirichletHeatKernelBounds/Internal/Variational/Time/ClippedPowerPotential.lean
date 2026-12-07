/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Topology.MetricSpace.Lipschitz

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Algebra.Order.Group.Pointwise.Interval
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A bounded globally Lipschitz regularization of the small-power scalar gradient.

The construction uses the literal positive-part clipping and defines its primitive by an oriented
interval integral. It proves scalar facts only; it supplies no weak-solution test or PDE estimate.
-/

@[expose] public section

noncomputable section

open Set MeasureTheory
open scoped Topology ContDiff Interval

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

/-- The clipped power gradient, with its parameters in the real carrier. -/
def clippedPowerGradient (ε θ r : ℝ) : ℝ := (ε + max r 0) ^ (θ - 1)

/-- The oriented-integral primitive of `clippedPowerGradient`, defined on all of `ℝ`. -/
def clippedPowerPotential (ε θ r : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..r, clippedPowerGradient ε θ x

theorem clippedPowerGradient_nonneg_le {ε θ r : ℝ} (hε : 0 < ε) (hθ : θ < 1) :
    0 ≤ clippedPowerGradient ε θ r ∧ clippedPowerGradient ε θ r ≤ ε ^ (θ - 1) := by
  have hbase : 0 < ε + max r 0 :=
    hε.trans_le (le_add_of_nonneg_right (le_max_right r 0))
  constructor
  · exact (Real.rpow_pos_of_pos hbase _).le
  · exact Real.rpow_le_rpow_of_nonpos hε
      (le_add_of_nonneg_right (le_max_right r 0)) (sub_nonpos.mpr hθ.le)

@[simp] theorem clippedPowerGradient_zero (ε θ : ℝ) :
    clippedPowerGradient ε θ 0 = ε ^ (θ - 1) := by
  simp [clippedPowerGradient]

/-- The derivative bound is positive for positive regularization and `θ < 1`. -/
theorem clippedPowerLipschitzConstant_pos {ε θ : ℝ} (hε : 0 < ε) (hθ : θ < 1) :
    0 < (1 - θ) * ε ^ (θ - 2) :=
  mul_pos (sub_pos.mpr hθ) (Real.rpow_pos_of_pos hε _)

private theorem clippedPowerGradient_abs_sub_le {ε θ a b : ℝ}
    (hε : 0 < ε) (hθ : θ < 1) :
    |clippedPowerGradient ε θ a - clippedPowerGradient ε θ b| ≤
      ((1 - θ) * ε ^ (θ - 2)) * |a - b| := by
  let C : ℝ := (1 - θ) * ε ^ (θ - 2)
  have hC : 0 < C := clippedPowerLipschitzConstant_pos hε hθ
  have hbase : LipschitzOnWith (Real.toNNReal C)
      (fun z : ℝ => (ε + z) ^ (θ - 1)) (Ici 0) := by
    refine (convex_Ici (0 : ℝ)).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
      (f' := fun z => (θ - 1) * (ε + z) ^ (θ - 2)) ?_ ?_
    · intro z hz
      have hz0 : 0 ≤ z := hz
      have hεz : 0 < ε + z := add_pos_of_pos_of_nonneg hε hz0
      have hd := ((hasDerivAt_id z).const_add ε).rpow_const
        (p := θ - 1) (Or.inl (ne_of_gt hεz))
      simpa only [id_eq, one_mul, sub_sub, one_add_one_eq_two] using hd.hasDerivWithinAt
    · intro z hz
      have hz0 : 0 ≤ z := hz
      have hεz : 0 < ε + z := add_pos_of_pos_of_nonneg hε hz0
      have hp : (ε + z) ^ (θ - 2) ≤ ε ^ (θ - 2) :=
        Real.rpow_le_rpow_of_nonpos hε (le_add_of_nonneg_right hz0)
          (sub_nonpos.mpr (by linarith))
      have hnorm : ‖(θ - 1) * (ε + z) ^ (θ - 2)‖ ≤ C := by
        calc
          _ = (1 - θ) * (ε + z) ^ (θ - 2) := by
            rw [Real.norm_eq_abs, abs_mul, abs_of_neg (by linarith : θ - 1 < 0),
              abs_of_pos (Real.rpow_pos_of_pos hεz _)]
            ring
          _ ≤ (1 - θ) * ε ^ (θ - 2) :=
            mul_le_mul_of_nonneg_left hp (sub_nonneg.mpr hθ.le)
          _ = C := rfl
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal C hC.le, coe_nnNorm]
      exact hnorm
  have hbaseBound :
      |(ε + max a 0) ^ (θ - 1) - (ε + max b 0) ^ (θ - 1)| ≤
        C * |max a 0 - max b 0| := by
    have h := hbase.dist_le_mul (max a 0) (le_max_right a 0)
      (max b 0) (le_max_right b 0)
    simpa only [Real.dist_eq, Real.coe_toNNReal C hC.le] using h
  have hmax : |max a 0 - max b 0| ≤ |a - b| := by
    have h := (LipschitzWith.id.max_const (0 : ℝ)).dist_le_mul a b
    simpa only [id_eq, Real.dist_eq, NNReal.coe_one, one_mul] using h
  change |(ε + max a 0) ^ (θ - 1) - (ε + max b 0) ^ (θ - 1)| ≤
    C * |a - b|
  calc
    _ ≤ C * |max a 0 - max b 0| := hbaseBound
    _ ≤ C * |a - b| := mul_le_mul_of_nonneg_left hmax hC.le

theorem clippedPowerGradient_lipschitz {ε θ : ℝ} (hε : 0 < ε) (hθ : θ < 1) :
    LipschitzWith (Real.toNNReal ((1 - θ) * ε ^ (θ - 2)))
      (clippedPowerGradient ε θ) := by
  have hC := clippedPowerLipschitzConstant_pos hε hθ
  refine lipschitzWith_iff_dist_le_mul.mpr fun a b => ?_
  rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ hC.le]
  exact clippedPowerGradient_abs_sub_le hε hθ

theorem clippedPowerGradient_continuous {ε θ : ℝ} (hε : 0 < ε) (hθ : θ < 1) :
    Continuous (clippedPowerGradient ε θ) :=
  (clippedPowerGradient_lipschitz hε hθ).continuous

@[simp] theorem clippedPowerPotential_zero (ε θ : ℝ) :
    clippedPowerPotential ε θ 0 = 0 := by
  exact intervalIntegral.integral_same

theorem hasDerivAt_clippedPowerPotential {ε θ r : ℝ}
    (hε : 0 < ε) (hθ : θ < 1) :
    HasDerivAt (clippedPowerPotential ε θ) (clippedPowerGradient ε θ r) r := by
  have hc := clippedPowerGradient_continuous hε hθ
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 r)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

theorem deriv_clippedPowerPotential {ε θ : ℝ} (hε : 0 < ε) (hθ : θ < 1) :
    deriv (clippedPowerPotential ε θ) = clippedPowerGradient ε θ := by
  funext r
  exact (hasDerivAt_clippedPowerPotential hε hθ).deriv

theorem contDiff_clippedPowerPotential {ε θ : ℝ} (hε : 0 < ε) (hθ : θ < 1) :
    ContDiff ℝ 1 (clippedPowerPotential ε θ) := by
  refine contDiff_one_iff_deriv.mpr ⟨?_, ?_⟩
  · exact fun r => (hasDerivAt_clippedPowerPotential hε hθ).differentiableAt
  · rw [deriv_clippedPowerPotential hε hθ]
    exact clippedPowerGradient_continuous hε hθ

/-- On the nonnegative half-line, the primitive has its expected power formula when `θ ≠ 0`. -/
theorem clippedPowerPotential_eq_rpow_sub_div {ε θ r : ℝ}
    (hε : 0 < ε) (hθ : θ < 1) (hθ0 : θ ≠ 0) (hr : 0 ≤ r) :
    clippedPowerPotential ε θ r = ((ε + r) ^ θ - ε ^ θ) / θ := by
  let F : ℝ → ℝ := fun y => (ε + y) ^ θ / θ
  have hderiv : ∀ x ∈ uIcc (0 : ℝ) r,
      HasDerivAt F (clippedPowerGradient ε θ x) x := by
    intro x hx
    have hx' : x ∈ Icc (0 : ℝ) r := by
      simpa only [uIcc_of_le hr] using hx
    have hx0 : 0 ≤ x := hx'.1
    have hεx : 0 < ε + x := add_pos_of_pos_of_nonneg hε hx0
    have hpow := ((hasDerivAt_id x).const_add ε).rpow_const
      (p := θ) (Or.inl (ne_of_gt hεx))
    have hF : HasDerivAt F ((ε + x) ^ (θ - 1)) x := by
      convert hpow.div_const θ using 1
      · rfl
      · dsimp [F]
        field_simp [hθ0]
    simpa only [F, clippedPowerGradient, max_eq_left hx0] using hF
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((clippedPowerGradient_continuous hε hθ).intervalIntegrable 0 r)
  calc
    clippedPowerPotential ε θ r = ∫ x in (0 : ℝ)..r, clippedPowerGradient ε θ x := rfl
    _ = F r - F 0 := hFTC
    _ = ((ε + r) ^ θ - ε ^ θ) / θ := by
      dsimp [F]
      field_simp [hθ0]
      ring_nf

end MathLeanDirichletHeatKernelBounds.Internal.Variational

end
