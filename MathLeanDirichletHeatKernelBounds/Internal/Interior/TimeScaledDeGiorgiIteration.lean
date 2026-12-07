/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.GeometricIteration

/-! A uniform time-fraction threshold for the scalar nonlinear iteration. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open Filter

/-- The small-data exponent is strictly larger than one when the recurrence
power is 1 + nu, with 0 < nu < 1. -/
theorem time_scaled_nonlinear_iteration_exponent_gt_one (nu : ℝ)
    (hnu : 0 < nu) (hnu1 : nu < 1) :
    1 < 1 / nu := by
  simpa [one_div] using (one_lt_inv₀ hnu).2 hnu1

/-- A scalar nonlinear recurrence with a delta inverse loss has a
small-data threshold proportional to delta^(1/nu), uniformly for
0 < delta ≤ 1. This is only a numerical iteration statement. -/
theorem time_scaled_nonlinear_small_data_recurrence
    (C B nu : ℝ) (hC : 0 < C) (hB : 1 < B)
    (hnu : 0 < nu) (_hnu1 : nu < 1) :
    ∃ c : ℝ, 0 < c ∧ c < 1 ∧
      ∀ (delta : ℝ), 0 < delta → delta ≤ 1 →
        ∀ (Y : ℕ → ℝ), (∀ n, 0 ≤ Y n) →
          Y 0 ≤ c * delta ^ (1 / nu) →
          (∀ n, Y (n + 1) ≤
            C * delta ^ (-1 : ℝ) * B ^ n * (Y n) ^ (1 + nu)) →
          (∀ n, Y n ≤ c * delta ^ (1 / nu) *
            (B ^ (-1 / nu)) ^ n) ∧
          Tendsto Y atTop (nhds 0) := by
  let r : ℝ := B ^ (-1 / nu)
  let c : ℝ := min (1 / 2) ((r / C) ^ (1 / nu))
  have hB0 : 0 < B := lt_trans zero_lt_one hB
  have hexp : -1 / nu < 0 :=
    div_neg_of_neg_of_pos (by norm_num) hnu
  have hrpos : 0 < r := Real.rpow_pos_of_pos hB0 _
  have hrlt : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg hB hexp
  have hrootPos : 0 < (r / C) ^ (1 / nu) :=
    Real.rpow_pos_of_pos (div_pos hrpos hC) _
  have hcpos : 0 < c := by
    dsimp [c]
    exact lt_min (by norm_num) hrootPos
  have hc1 : c < 1 := by
    dsimp [c]
    exact (min_le_left _ _).trans_lt (by norm_num : (1 / 2 : ℝ) < 1)
  have hrootPow : ((r / C) ^ (1 / nu)) ^ nu = r / C := by
    simpa [one_div] using
      (Real.rpow_inv_rpow (div_nonneg hrpos.le hC.le) (ne_of_gt hnu))
  have hcPow : c ^ nu ≤ r / C := by
    calc
      c ^ nu ≤ ((r / C) ^ (1 / nu)) ^ nu :=
        Real.rpow_le_rpow hcpos.le (min_le_right _ _) hnu.le
      _ = r / C := hrootPow
  have hsmallC : C * c ^ nu ≤ r := by
    calc
      C * c ^ nu ≤ C * (r / C) :=
        mul_le_mul_of_nonneg_left hcPow hC.le
      _ = r := by
        field_simp [hC.ne']
  have hrpow : r ^ nu = B⁻¹ := by
    dsimp [r]
    rw [← Real.rpow_mul hB0.le]
    have hexp' : (-1 / nu) * nu = -1 := by
      field_simp [ne_of_gt hnu]
    rw [hexp', Real.rpow_neg_one]
  have hratio : B * r ^ nu ≤ 1 := by
    rw [hrpow]
    exact le_of_eq (mul_inv_cancel₀ (ne_of_gt hB0))
  refine ⟨c, hcpos, hc1, ?_⟩
  intro delta hdelta _hdelta1 Y hY hY0 hstep
  let A : ℝ := C * delta ^ (-1 : ℝ)
  let t : ℝ := c * delta ^ (1 / nu)
  have hA : 0 < A := by
    dsimp [A]
    exact mul_pos hC (Real.rpow_pos_of_pos hdelta _)
  have ht : 0 < t := by
    dsimp [t]
    exact mul_pos hcpos (Real.rpow_pos_of_pos hdelta _)
  have hdeltaPow : (delta ^ (1 / nu)) ^ nu = delta := by
    simpa [one_div] using
      (Real.rpow_inv_rpow hdelta.le (ne_of_gt hnu))
  have htpow : t ^ nu = c ^ nu * delta := by
    dsimp [t]
    rw [Real.mul_rpow hcpos.le (by positivity : 0 ≤ delta ^ (1 / nu)),
      hdeltaPow]
  have hsmall : A * t ^ nu ≤ r := by
    calc
      A * t ^ nu = C * c ^ nu := by
        dsimp [A]
        rw [Real.rpow_neg_one, htpow]
        field_simp [ne_of_gt hdelta]
      _ ≤ r := hsmallC
  have hstepA : ∀ n, Y (n + 1) ≤ A * B ^ n * (Y n) ^ (1 + nu) := by
    intro n
    simpa [A, Real.rpow_neg_one] using hstep n
  have hmajorant :=
    nonlinear_recurrence_majorant A B nu t r Y hA hB hnu ht hrpos
      hrlt hsmall hratio hY (by simpa [t] using hY0) hstepA
  have hmajorant' : ∀ n, Y n ≤ c * delta ^ (1 / nu) *
      (B ^ (-1 / nu)) ^ n := by
    intro n
    simpa [t, r] using hmajorant n
  have hEnvelope : Tendsto (fun n : ℕ => t * r ^ n) atTop (nhds 0) := by
    simpa using
      (tendsto_const_nhds.mul
        (tendsto_pow_atTop_nhds_zero_of_lt_one hrpos.le hrlt))
  have hYlim : Tendsto Y atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hEnvelope hY
      hmajorant
  exact ⟨hmajorant', hYlim⟩

end MathLeanDirichletHeatKernelBounds.Internal.Interior
