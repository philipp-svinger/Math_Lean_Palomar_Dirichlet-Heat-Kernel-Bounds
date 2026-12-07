/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Interior.CoupledIteration
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.GeometricIteration
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Order.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Explicit polynomial dependence of the coupled iteration's smallness on
its recurrence coefficient. This is numerical infrastructure: an application
to a PDE must separately derive its actual recurrences and initial bounds. -/

@[expose] public section
noncomputable section
namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open Filter
open MathLeanDirichletHeatKernelBounds.Internal
open scoped Topology

/-- The explicit threshold is a constant depending on `B`, `δ`, `κ`, times
`M ^ (-(1 + κ) / min δ κ)`. Below it, the combined mass has a geometric
majorant, and both nonnegative components tend to zero. -/
theorem coupled_quantitative_small_data_recurrence (M B δ κ : ℝ)
    (hM : 1 ≤ M) (hB : 1 < B) (hδ : 0 < δ) (hκ : 0 < κ) :
    let p : ℝ := 1 + κ
    let σ : ℝ := min δ κ
    let beta : ℝ := B ^ p
    let t0 : ℝ := min 1 (nonlinearSmallnessThreshold 2 beta σ)
    let threshold : ℝ := t0 * M ^ (-p / σ)
    0 < t0 ∧ 0 < threshold ∧ threshold ≤ 1 ∧
      ∀ Y Z : ℕ → ℝ,
      (∀ n, 0 ≤ Y n) → (∀ n, 0 ≤ Z n) →
      Y 0 + Z 0 ^ p ≤ threshold →
      (∀ n, Y (n + 1) ≤ M * B ^ n *
        (Y n ^ (1 + δ) + Z n ^ p * Y n ^ δ)) →
      (∀ n, Z (n + 1) ≤ M * B ^ n * (Y n + Z n ^ p)) →
      (∀ n, Y n + Z n ^ p ≤ threshold * (beta ^ (-1 / σ)) ^ n) ∧
        Tendsto Y atTop (nhds 0) ∧ Tendsto Z atTop (nhds 0) := by
  intro p σ beta t0 threshold
  have hp : 1 < p := by dsimp [p]; linarith only [hκ]
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hσ : 0 < σ := lt_min hδ hκ
  have hM0 : 0 < M := zero_lt_one.trans_le hM
  have hbeta1 : 1 < beta := Real.one_lt_rpow hB hp0
  have hbeta0 : 0 < beta := zero_lt_one.trans hbeta1
  let q : ℝ := beta ^ (-1 / σ)
  let T0 : ℝ := nonlinearSmallnessThreshold 2 beta σ
  let C : ℝ := 2 * M ^ p
  have hq0 : 0 < q := Real.rpow_pos_of_pos hbeta0 _
  have hq1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg hbeta1
    (div_neg_of_neg_of_pos (by norm_num) hσ)
  have hT0 : 0 < T0 := nonlinearSmallnessThreshold_pos 2 beta σ
    (by norm_num) hbeta1 hσ
  have ht0 : 0 < t0 := lt_min zero_lt_one hT0
  have ht0one : t0 ≤ 1 := min_le_left _ _
  have ht0T : t0 ≤ T0 := min_le_right _ _
  have hscale : 0 < M ^ (-p / σ) := Real.rpow_pos_of_pos hM0 _
  have hscaleOne : M ^ (-p / σ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hM
      (div_neg_of_neg_of_pos (by linarith only [hp0] : -p < 0) hσ).le
  have ht : 0 < threshold := mul_pos ht0 hscale
  have htone : threshold ≤ 1 := by
    calc
      threshold = t0 * M ^ (-p / σ) := rfl
      _ ≤ t0 * 1 := mul_le_mul_of_nonneg_left hscaleOne ht0.le
      _ ≤ 1 := by simpa only [mul_one] using ht0one
  have hC0 : 0 < C := mul_pos zero_lt_two (Real.rpow_pos_of_pos hM0 _)
  have hMpower : M ≤ M ^ p := by
    calc
      M = M ^ (1 : ℝ) := (Real.rpow_one M).symm
      _ ≤ M ^ p := Real.rpow_le_rpow_of_exponent_le hM hp.le
  have hcoefficient : M + M ^ p ≤ C := by
    dsimp [C]
    linarith only [hMpower]
  have hqpower : q ^ σ = beta⁻¹ := by
    dsimp [q]
    rw [← Real.rpow_mul hbeta0.le]
    rw [show (-1 / σ) * σ = -1 from div_mul_cancel₀ (-1) hσ.ne']
    rw [Real.rpow_neg_one]
  have hratio : beta * q ^ σ ≤ 1 := by
    rw [hqpower]
    exact (mul_inv_cancel₀ hbeta0.ne').le
  have hTpower : T0 ^ σ = q / 2 := by
    change (((q / 2) ^ (1 / σ)) ^ σ) = q / 2
    simpa only [one_div] using
      Real.rpow_inv_rpow (div_nonneg hq0.le (by norm_num)) hσ.ne'
  have hsmall0 : 2 * t0 ^ σ ≤ q := by
    calc
      2 * t0 ^ σ ≤ 2 * T0 ^ σ :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ht0.le ht0T hσ.le) (by norm_num)
      _ = q := by rw [hTpower]; ring
  have hscalePower : (M ^ (-p / σ)) ^ σ = M ^ (-p) := by
    rw [← Real.rpow_mul hM0.le]
    congr 1
    exact div_mul_cancel₀ (-p) hσ.ne'
  have hcancel : M ^ p * M ^ (-p) = 1 := by
    rw [← Real.rpow_add hM0, add_neg_cancel, Real.rpow_zero]
  have hsmall : C * threshold ^ σ ≤ q := by
    change (2 * M ^ p) * (t0 * M ^ (-p / σ)) ^ σ ≤ q
    rw [Real.mul_rpow ht0.le hscale.le, hscalePower]
    calc
      (2 * M ^ p) * (t0 ^ σ * M ^ (-p)) =
          (2 * t0 ^ σ) * (M ^ p * M ^ (-p)) := by ring
      _ = 2 * t0 ^ σ := by rw [hcancel, mul_one]
      _ ≤ q := hsmall0
  refine ⟨ht0, ht, htone, ?_⟩
  intro Y Z hY hZ hInit hYstep hZstep
  let W : ℕ → ℝ := fun n => Y n + Z n ^ p
  have hW0 (n : ℕ) : 0 ≤ W n := add_nonneg (hY n) (Real.rpow_nonneg (hZ n) p)
  have hWinit : W 0 ≤ threshold := hInit
  have hStepW : ∀ n, W n ≤ 1 → W (n + 1) ≤ C * beta ^ n * W n ^ (1 + σ) := by
    intro n hn
    have hlocal := coupled_recurrence_step_bound M B δ κ n
      (Y n) (Z n) (Y (n + 1)) (Z (n + 1)) hM0 hB.le hδ hκ
      (hY n) (hZ n) (hY (n + 1)) (hZ (n + 1)) hn (hYstep n) (hZstep n)
    have hlocal' : W (n + 1) ≤ (M + M ^ p) * beta ^ n * W n ^ (1 + σ) := by
      simpa only [W, p, σ, beta] using hlocal
    exact hlocal'.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hcoefficient (pow_nonneg hbeta0.le n))
      (Real.rpow_nonneg (hW0 n) _))
  have hWmajorant : ∀ n, W n ≤ threshold * q ^ n := by
    intro n
    induction n with
    | zero => simpa only [pow_zero, mul_one] using hWinit
    | succ n ih =>
        have hqn : 0 ≤ q ^ n := pow_nonneg hq0.le _
        have hqle : q ^ n ≤ 1 := pow_le_one₀ hq0.le hq1.le
        have hEnvelopeLe : threshold * q ^ n ≤ 1 := by
          calc
            threshold * q ^ n ≤ threshold * 1 := mul_le_mul_of_nonneg_left hqle ht.le
            _ ≤ 1 := by simpa only [mul_one] using htone
        have hWstep := hStepW n (ih.trans hEnvelopeLe)
        have hpower : W n ^ (1 + σ) ≤ (threshold * q ^ n) ^ (1 + σ) :=
          Real.rpow_le_rpow (hW0 n) ih (by positivity)
        have hsplitPower : (threshold * q ^ n) ^ σ = threshold ^ σ * (q ^ σ) ^ n := by
          rw [Real.mul_rpow ht.le hqn]
          congr 1
          calc
            (q ^ n) ^ σ = q ^ ((n : ℝ) * σ) := by
              rw [← Real.rpow_natCast, Real.rpow_mul hq0.le]
            _ = q ^ (σ * (n : ℝ)) := by rw [mul_comm]
            _ = (q ^ σ) ^ n := by rw [Real.rpow_mul hq0.le, Real.rpow_natCast]
        have hsplit : (threshold * q ^ n) ^ (1 + σ) =
            (threshold * q ^ n) * (threshold ^ σ * (q ^ σ) ^ n) := by
          rw [Real.rpow_add_of_nonneg (mul_nonneg ht.le hqn) zero_le_one hσ.le,
            Real.rpow_one, hsplitPower]
        have hratioN : beta ^ n * (q ^ σ) ^ n ≤ 1 := by
          rw [← mul_pow]
          exact (pow_le_pow_left₀ (by positivity) hratio n).trans (by simp)
        calc
          W (n + 1) ≤ C * beta ^ n * W n ^ (1 + σ) := hWstep
          _ ≤ C * beta ^ n * (threshold * q ^ n) ^ (1 + σ) :=
            mul_le_mul_of_nonneg_left hpower (mul_nonneg hC0.le (pow_nonneg hbeta0.le n))
          _ = (threshold * q ^ n) * ((C * threshold ^ σ) * (beta ^ n * (q ^ σ) ^ n)) := by
            rw [hsplit]
            ring
          _ ≤ (threshold * q ^ n) * q := by
            have hcoeff : (C * threshold ^ σ) * (beta ^ n * (q ^ σ) ^ n) ≤ q := by
              calc
                _ ≤ (C * threshold ^ σ) * 1 :=
                  mul_le_mul_of_nonneg_left hratioN
                    (mul_nonneg hC0.le (Real.rpow_nonneg ht.le σ))
                _ ≤ q := by simpa only [mul_one] using hsmall
            exact mul_le_mul_of_nonneg_left hcoeff (mul_nonneg ht.le hqn)
          _ = threshold * q ^ (n + 1) := by rw [pow_succ]; ring
  have hEnvelope : Tendsto (fun n : ℕ => threshold * q ^ n) atTop (nhds 0) := by
    have hconst : Tendsto (fun _ : ℕ => threshold) atTop (nhds threshold) := tendsto_const_nhds
    simpa only [mul_zero] using hconst.mul (tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1)
  have hWlim : Tendsto W atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hEnvelope hW0 hWmajorant
  have hYleW (n : ℕ) : Y n ≤ W n := le_add_of_nonneg_right (Real.rpow_nonneg (hZ n) p)
  have hYlim : Tendsto Y atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hWlim hY hYleW
  have hinvpos : 0 < 1 / p := one_div_pos.mpr hp0
  have hRootLim : Tendsto (fun n : ℕ => W n ^ (1 / p)) atTop (nhds 0) := by
    have h := (Real.continuousAt_rpow_const 0 (1 / p) (Or.inr hinvpos.le)).tendsto.comp hWlim
    rw [Real.zero_rpow hinvpos.ne'] at h
    exact h
  have hZleRoot (n : ℕ) : Z n ≤ W n ^ (1 / p) := by
    have hZpow : Z n ^ p ≤ W n := le_add_of_nonneg_left (hY n)
    have hZinv : (Z n ^ p) ^ (1 / p) = Z n := by
      simpa only [one_div] using Real.rpow_rpow_inv (hZ n) hp0.ne'
    calc
      Z n = (Z n ^ p) ^ (1 / p) := hZinv.symm
      _ ≤ W n ^ (1 / p) := Real.rpow_le_rpow (Real.rpow_nonneg (hZ n) p) hZpow hinvpos.le
  have hZlim : Tendsto Z atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hRootLim hZ hZleRoot
  exact ⟨hWmajorant, hYlim, hZlim⟩

end MathLeanDirichletHeatKernelBounds.Internal.Interior
