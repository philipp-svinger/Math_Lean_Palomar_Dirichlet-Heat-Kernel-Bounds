/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Order.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.GeometricIteration

/-! Numerical coupled De Giorgi iteration estimates used by the local boundedness argument. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

/-- One step of the coupled numerical recurrence, while its combined mass is at most one. -/
theorem coupled_recurrence_step_bound (M B δ κ : ℝ) (n : ℕ)
    (y z yNext zNext : ℝ)
    (hM : 0 < M) (hB : 1 ≤ B) (hδ : 0 < δ) (hκ : 0 < κ)
    (hy : 0 ≤ y) (hz : 0 ≤ z) (hyNext : 0 ≤ yNext) (hzNext : 0 ≤ zNext)
    (hMass : y + z ^ (1 + κ) ≤ 1)
    (hyStep : yNext ≤ M * B ^ n *
      (y ^ (1 + δ) + z ^ (1 + κ) * y ^ δ))
    (hzStep : zNext ≤ M * B ^ n * (y + z ^ (1 + κ))) :
    yNext + zNext ^ (1 + κ) ≤
      (M + M ^ (1 + κ)) * (B ^ (1 + κ)) ^ n *
        (y + z ^ (1 + κ)) ^ (1 + min δ κ) := by
  let p : ℝ := 1 + κ
  let σ : ℝ := min δ κ
  let W : ℝ := y + z ^ p
  have hp : 1 < p := by dsimp [p]; linarith
  have hp0 : 0 < p := lt_trans zero_lt_one hp
  have hσ0 : 0 < σ := by dsimp [σ]; exact lt_min hδ hκ
  have hσδ : σ ≤ δ := min_le_left _ _
  have hσκ : σ ≤ κ := min_le_right _ _
  have hB0 : 0 < B := lt_of_lt_of_le zero_lt_one hB
  have hBκ : 1 ≤ B ^ κ := Real.one_le_rpow hB hκ.le
  have hBfactor : B ^ p = B * B ^ κ := by
    dsimp [p]
    rw [Real.rpow_add_of_nonneg hB0.le (by norm_num) hκ.le, Real.rpow_one]
  have hBpow : B ≤ B ^ p := by
    rw [hBfactor]
    calc
      B = B * 1 := by ring
      _ ≤ B * B ^ κ := mul_le_mul_of_nonneg_left hBκ hB0.le
  have hBpowN : B ^ n ≤ (B ^ p) ^ n :=
    pow_le_pow_left₀ hB0.le hBpow n
  have hW0 : 0 ≤ W := add_nonneg hy (Real.rpow_nonneg hz p)
  have hWle : W ≤ 1 := by simpa [W, p] using hMass
  have hyW : y ≤ W := by
    dsimp [W]
    exact le_add_of_nonneg_right (Real.rpow_nonneg hz p)
  by_cases hWzero : W = 0
  · have hy0 : y = 0 := by
      have hy0le : y ≤ 0 := by simpa [hWzero] using hyW
      exact le_antisymm hy0le hy
    have hzPow0 : z ^ p = 0 := by
      have hEq : y + z ^ p = 0 := by simpa [W] using hWzero
      simpa [hy0] using hEq
    have hzeroδ : (0 : ℝ) ^ δ = 0 := Real.zero_rpow (ne_of_gt hδ)
    have hzero1δ : (0 : ℝ) ^ (1 + δ) = 0 :=
      Real.zero_rpow (ne_of_gt (by linarith : 0 < (1 : ℝ) + δ))
    have hzeroP : (0 : ℝ) ^ p = 0 := Real.zero_rpow (ne_of_gt hp0)
    have hyNextEq : yNext = 0 := by
      apply le_antisymm
      · rw [hy0, hzPow0, hzeroδ, hzero1δ] at hyStep
        simpa using hyStep
      · exact hyNext
    have hzNextEq : zNext = 0 := by
      apply le_antisymm
      · rw [hy0, hzPow0] at hzStep
        simpa using hzStep
      · exact hzNext
    rw [hyNextEq, hzNextEq, hy0, hzPow0, hzeroP]
    simp only [zero_add]
    positivity
  · have hWpos : 0 < W := lt_of_le_of_ne hW0 (Ne.symm hWzero)
    have hYfactor : y ^ (1 + δ) + z ^ p * y ^ δ = W * y ^ δ := by
      rw [Real.rpow_add_of_nonneg hy (by norm_num) hδ.le, Real.rpow_one]
      dsimp [W]
      ring
    have hyδ : y ^ δ ≤ W ^ σ := by
      calc
        y ^ δ ≤ W ^ δ := Real.rpow_le_rpow hy hyW hδ.le
        _ ≤ W ^ σ := Real.rpow_le_rpow_of_exponent_ge hWpos hWle hσδ
    have hYterms : y ^ (1 + δ) + z ^ p * y ^ δ ≤ W ^ (1 + σ) := by
      rw [hYfactor]
      calc
        W * y ^ δ ≤ W * W ^ σ := mul_le_mul_of_nonneg_left hyδ hW0
        _ = W ^ (1 + σ) := by
          rw [Real.rpow_add_of_nonneg hW0 (by norm_num) hσ0.le, Real.rpow_one]
    have hYbound : yNext ≤ M * (B ^ p) ^ n * W ^ (1 + σ) := by
      calc
        yNext ≤ M * B ^ n * (y ^ (1 + δ) + z ^ p * y ^ δ) := hyStep
        _ ≤ M * B ^ n * W ^ (1 + σ) :=
          mul_le_mul_of_nonneg_left hYterms (mul_nonneg hM.le (pow_nonneg hB0.le n))
        _ ≤ M * (B ^ p) ^ n * W ^ (1 + σ) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hBpowN hM.le)
            (Real.rpow_nonneg hW0 _)
    have hzStepW : zNext ≤ M * B ^ n * W := by simpa [W, p] using hzStep
    have hWp : W ^ p ≤ W ^ (1 + σ) :=
      Real.rpow_le_rpow_of_exponent_ge hWpos hWle (by dsimp [p]; linarith)
    have hZbound : zNext ^ p ≤ M ^ p * (B ^ p) ^ n * W ^ (1 + σ) := by
      calc
        zNext ^ p ≤ (M * B ^ n * W) ^ p :=
          Real.rpow_le_rpow hzNext hzStepW hp0.le
        _ = (M * B ^ n) ^ p * W ^ p :=
          Real.mul_rpow (mul_nonneg hM.le (pow_nonneg hB0.le n)) hW0
        _ = M ^ p * (B ^ n) ^ p * W ^ p := by
          rw [Real.mul_rpow hM.le (pow_nonneg hB0.le n)]
        _ = M ^ p * (B ^ p) ^ n * W ^ p := by
          rw [← Real.rpow_pow_comm hB0.le p n]
        _ ≤ M ^ p * (B ^ p) ^ n * W ^ (1 + σ) :=
          mul_le_mul_of_nonneg_left hWp
            (mul_nonneg (Real.rpow_nonneg hM.le p)
              (pow_nonneg (Real.rpow_nonneg hB0.le p) n))
    have hCombined : yNext + zNext ^ p ≤
        (M + M ^ p) * (B ^ p) ^ n * W ^ (1 + σ) := by
      calc
        yNext + zNext ^ p ≤
            M * (B ^ p) ^ n * W ^ (1 + σ) +
              M ^ p * (B ^ p) ^ n * W ^ (1 + σ) := add_le_add hYbound hZbound
        _ = (M + M ^ p) * (B ^ p) ^ n * W ^ (1 + σ) := by ring
    simpa [p, σ, W] using hCombined

/-- Small initial combined mass forces both components of the coupled recurrence to vanish. -/
theorem coupled_small_data_recurrence (M B δ κ : ℝ)
    (hM : 0 < M) (hB : 1 < B) (hδ : 0 < δ) (hκ : 0 < κ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (Y Z : ℕ → ℝ),
      (∀ n, 0 ≤ Y n) → (∀ n, 0 ≤ Z n) →
      Y 0 + Z 0 ^ (1 + κ) ≤ ε →
      (∀ n, Y (n + 1) ≤ M * B ^ n *
        (Y n ^ (1 + δ) + Z n ^ (1 + κ) * Y n ^ δ)) →
      (∀ n, Z (n + 1) ≤ M * B ^ n * (Y n + Z n ^ (1 + κ))) →
      Filter.Tendsto Y Filter.atTop (nhds 0) ∧
        Filter.Tendsto Z Filter.atTop (nhds 0) := by
  let p : ℝ := 1 + κ
  let σ : ℝ := min δ κ
  let C : ℝ := M + M ^ p
  let β : ℝ := B ^ p
  have hp : 1 < p := by dsimp [p]; linarith
  have hσ0 : 0 < σ := by dsimp [σ]; exact lt_min hδ hκ
  have hB0 : 0 < B := lt_trans zero_lt_one hB
  have hCpos : 0 < C := by
    dsimp [C]
    positivity
  have hβpos : 0 < β := by
    dsimp [β]
    exact Real.rpow_pos_of_pos hB0 _
  have hβone : 1 < β := by
    have hBp : B < B ^ p := by
      dsimp [p]
      simpa only [Real.rpow_one] using
        Real.rpow_lt_rpow_of_exponent_lt hB (by linarith : (1 : ℝ) < 1 + κ)
    exact hB.trans hBp
  let q : ℝ := β ^ (-1 / σ)
  let T : ℝ := nonlinearSmallnessThreshold C β σ
  let t : ℝ := min 1 T
  have hqpos : 0 < q := by dsimp [q]; exact Real.rpow_pos_of_pos hβpos _
  have hexp : -1 / σ < 0 := div_neg_of_neg_of_pos (by norm_num) hσ0
  have hqone : q < 1 := by
    dsimp [q]
    exact Real.rpow_lt_one_of_one_lt_of_neg hβone hexp
  have hTpos : 0 < T := nonlinearSmallnessThreshold_pos C β σ hCpos hβone hσ0
  have htpos : 0 < t := lt_min zero_lt_one hTpos
  have htone : t ≤ 1 := min_le_left _ _
  have htT : t ≤ T := min_le_right _ _
  have hqpow : q ^ σ = β⁻¹ := by
    dsimp [q]
    rw [← Real.rpow_mul hβpos.le]
    rw [show (-1 / σ) * σ = -1 from div_mul_cancel₀ (-1) (ne_of_gt hσ0)]
    rw [Real.rpow_neg_one]
  have hratio : β * q ^ σ ≤ 1 := by
    rw [hqpow]
    exact le_of_eq (mul_inv_cancel₀ (ne_of_gt hβpos))
  have hTpow : T ^ σ = q / C := by
    dsimp [T, nonlinearSmallnessThreshold, q]
    simpa [one_div] using
      (Real.rpow_inv_rpow (div_nonneg hqpos.le hCpos.le) (ne_of_gt hσ0))
  have hsmall : C * t ^ σ ≤ q := by
    calc
      C * t ^ σ ≤ C * T ^ σ :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow htpos.le htT hσ0.le) hCpos.le
      _ = q := by
        rw [hTpow]
        exact mul_div_cancel₀ q (ne_of_gt hCpos)
  refine ⟨t, htpos, ?_⟩
  intro Y Z hY hZ hInit hYstep hZstep
  let W : ℕ → ℝ := fun n => Y n + Z n ^ p
  have hWnonneg : ∀ n, 0 ≤ W n := by
    intro n
    exact add_nonneg (hY n) (Real.rpow_nonneg (hZ n) p)
  have hW0 : W 0 ≤ t := by simpa [W, p] using hInit
  have hStepW : ∀ n, W n ≤ 1 →
      W (n + 1) ≤ C * β ^ n * W n ^ (1 + σ) := by
    intro n hn
    have hlocal := coupled_recurrence_step_bound M B δ κ n
      (Y n) (Z n) (Y (n + 1)) (Z (n + 1))
      hM hB.le hδ hκ (hY n) (hZ n) (hY (n + 1)) (hZ (n + 1))
      (by simpa [W, p] using hn) (hYstep n) (hZstep n)
    simpa [W, p, C, β, σ] using hlocal
  have hWmajorant : ∀ n, W n ≤ t * q ^ n := by
    intro n
    induction n with
    | zero => simpa using hW0
    | succ n ih =>
        have hqn : 0 ≤ q ^ n := pow_nonneg hqpos.le _
        have hqle : q ^ n ≤ 1 := pow_le_one₀ hqpos.le hqone.le
        have hEnvelopeLe : t * q ^ n ≤ 1 := by
          calc
            t * q ^ n ≤ t * 1 := mul_le_mul_of_nonneg_left hqle htpos.le
            _ ≤ 1 := by simpa using htone
        have hWnle : W n ≤ 1 := ih.trans hEnvelopeLe
        have hWstep := hStepW n hWnle
        have hpower : W n ^ (1 + σ) ≤ (t * q ^ n) ^ (1 + σ) :=
          Real.rpow_le_rpow (hWnonneg n) ih (by positivity)
        have hdelta : (t * q ^ n) ^ σ = t ^ σ * (q ^ σ) ^ n := by
          rw [Real.mul_rpow htpos.le hqn]
          congr 1
          calc
            (q ^ n) ^ σ = q ^ ((n : ℝ) * σ) := by
              rw [← Real.rpow_natCast, Real.rpow_mul hqpos.le]
            _ = q ^ (σ * (n : ℝ)) := by rw [mul_comm]
            _ = (q ^ σ) ^ n := by rw [Real.rpow_mul hqpos.le, Real.rpow_natCast]
        have hsplit : (t * q ^ n) ^ (1 + σ) =
            (t * q ^ n) * (t ^ σ * (q ^ σ) ^ n) := by
          rw [Real.rpow_add_of_nonneg (mul_nonneg htpos.le hqn) (by norm_num) hσ0.le,
            Real.rpow_one, hdelta]
        have hratioN : β ^ n * (q ^ σ) ^ n ≤ 1 := by
          rw [← mul_pow]
          exact (pow_le_pow_left₀ (by positivity) hratio n).trans (by simp)
        calc
          W (n + 1) ≤ C * β ^ n * W n ^ (1 + σ) := hWstep
          _ ≤ C * β ^ n * (t * q ^ n) ^ (1 + σ) :=
            mul_le_mul_of_nonneg_left hpower (mul_nonneg hCpos.le (pow_nonneg hβpos.le n))
          _ = (t * q ^ n) * ((C * t ^ σ) * (β ^ n * (q ^ σ) ^ n)) := by
            rw [hsplit]
            ring
          _ ≤ (t * q ^ n) * q := by
            have hcoeff : (C * t ^ σ) * (β ^ n * (q ^ σ) ^ n) ≤ q := by
              calc
                _ ≤ (C * t ^ σ) * 1 :=
                  mul_le_mul_of_nonneg_left hratioN
                    (mul_nonneg hCpos.le (Real.rpow_nonneg htpos.le σ))
                _ ≤ q := by simpa using hsmall
            exact mul_le_mul_of_nonneg_left hcoeff (mul_nonneg htpos.le hqn)
          _ = t * q ^ (n + 1) := by rw [pow_succ]; ring
  have hEnvelope : Filter.Tendsto (fun n : ℕ => t * q ^ n)
      Filter.atTop (nhds 0) := by
    simpa using (tendsto_const_nhds.mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one hqpos.le hqone))
  have hWlim : Filter.Tendsto W Filter.atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hEnvelope
      (fun n => hWnonneg n) (fun n => hWmajorant n)
  have hYleW : ∀ n, Y n ≤ W n := by
    intro n
    dsimp [W]
    exact le_add_of_nonneg_right (Real.rpow_nonneg (hZ n) p)
  have hYlim : Filter.Tendsto Y Filter.atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hWlim hY hYleW
  have hinvpos : 0 < 1 / p := one_div_pos.mpr (lt_trans zero_lt_one hp)
  have hRootLim : Filter.Tendsto (fun n : ℕ => W n ^ (1 / p))
      Filter.atTop (nhds 0) := by
    have h :=
      (Real.continuousAt_rpow_const 0 (1 / p) (Or.inr hinvpos.le)).tendsto.comp hWlim
    rw [Real.zero_rpow (ne_of_gt hinvpos)] at h
    exact h
  have hZleRoot : ∀ n, Z n ≤ W n ^ (1 / p) := by
    intro n
    have hZpow : Z n ^ p ≤ W n := by
      dsimp [W]
      exact le_add_of_nonneg_left (hY n)
    have hZinv : (Z n ^ p) ^ (1 / p) = Z n := by
      simpa [one_div] using Real.rpow_rpow_inv (hZ n) (ne_of_gt (lt_trans zero_lt_one hp))
    calc
      Z n = (Z n ^ p) ^ (1 / p) := hZinv.symm
      _ ≤ W n ^ (1 / p) :=
        Real.rpow_le_rpow (Real.rpow_nonneg (hZ n) p) hZpow hinvpos.le
  have hZlim : Filter.Tendsto Z Filter.atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hRootLim hZ hZleRoot
  exact ⟨hYlim, hZlim⟩

end MathLeanDirichletHeatKernelBounds.Internal.Interior
