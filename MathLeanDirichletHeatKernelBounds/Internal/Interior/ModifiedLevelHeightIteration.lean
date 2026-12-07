/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.GeometricIteration

/-! A numerical height choice for a modified-level nonlinear recurrence.
This file proves only a scalar iteration statement; it makes no PDE closure
claim. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open Filter

private theorem modifiedLevel_height_power_bound
    (K tau A eps M : ℝ) (hK : 0 < K) (htau : 0 < tau)
    (hA : 0 < A) (heps : 0 < eps)
    (hMlower : K * tau ^ (-1 / (2 * eps)) * Real.sqrt A ≤ M) :
    M ^ ((-2 : ℝ) * eps) * A ^ eps ≤
      K ^ ((-2 : ℝ) * eps) * tau := by
  let S : ℝ := K * tau ^ (-1 / (2 * eps)) * Real.sqrt A
  have hS : 0 < S := by
    dsimp [S]
    exact mul_pos (mul_pos hK (Real.rpow_pos_of_pos htau _))
      (Real.sqrt_pos.2 hA)
  have hMpow : M ^ ((-2 : ℝ) * eps) ≤ S ^ ((-2 : ℝ) * eps) :=
    Real.rpow_le_rpow_of_nonpos hS hMlower
      (mul_nonpos_of_nonpos_of_nonneg (by norm_num) heps.le)
  have htauPow :
      (tau ^ (-1 / (2 * eps))) ^ ((-2 : ℝ) * eps) = tau := by
    rw [← Real.rpow_mul htau.le]
    have hexp : (-1 / (2 * eps)) * (((-2 : ℝ) * eps)) = 1 := by
      field_simp [ne_of_gt heps]
    rw [hexp, Real.rpow_one]
  have hsqrtPow :
      Real.sqrt A ^ (((-2 : ℝ) * eps)) = A ^ (-eps) := by
    calc
      Real.sqrt A ^ (((-2 : ℝ) * eps)) =
          Real.sqrt A ^ (2 * (-eps)) := by congr 1; ring
      _ = (Real.sqrt A ^ (2 : ℝ)) ^ (-eps) := by
        rw [Real.rpow_mul (Real.sqrt_nonneg A)]
      _ = A ^ (-eps) := by rw [Real.rpow_two, Real.sq_sqrt hA.le]
  have hSscale :
      S ^ (((-2 : ℝ) * eps)) =
        K ^ (((-2 : ℝ) * eps)) * tau * A ^ (-eps) := by
    dsimp [S]
    rw [Real.mul_rpow
      (mul_nonneg hK.le (Real.rpow_nonneg htau.le _)) (Real.sqrt_nonneg A)]
    rw [Real.mul_rpow hK.le (Real.rpow_nonneg htau.le _)]
    rw [htauPow, hsqrtPow]
  have hApowers : A ^ (-eps) * A ^ eps = 1 := by
    rw [← Real.rpow_add hA, show -eps + eps = 0 by ring, Real.rpow_zero]
  calc
    M ^ (((-2 : ℝ) * eps)) * A ^ eps ≤
        S ^ (((-2 : ℝ) * eps)) * A ^ eps :=
      mul_le_mul_of_nonneg_right hMpow (Real.rpow_nonneg hA.le _)
    _ = (K ^ (((-2 : ℝ) * eps)) * tau) *
        (A ^ (-eps) * A ^ eps) := by rw [hSscale]; ring
    _ = K ^ (((-2 : ℝ) * eps)) * tau := by rw [hApowers, mul_one]

/-- Choose a height using only the numerical recurrence parameters. If the
actual recurrence holds at that height, its initial datum has an explicit
geometric majorant and converges to zero. This is a generic scalar lemma, not
a weak-solution or PDE closure theorem. -/
theorem modifiedLevel_height_iteration_exists
    (C b eps : ℝ) (hC : 0 < C) (hb : 1 < b) (heps : 0 < eps) :
    ∃ K : ℝ, 0 < K ∧
      ∀ (N A tau : ℝ), 0 ≤ N → 0 ≤ A → 0 < tau → tau ≤ 1 →
        let M : ℝ := tau * N + K * tau ^ (-1 / (2 * eps)) * Real.sqrt A;
        ∀ (_hM : 0 < M) (Y : ℕ → ℝ),
          (∀ n, 0 ≤ Y n) →
          Y 0 ≤ A →
          (∀ n, Y (n + 1) ≤
            C * M ^ (((-2 : ℝ) * eps)) * (1 + N / M) * b ^ n *
              (Y n) ^ (1 + eps)) →
          (∀ n, Y n ≤ A * (b ^ (-1 / eps)) ^ n) ∧
            Tendsto Y atTop (nhds 0) := by
  let q : ℝ := b ^ (-1 / eps)
  let K : ℝ := (2 * C / q) ^ (1 / (2 * eps))
  have hb0 : 0 < b := lt_trans zero_lt_one hb
  have hq0 : 0 < q := Real.rpow_pos_of_pos hb0 _
  have hqexp : -1 / eps < 0 :=
    div_neg_of_neg_of_pos (by norm_num) heps
  have hq1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg hb hqexp
  have h2eps : 0 < 2 * eps := by positivity
  have hbase : 0 < 2 * C / q := div_pos (by positivity) hq0
  have hK : 0 < K := Real.rpow_pos_of_pos hbase _
  have hKpow : K ^ (2 * eps) = 2 * C / q := by
    dsimp [K]
    simpa [one_div] using
      (Real.rpow_inv_rpow (div_nonneg (by positivity) hq0.le)
        (ne_of_gt h2eps))
  have hqpow : q ^ eps = b⁻¹ := by
    dsimp [q]
    rw [← Real.rpow_mul hb0.le]
    have hexp : (-1 / eps) * eps = -1 := by field_simp [ne_of_gt heps]
    rw [hexp, Real.rpow_neg_one]
  have hratio : b * q ^ eps ≤ 1 := by
    rw [hqpow]
    exact le_of_eq (mul_inv_cancel₀ (ne_of_gt hb0))
  have hKneg : K ^ (((-2 : ℝ) * eps)) = q / (2 * C) := by
    calc
      K ^ (((-2 : ℝ) * eps)) = K ^ (-(2 * eps)) := by congr 1; ring
      _ = (K ^ (2 * eps))⁻¹ := by rw [Real.rpow_neg hK.le]
      _ = (2 * C / q)⁻¹ := by rw [hKpow]
      _ = q / (2 * C) := by field_simp [hq0.ne', hC.ne']
  refine ⟨K, hK, ?_⟩
  intro N A tau hN hA htau htau1 M hM Y hY hY0 hstep
  by_cases hA0 : A = 0
  · have hYzero : ∀ n, Y n = 0 := by
      intro n
      induction n with
      | zero =>
          apply le_antisymm
          · simpa [hA0] using hY0
          · exact hY 0
      | succ n ih =>
          have hstep0 := hstep n
          have hexpPos : 0 < (1 : ℝ) + eps := by linarith
          rw [ih, Real.zero_rpow (ne_of_gt hexpPos)] at hstep0
          have hnext : Y (n + 1) ≤ 0 := by simpa using hstep0
          exact le_antisymm hnext (hY (n + 1))
    have hmajorant : ∀ n, Y n ≤ A * (b ^ (-1 / eps)) ^ n := by
      intro n
      rw [hYzero n, hA0]
      simp
    have hYfun : Y = fun _ : ℕ => 0 := funext hYzero
    have hlimit : Tendsto Y atTop (nhds 0) := by
      rw [hYfun]
      exact tendsto_const_nhds
    exact ⟨hmajorant, hlimit⟩
  · have hApos : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
    have hMgeTauN : tau * N ≤ M := by
      dsimp [M]
      exact le_add_of_nonneg_right
        (mul_nonneg (mul_nonneg hK.le (Real.rpow_nonneg htau.le _))
          (Real.sqrt_nonneg A))
    have hMgeRoot : K * tau ^ (-1 / (2 * eps)) * Real.sqrt A ≤ M := by
      dsimp [M]
      exact le_add_of_nonneg_left (mul_nonneg htau.le hN)
    have hNle : N ≤ M / tau := by
      apply (le_div_iff₀ htau).2
      nlinarith only [hMgeTauN]
    have hNtarget : N ≤ (1 / tau) * M := by
      calc
        N ≤ M / tau := hNle
        _ = (1 / tau) * M := by field_simp [htau.ne']
    have hNoverM : N / M ≤ 1 / tau := (div_le_iff₀ hM).2 hNtarget
    have hNoverM_nonneg : 0 ≤ N / M := div_nonneg hN hM.le
    have hInvTau : (1 : ℝ) ≤ 1 / tau := by
      apply (le_div_iff₀ htau).2
      nlinarith only [htau1]
    have hfactor : 1 + N / M ≤ 2 / tau := by
      calc
        1 + N / M ≤ 1 + 1 / tau := add_le_add le_rfl hNoverM
        _ ≤ 1 / tau + 1 / tau := add_le_add hInvTau le_rfl
        _ = 2 / tau := by ring
    have hMpower :
        M ^ (((-2 : ℝ) * eps)) * A ^ eps ≤
          K ^ (((-2 : ℝ) * eps)) * tau :=
      modifiedLevel_height_power_bound K tau A eps M hK htau hApos heps
        hMgeRoot
    let D : ℝ := C * M ^ (((-2 : ℝ) * eps)) * (1 + N / M)
    have hD : 0 < D := by
      dsimp [D]
      exact mul_pos (mul_pos hC (Real.rpow_pos_of_pos hM _))
        (by linarith [hNoverM_nonneg])
    have hfactorNonneg : 0 ≤ C * (1 + N / M) :=
      mul_nonneg hC.le (by linarith [hNoverM_nonneg])
    have hscaleNonneg : 0 ≤ K ^ (((-2 : ℝ) * eps)) * tau :=
      mul_nonneg (Real.rpow_nonneg hK.le _) htau.le
    have hfactorC : C * (1 + N / M) ≤ C * (2 / tau) :=
      mul_le_mul_of_nonneg_left hfactor hC.le
    have hsmall : D * A ^ eps ≤ q := by
      calc
        D * A ^ eps =
            (M ^ (((-2 : ℝ) * eps)) * A ^ eps) * (C * (1 + N / M)) := by
              dsimp [D]
              ring
        _ ≤ (K ^ (((-2 : ℝ) * eps)) * tau) * (C * (1 + N / M)) :=
              mul_le_mul_of_nonneg_right hMpower hfactorNonneg
        _ ≤ (K ^ (((-2 : ℝ) * eps)) * tau) * (C * (2 / tau)) :=
              mul_le_mul_of_nonneg_left hfactorC hscaleNonneg
        _ = q := by rw [hKneg]; field_simp [htau.ne', hC.ne']
    have hstepD : ∀ n, Y (n + 1) ≤ D * b ^ n * (Y n) ^ (1 + eps) := by
      intro n
      simpa [D] using hstep n
    have hmajorant := nonlinear_recurrence_majorant D b eps A q Y
      hD hb heps hApos hq0 hq1 hsmall hratio hY hY0 hstepD
    have hmajorant' : ∀ n, Y n ≤ A * (b ^ (-1 / eps)) ^ n := by
      intro n
      simpa [q] using hmajorant n
    have hEnvelope : Tendsto (fun n : ℕ => A * q ^ n) atTop (nhds 0) := by
      simpa using
        (tendsto_const_nhds.mul
          (tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1))
    have hlimit : Tendsto Y atTop (nhds 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hEnvelope
        hY hmajorant
    exact ⟨hmajorant', hlimit⟩

end MathLeanDirichletHeatKernelBounds.Internal.Interior
