/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Admissible finite-target exponents and exact balancing for the BG log split. -/

@[expose] public section

namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open Filter
open scoped Topology

/-- A threshold depending only on the positive scalar data makes the explicit
finite-target BG exponent strictly admissible and balances the two split terms.
This is a scalar ingredient, with no reverse estimate or PDE premise. -/
theorem bg_finite_exponent_choice {c0 q eta : ℝ}
    (hc0 : 0 < c0) (hq : 0 < q) (heta : 0 < eta) :
    ∃ ψ0 : ℝ, 0 < ψ0 ∧ ∀ ψ : ℝ, ψ0 ≤ ψ →
      let L := Real.log (ψ / (2 * c0))
      let t := ψ / (2 * L)
      let p := 1 / (t + 1 / q)
      0 < ψ ∧ 1 ≤ L ∧ 0 < t ∧ 0 < p ∧ p < 1 ∧ p < eta * q ∧
        ψ = 2 * c0 * Real.exp L ∧
        (Real.exp ψ) ^ p * (2 * c0 / ψ) ^ (1 - p / q) =
          Real.exp (p * ψ / 2) := by
  have hc2 : 0 < 2 * c0 := mul_pos (by norm_num) hc0
  have hloglim : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
    simpa only [pow_one, one_mul, add_zero] using
      Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have hratiolim : Tendsto (fun ψ : ℝ => ψ / (2 * c0)) atTop atTop :=
    (tendsto_div_const_atTop_of_pos hc2).2 tendsto_id
  have hlim : Tendsto
      (fun ψ : ℝ => (Real.log (ψ / (2 * c0)) / (ψ / (2 * c0))) / c0)
      atTop (𝓝 0) := by
    simpa only [Function.comp_apply, zero_div] using (hloglim.comp hratiolim).div_const c0
  have hmin : 0 < min (1 : ℝ) (eta * q) :=
    lt_min zero_lt_one (mul_pos heta hq)
  obtain ⟨A, hA⟩ := eventually_atTop.1 (hlim.eventually_lt_const hmin)
  let ψ0 := max 1 (max A (2 * c0 * Real.exp 1))
  have hψ0 : 0 < ψ0 := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨ψ0, hψ0, ?_⟩
  intro ψ hψ0ψ
  let L := Real.log (ψ / (2 * c0))
  let t := ψ / (2 * L)
  let p := 1 / (t + 1 / q)
  change 0 < ψ ∧ 1 ≤ L ∧ 0 < t ∧ 0 < p ∧ p < 1 ∧ p < eta * q ∧
    ψ = 2 * c0 * Real.exp L ∧
    (Real.exp ψ) ^ p * (2 * c0 / ψ) ^ (1 - p / q) = Real.exp (p * ψ / 2)
  have hψ : 0 < ψ := hψ0.trans_le hψ0ψ
  have hAψ : A ≤ ψ :=
    (le_trans (le_max_left _ _) (le_max_right _ _)).trans hψ0ψ
  have hlarge : 2 * c0 * Real.exp 1 ≤ ψ :=
    (le_trans (le_max_right _ _) (le_max_right _ _)).trans hψ0ψ
  have hratio : 0 < ψ / (2 * c0) := div_pos hψ hc2
  have hexp1 : Real.exp 1 ≤ ψ / (2 * c0) :=
    (le_div_iff₀ hc2).2 (by simpa only [mul_comm] using hlarge)
  have hL : 1 ≤ L := by
    have h := Real.log_le_log (Real.exp_pos 1) hexp1
    simpa only [Real.log_exp] using h
  have hLpos : 0 < L := zero_lt_one.trans_le hL
  have ht : 0 < t := div_pos hψ (mul_pos (by norm_num) hLpos)
  have hden : 0 < t + 1 / q := add_pos ht (one_div_pos.mpr hq)
  have hp : 0 < p := one_div_pos.mpr hden
  have hsmall : 1 / t < min (1 : ℝ) (eta * q) := by
    have hid : 1 / t =
        (Real.log (ψ / (2 * c0)) / (ψ / (2 * c0))) / c0 := by
      dsimp only [t, L]
      field_simp [hψ.ne', hc0.ne']
    rw [hid]
    exact hA ψ hAψ
  have hp_le : p ≤ 1 / t :=
    one_div_le_one_div_of_le ht (le_add_of_nonneg_right (one_div_pos.mpr hq).le)
  have hpmin : p < min (1 : ℝ) (eta * q) := hp_le.trans_lt hsmall
  have hψeq : ψ = 2 * c0 * Real.exp L := by
    dsimp only [L]
    rw [Real.exp_log hratio]
    field_simp [hc0.ne']
  have hpt : p * (t + 1 / q) = 1 := by
    dsimp only [p]
    exact one_div_mul_cancel hden.ne'
  have htL : t * L = ψ / 2 := by
    dsimp only [t]
    field_simp [hLpos.ne']
  have hbalance : (1 - p / q) * L = p * ψ / 2 := by
    calc
      (1 - p / q) * L = (p * (t + 1 / q) - p / q) * L := by rw [hpt]
      _ = p * (t * L) := by ring
      _ = p * (ψ / 2) := by rw [htL]
      _ = p * ψ / 2 := by ring
  have hlogtail : Real.log (2 * c0 / ψ) = -L := by
    dsimp only [L]
    rw [Real.log_div hc2.ne' hψ.ne', Real.log_div hψ.ne' hc2.ne']
    ring
  have hexpbase : 0 < Real.exp ψ := Real.exp_pos ψ
  have htailbase : 0 < 2 * c0 / ψ := div_pos hc2 hψ
  refine ⟨hψ, hL, ht, hp, hpmin.trans_le (min_le_left _ _),
    hpmin.trans_le (min_le_right _ _), hψeq, ?_⟩
  rw [Real.rpow_def_of_pos hexpbase, Real.rpow_def_of_pos htailbase,
    Real.log_exp, hlogtail, ← Real.exp_add]
  congr 1
  calc
    ψ * p + -L * (1 - p / q) = p * ψ - (1 - p / q) * L := by ring
    _ = p * ψ / 2 := by rw [hbalance]; ring

end MathLeanDirichletHeatKernelBounds.Internal.Interior
