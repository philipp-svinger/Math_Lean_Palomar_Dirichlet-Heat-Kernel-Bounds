/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.Basic

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Scalar exponent iteration for the Campanato bootstrap. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open Filter Set

private theorem campanato_exponent_step
    {D s Γ b : ℝ} (hD : 0 < D) (hs : 0 < s) (hΓ : 0 < Γ)
    (hΓs : Γ < 2 * s) (hb : 0 ≤ b) (hbΓ : b < Γ) :
    0 ≤ Γ + ((D + 2 * Γ) / (D + 4 * s + 2 * Γ - 2 * b)) * (b - Γ) ∧
    Γ + ((D + 2 * Γ) / (D + 4 * s + 2 * Γ - 2 * b)) * (b - Γ) < Γ ∧
    0 ≤ Γ - (Γ + ((D + 2 * Γ) / (D + 4 * s + 2 * Γ - 2 * b)) * (b - Γ)) ∧
    Γ - (Γ + ((D + 2 * Γ) / (D + 4 * s + 2 * Γ - 2 * b)) * (b - Γ)) ≤
      ((D + 2 * Γ) / (D + 4 * s)) * (Γ - b) := by
  let den : ℝ := D + 4 * s + 2 * Γ - 2 * b
  let num : ℝ := D + 2 * Γ
  let t : ℝ := num / den
  have hbasePos : 0 < D + 4 * s := add_pos hD (mul_pos (by norm_num) hs)
  have hdenBase : D + 4 * s ≤ den := by
    dsimp [den]
    linarith
  have hdenPos : 0 < den := lt_of_lt_of_le hbasePos hdenBase
  have hnumPos : 0 < num := add_pos hD (mul_pos (by norm_num) hΓ)
  have hnumBase : num < D + 4 * s := by
    dsimp [num]
    nlinarith only [hΓs]
  have hnumDen : num < den := lt_of_lt_of_le hnumBase hdenBase
  have htPos : 0 < t := by
    dsimp [t, num, den]
    exact div_pos hnumPos hdenPos
  have htLtOne : t < 1 := by
    dsimp [t, num, den]
    exact (div_lt_one hdenPos).2 hnumDen
  have htLeQ : t ≤ (D + 2 * Γ) / (D + 4 * s) := by
    dsimp [t, num, den]
    exact div_le_div_of_nonneg_left hnumPos.le hbasePos hdenBase
  have hgap :
      Γ - (Γ + t * (b - Γ)) = t * (Γ - b) := by ring
  have hnextEq : Γ + t * (b - Γ) = Γ - t * (Γ - b) := by ring
  have hdefNonneg : 0 ≤ Γ - b := sub_nonneg.mpr hbΓ.le
  have hgapPos : 0 < t * (Γ - b) := mul_pos htPos (sub_pos.mpr hbΓ)
  have hgapUpper : t * (Γ - b) ≤ Γ := by
    calc
      t * (Γ - b) ≤ 1 * (Γ - b) :=
        mul_le_mul_of_nonneg_right htLtOne.le hdefNonneg
      _ = Γ - b := one_mul _
      _ ≤ Γ := by linarith
  change 0 ≤ Γ + t * (b - Γ) ∧
    Γ + t * (b - Γ) < Γ ∧
    0 ≤ Γ - (Γ + t * (b - Γ)) ∧
    Γ - (Γ + t * (b - Γ)) ≤ ((D + 2 * Γ) / (D + 4 * s)) * (Γ - b)
  exact ⟨by rw [hnextEq]; exact sub_nonneg.mpr hgapUpper,
    by rw [hnextEq]; exact sub_lt_self _ hgapPos,
    by rw [hgap]; exact mul_nonneg htPos.le hdefNonneg,
    by rw [hgap]; exact mul_le_mul_of_nonneg_right htLeQ hdefNonneg⟩

/-- The literal Campanato exponent recurrence stays below its limit, its
deficit contracts geometrically, and every smaller target exponent is reached. -/
theorem campanato_bootstrap_exponents_converge
    {D s Γ : ℝ} (hD : 0 < D) (hs : 0 < s) (hΓ : 0 < Γ)
    (hΓs : Γ < 2 * s) :
    let q : ℝ := (D + 2 * Γ) / (D + 4 * s)
    let β : ℕ → ℝ := Nat.rec 0 (fun _ b =>
      Γ + ((D + 2 * Γ) / (D + 4 * s + 2 * Γ - 2 * b)) * (b - Γ))
    0 < q ∧ q < 1 ∧
    (∀ n : ℕ, 0 ≤ β n ∧ β n < Γ ∧ 0 ≤ Γ - β n ∧
      Γ - β n ≤ Γ * q ^ n) ∧
    Tendsto β atTop (nhds Γ) ∧
    ∀ target : ℝ, target < Γ → ∃ N : ℕ, target < β N := by
  let q : ℝ := (D + 2 * Γ) / (D + 4 * s)
  let β : ℕ → ℝ := Nat.rec 0 (fun _ b =>
    Γ + ((D + 2 * Γ) / (D + 4 * s + 2 * Γ - 2 * b)) * (b - Γ))
  change 0 < q ∧ q < 1 ∧
    (∀ n : ℕ, 0 ≤ β n ∧ β n < Γ ∧ 0 ≤ Γ - β n ∧
      Γ - β n ≤ Γ * q ^ n) ∧
    Tendsto β atTop (nhds Γ) ∧
    ∀ target : ℝ, target < Γ → ∃ N : ℕ, target < β N
  have hbasePos : 0 < D + 4 * s := add_pos hD (mul_pos (by norm_num) hs)
  have hnumPos : 0 < D + 2 * Γ := add_pos hD (mul_pos (by norm_num) hΓ)
  have hnumLt : D + 2 * Γ < D + 4 * s := by nlinarith only [hΓs]
  have hq : 0 < q ∧ q < 1 := by
    constructor
    · dsimp [q]
      exact div_pos hnumPos hbasePos
    · dsimp [q]
      exact (div_lt_one hbasePos).2 hnumLt
  have hseq : ∀ n : ℕ,
      0 ≤ β n ∧ β n < Γ ∧ 0 ≤ Γ - β n ∧ Γ - β n ≤ Γ * q ^ n := by
    intro n
    induction n with
    | zero =>
        change 0 ≤ 0 ∧ 0 < Γ ∧ 0 ≤ Γ - 0 ∧ Γ - 0 ≤ Γ * q ^ 0
        exact ⟨le_rfl, hΓ, by linarith, by simp⟩
    | succ n ih =>
        have hstep := campanato_exponent_step hD hs hΓ hΓs ih.1 ih.2.1
        have hstep' :
            0 ≤ β (n + 1) ∧ β (n + 1) < Γ ∧
            0 ≤ Γ - β (n + 1) ∧
            Γ - β (n + 1) ≤ q * (Γ - β n) := by
          simpa only [β, q] using hstep
        have hgeometric : Γ - β (n + 1) ≤ Γ * q ^ (n + 1) := by
          calc
            Γ - β (n + 1) ≤ q * (Γ - β n) := hstep'.2.2.2
            _ ≤ q * (Γ * q ^ n) :=
              mul_le_mul_of_nonneg_left ih.2.2.2 hq.1.le
            _ = Γ * q ^ (n + 1) := by rw [pow_succ]; ring
        exact ⟨hstep'.1, hstep'.2.1, hstep'.2.2.1, hgeometric⟩
  have hqpow : Tendsto (fun n : ℕ => q ^ n) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hq.1.le hq.2
  have hgapUpper : Tendsto (fun n : ℕ => Γ * q ^ n) atTop (nhds 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul hqpow
  have hgapTendsto : Tendsto (fun n : ℕ => Γ - β n) atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hgapUpper
      (fun n => (hseq n).2.2.1) (fun n => (hseq n).2.2.2)
  have hβTendsto : Tendsto β atTop (nhds Γ) := by
    have haux : Tendsto (fun n : ℕ => Γ - (Γ - β n)) atTop (nhds (Γ - 0)) :=
      tendsto_const_nhds.sub hgapTendsto
    have heq : (fun n : ℕ => Γ - (Γ - β n)) = β := by
      funext n
      ring
    rw [heq] at haux
    simpa only [sub_zero] using haux
  refine ⟨hq.1, hq.2, hseq, hβTendsto, ?_⟩
  intro target htarget
  have hneighborhood : Set.Ioi target ∈ nhds Γ := Ioi_mem_nhds htarget
  have heventually : ∀ᶠ n : ℕ in atTop, target < β n :=
    hβTendsto.eventually hneighborhood
  exact heventually.exists

end MathLeanDirichletHeatKernelBounds.Internal

end
