/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Literal critical, dual, and tilde exponents for the mixed iteration. -/

@[expose] public section

namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

/-- Under the strict mixed forcing gap, the literal Byun hats (with this
project's time and space axes) and their tilde exponents satisfy the critical
line and both triple-Hölder identities. Zero input reciprocals are allowed. -/
theorem strict_mixed_iteration_exponents
    (D s α β : ℝ)
    (hs : 0 < s) (hD : 2 * s < D)
    (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hgap : 2 * s * α + D * β < 2 * s) :
    let κ : ℝ := (2 * s - 2 * s * α - D * β) / D
    let Q : ℝ := 2 * (1 + κ) / (1 - α)
    let P : ℝ := 2 * (1 + κ) / (1 - β)
    let U : ℝ := Q / (1 + 2 * κ)
    let V : ℝ := P / (1 + 2 * κ)
    0 < κ ∧ κ ≤ 2 * s / D ∧ 0 < 1 - α ∧ 0 < 1 - β ∧
      2 < Q ∧ 2 < P ∧ P ≤ 2 * D / (D - 2 * s) ∧
      1 < U ∧ 1 < V ∧ D / P + 2 * s / Q = D / 2 ∧
      α + 1 / U + 1 / Q = 1 ∧ β + 1 / V + 1 / P = 1 := by
  let κ : ℝ := (2 * s - 2 * s * α - D * β) / D
  let Q : ℝ := 2 * (1 + κ) / (1 - α)
  let P : ℝ := 2 * (1 + κ) / (1 - β)
  let U : ℝ := Q / (1 + 2 * κ)
  let V : ℝ := P / (1 + 2 * κ)
  change 0 < κ ∧ κ ≤ 2 * s / D ∧ 0 < 1 - α ∧ 0 < 1 - β ∧
    2 < Q ∧ 2 < P ∧ P ≤ 2 * D / (D - 2 * s) ∧
    1 < U ∧ 1 < V ∧ D / P + 2 * s / Q = D / 2 ∧
    α + 1 / U + 1 / Q = 1 ∧ β + 1 / V + 1 / P = 1
  have hs2 : 0 < 2 * s := mul_pos zero_lt_two hs
  have hDpos : 0 < D := lt_trans hs2 hD
  have hDminus : 0 < D - 2 * s := sub_pos.mpr hD
  have hsa : 0 ≤ 2 * s * α := mul_nonneg hs2.le hα
  have hDbeta : 0 ≤ D * β := mul_nonneg hDpos.le hβ
  have hgapNumer : 0 < 2 * s - 2 * s * α - D * β := by
    linarith only [hgap]
  have hκpos : 0 < κ := by
    dsimp [κ]
    exact div_pos hgapNumer hDpos
  have hκbound : κ ≤ 2 * s / D := by
    apply div_le_div_of_nonneg_right _ hDpos.le
    linarith only [hsa, hDbeta]
  have hAprod : 2 * s * α < 2 * s := by
    linarith only [hgap, hDbeta]
  have hBprod : D * β < 2 * s := by
    linarith only [hgap, hsa]
  have hαlt : α < 1 := by
    by_contra hnot
    have hge : 1 ≤ α := le_of_not_gt hnot
    have hprod := mul_nonneg hs2.le (sub_nonneg.mpr hge)
    nlinarith only [hAprod, hprod]
  have hβlt : β < 1 := by
    by_contra hnot
    have hge : 1 ≤ β := le_of_not_gt hnot
    have hprod := mul_nonneg hDpos.le (sub_nonneg.mpr hge)
    linarith only [hD, hBprod, hprod]
  have hαpos : 0 < 1 - α := sub_pos.mpr hαlt
  have hβpos : 0 < 1 - β := sub_pos.mpr hβlt
  have hκone : 0 < 1 + κ := by linarith
  have hκtwo : 0 < 1 + 2 * κ := by linarith
  have hhatnum : 0 < 2 * (1 + κ) := mul_pos zero_lt_two hκone
  have hκeq : D * κ = 2 * s - 2 * s * α - D * β := by
    dsimp [κ]
    field_simp [ne_of_gt hDpos]
  have h2sκ : 0 ≤ 2 * s * κ := mul_nonneg hs2.le hκpos.le
  have hQgt : 2 < Q := by
    dsimp [Q]
    rw [lt_div_iff₀ hαpos]
    linarith only [hκpos, hα]
  have hPgt : 2 < P := by
    dsimp [P]
    rw [lt_div_iff₀ hβpos]
    linarith only [hκpos, hβ]
  have hPbound : P ≤ 2 * D / (D - 2 * s) := by
    dsimp [P]
    apply (div_le_div_iff₀ hβpos hDminus).2
    nlinarith only [hκeq, hsa, h2sκ]
  have hQabove : 1 + 2 * κ < Q := by
    dsimp [Q]
    rw [lt_div_iff₀ hαpos]
    nlinarith only [hα, hκpos]
  have hPabove : 1 + 2 * κ < P := by
    dsimp [P]
    rw [lt_div_iff₀ hβpos]
    nlinarith only [hβ, hκpos]
  have hUgt : 1 < U := by
    dsimp [U]
    exact (lt_div_iff₀ hκtwo).2 (by simpa only [one_mul] using hQabove)
  have hVgt : 1 < V := by
    dsimp [V]
    exact (lt_div_iff₀ hκtwo).2 (by simpa only [one_mul] using hPabove)
  have hline : D / P + 2 * s / Q = D / 2 := by
    dsimp [P, Q]
    field_simp [ne_of_gt hαpos, ne_of_gt hβpos, ne_of_gt hκone,
      ne_of_gt hhatnum]
    nlinarith only [hκeq]
  have htimeTriple : α + 1 / U + 1 / Q = 1 := by
    dsimp [U, Q]
    field_simp [ne_of_gt hαpos, ne_of_gt hκone, ne_of_gt hκtwo,
      ne_of_gt hhatnum]
    ring
  have hspaceTriple : β + 1 / V + 1 / P = 1 := by
    dsimp [V, P]
    field_simp [ne_of_gt hβpos, ne_of_gt hκone, ne_of_gt hκtwo,
      ne_of_gt hhatnum]
    ring
  exact ⟨hκpos, hκbound, hαpos, hβpos, hQgt, hPgt, hPbound,
    hUgt, hVgt, hline, htimeTriple, hspaceTriple⟩

end MathLeanDirichletHeatKernelBounds.Internal.Interior
