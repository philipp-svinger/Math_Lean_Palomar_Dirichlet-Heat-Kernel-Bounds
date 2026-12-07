/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Interior.AllDimensionMixedIterationHolder
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Identities for the mixed iteration exponents with finite spatial conjugate in every positive
dimension. -/

@[expose] public section

open MathLeanDirichletHeatKernelBounds.Internal
open scoped ENNReal

namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

private theorem all_dimension_holderConjugate_invExponent
    (x y : ℝ≥0∞) [ENNReal.HolderConjugate x y] :
    invExponent y = 1 - invExponent x := by
  have hx : x ≠ 0 := ne_of_gt (zero_lt_one.trans_le
    (ENNReal.HolderConjugate.one_le x y))
  have hy : y ≠ 0 := ne_of_gt (zero_lt_one.trans_le
    (ENNReal.HolderConjugate.one_le y x))
  have h := congrArg ENNReal.toReal
    (ENNReal.HolderTriple.inv_add_inv_eq_inv x y 1)
  rw [ENNReal.toReal_add (ENNReal.inv_ne_top.mpr hx)
    (ENNReal.inv_ne_top.mpr hy)] at h
  simp only [inv_one, ENNReal.toReal_one] at h
  dsimp [invExponent]
  linarith only [h]

/-- The scaled iteration exponents are related by the common hat factor and conjugacy. The source
exponents may both be infinite. The spatial conjugate calculation uses `1 < r`. -/
theorem all_dimension_strict_mixed_iteration_holder_identities
    (D s : ℝ) (hs : 0 < s) (hD : 0 < D)
    (q r q' r' : ℝ≥0∞)
    [ENNReal.HolderConjugate q q'] [ENNReal.HolderConjugate r r']
    (hr : 1 < r)
    (hgap : 2 * s * invExponent q + D * invExponent r < 2 * s) :
    let α : ℝ := invExponent q
    let β : ℝ := invExponent r
    let κ : ℝ := (2 * s - 2 * s * α - D * β) / D
    let c : ℝ := 2 * (1 + κ)
    let a : ℝ := 1 + 2 * κ
    let Q0 : ℝ := c / (1 - α)
    let P0 : ℝ := c / (1 - β)
    let U0 : ℝ := Q0 / a
    let V0 : ℝ := P0 / a
    let Q : ℝ≥0∞ := ENNReal.ofReal Q0
    let P : ℝ≥0∞ := ENNReal.ofReal P0
    let U : ℝ≥0∞ := ENNReal.ofReal U0
    let V : ℝ≥0∞ := ENNReal.ofReal V0
    Q = q' * ENNReal.ofReal c ∧
      P = r' * ENNReal.ofReal c ∧
      U = Q / ENNReal.ofReal a ∧
      V = P / ENNReal.ofReal a := by
  let α : ℝ := invExponent q
  let β : ℝ := invExponent r
  let κ : ℝ := (2 * s - 2 * s * α - D * β) / D
  let c : ℝ := 2 * (1 + κ)
  let a : ℝ := 1 + 2 * κ
  let Q0 : ℝ := c / (1 - α)
  let P0 : ℝ := c / (1 - β)
  let U0 : ℝ := Q0 / a
  let V0 : ℝ := P0 / a
  let Q : ℝ≥0∞ := ENNReal.ofReal Q0
  let P : ℝ≥0∞ := ENNReal.ofReal P0
  let U : ℝ≥0∞ := ENNReal.ofReal U0
  let V : ℝ≥0∞ := ENNReal.ofReal V0
  change Q = q' * ENNReal.ofReal c ∧
    P = r' * ENNReal.ofReal c ∧
    U = Q / ENNReal.ofReal a ∧
    V = P / ENNReal.ofReal a
  have hfactory := all_dimension_strict_mixed_iteration_holder_exponents
    D s hs hD q r q' r' hr hgap
  rcases hfactory with ⟨hκpos, hq'finite, hr'finite, _⟩
  change 0 < κ at hκpos
  have hc : 0 < c := by
    dsimp [c]
    linarith
  have ha : 0 < a := by
    dsimp [a]
    linarith
  have hq'ne0 : q' ≠ 0 := ne_of_gt (zero_lt_one.trans_le
    (ENNReal.HolderConjugate.one_le q' q))
  have hr'ne0 : r' ≠ 0 := ne_of_gt (zero_lt_one.trans_le
    (ENNReal.HolderConjugate.one_le r' r))
  have hq'neTop : q' ≠ ∞ := lt_top_iff_ne_top.mp hq'finite
  have hr'neTop : r' ≠ ∞ := lt_top_iff_ne_top.mp hr'finite
  have hq'realpos : 0 < q'.toReal := ENNReal.toReal_pos hq'ne0 hq'neTop
  have hr'realpos : 0 < r'.toReal := ENNReal.toReal_pos hr'ne0 hr'neTop
  have hq'Inv : invExponent q' = 1 - α := by
    simpa [α] using all_dimension_holderConjugate_invExponent q q'
  have hr'Inv : invExponent r' = 1 - β := by
    simpa [β] using all_dimension_holderConjugate_invExponent r r'
  have hq'recip : q'.toReal⁻¹ = 1 - α := by
    have h := hq'Inv
    change (q'⁻¹).toReal = 1 - α at h
    simpa only [ENNReal.toReal_inv] using h
  have hr'recip : r'.toReal⁻¹ = 1 - β := by
    have h := hr'Inv
    change (r'⁻¹).toReal = 1 - β at h
    simpa only [ENNReal.toReal_inv] using h
  have hαpos : 0 < 1 - α := by
    rw [← hq'recip]
    exact inv_pos.mpr hq'realpos
  have hβpos : 0 < 1 - β := by
    rw [← hr'recip]
    exact inv_pos.mpr hr'realpos
  have hq'realvalue : q'.toReal = (1 - α)⁻¹ := by
    have h := congrArg (fun z : ℝ => z⁻¹) hq'recip
    simpa only [inv_inv] using h
  have hr'realvalue : r'.toReal = (1 - β)⁻¹ := by
    have h := congrArg (fun z : ℝ => z⁻¹) hr'recip
    simpa only [inv_inv] using h
  have hQ0 : Q0 = q'.toReal * c := by
    dsimp [Q0, c]
    rw [hq'realvalue]
    field_simp [ne_of_gt hαpos]
  have hP0 : P0 = r'.toReal * c := by
    dsimp [P0, c]
    rw [hr'realvalue]
    field_simp [ne_of_gt hβpos]
  have hq'ofReal : q' = ENNReal.ofReal q'.toReal :=
    (ENNReal.ofReal_toReal hq'neTop).symm
  have hr'ofReal : r' = ENNReal.ofReal r'.toReal :=
    (ENNReal.ofReal_toReal hr'neTop).symm
  have hQ : Q = q' * ENNReal.ofReal c := by
    calc
      Q = ENNReal.ofReal Q0 := rfl
      _ = ENNReal.ofReal (q'.toReal * c) := by rw [hQ0]
      _ = ENNReal.ofReal q'.toReal * ENNReal.ofReal c :=
        ENNReal.ofReal_mul (le_of_lt hq'realpos)
      _ = q' * ENNReal.ofReal c := by rw [← hq'ofReal]
  have hP : P = r' * ENNReal.ofReal c := by
    calc
      P = ENNReal.ofReal P0 := rfl
      _ = ENNReal.ofReal (r'.toReal * c) := by rw [hP0]
      _ = ENNReal.ofReal r'.toReal * ENNReal.ofReal c :=
        ENNReal.ofReal_mul (le_of_lt hr'realpos)
      _ = r' * ENNReal.ofReal c := by rw [← hr'ofReal]
  have hU : U = Q / ENNReal.ofReal a := by
    change ENNReal.ofReal (Q0 / a) =
      ENNReal.ofReal Q0 / ENNReal.ofReal a
    exact ENNReal.ofReal_div_of_pos (x := Q0) (y := a) ha
  have hV : V = P / ENNReal.ofReal a := by
    change ENNReal.ofReal (P0 / a) =
      ENNReal.ofReal P0 / ENNReal.ofReal a
    exact ENNReal.ofReal_div_of_pos (x := P0) (y := a) ha
  exact ⟨hQ, hP, hU, hV⟩

end MathLeanDirichletHeatKernelBounds.Internal.Interior
