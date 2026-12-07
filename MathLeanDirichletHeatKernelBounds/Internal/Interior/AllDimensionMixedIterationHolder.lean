/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Basic
import MathLeanDirichletHeatKernelBounds.Internal.Interior.AllDimensionMixedIterationExponents
public import Mathlib.Basic.Real.ConjExponents
import Mathlib.Tactic.Linarith

/-! Mixed iteration exponents and Hölder triples for a finite spatial conjugate in every positive
dimension. -/

@[expose] public section

open MathLeanDirichletHeatKernelBounds.Internal
open scoped ENNReal

namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

/-- The literal mixed iteration exponents are finite extended hats, and their
tilde companions form Holder triples with the original Holder conjugates.
Input exponents may be infinite, including both at once. The explicit
restriction `1 < r` excludes the separate supercritical spatial endpoint
`r = 1`; this helper does not close the general forcing argument. -/
theorem all_dimension_strict_mixed_iteration_holder_exponents
    (D s : ℝ) (hs : 0 < s) (hD : 0 < D)
    (q r q' r' : ℝ≥0∞)
    [ENNReal.HolderConjugate q q'] [ENNReal.HolderConjugate r r']
    (hr : 1 < r)
    (hgap : 2 * s * invExponent q + D * invExponent r < 2 * s) :
    let α : ℝ := invExponent q
    let β : ℝ := invExponent r
    let κ : ℝ := (2 * s - 2 * s * α - D * β) / D
    let Q0 : ℝ := 2 * (1 + κ) / (1 - α)
    let P0 : ℝ := 2 * (1 + κ) / (1 - β)
    let U0 : ℝ := Q0 / (1 + 2 * κ)
    let V0 : ℝ := P0 / (1 + 2 * κ)
    let Q : ℝ≥0∞ := ENNReal.ofReal Q0
    let P : ℝ≥0∞ := ENNReal.ofReal P0
    let U : ℝ≥0∞ := ENNReal.ofReal U0
    let V : ℝ≥0∞ := ENNReal.ofReal V0
    0 < κ ∧ q' < ∞ ∧ r' < ∞ ∧
      2 < Q ∧ Q < ∞ ∧ 2 < P ∧ P < ∞ ∧
      1 < U ∧ U < ∞ ∧ 1 < V ∧ V < ∞ ∧
      D * invExponent P + 2 * s * invExponent Q = D / 2 ∧
      ENNReal.HolderTriple Q U q' ∧ ENNReal.HolderTriple P V r' := by
  let α : ℝ := invExponent q
  let β : ℝ := invExponent r
  let κ : ℝ := (2 * s - 2 * s * α - D * β) / D
  let Q0 : ℝ := 2 * (1 + κ) / (1 - α)
  let P0 : ℝ := 2 * (1 + κ) / (1 - β)
  let U0 : ℝ := Q0 / (1 + 2 * κ)
  let V0 : ℝ := P0 / (1 + 2 * κ)
  let Q : ℝ≥0∞ := ENNReal.ofReal Q0
  let P : ℝ≥0∞ := ENNReal.ofReal P0
  let U : ℝ≥0∞ := ENNReal.ofReal U0
  let V : ℝ≥0∞ := ENNReal.ofReal V0
  change 0 < κ ∧ q' < ∞ ∧ r' < ∞ ∧
    2 < Q ∧ Q < ∞ ∧ 2 < P ∧ P < ∞ ∧
    1 < U ∧ U < ∞ ∧ 1 < V ∧ V < ∞ ∧
    D * invExponent P + 2 * s * invExponent Q = D / 2 ∧
    ENNReal.HolderTriple Q U q' ∧ ENNReal.HolderTriple P V r'
  have hα : 0 ≤ α := by
    dsimp [α]
    exact ENNReal.toReal_nonneg
  have hβ : 0 ≤ β := by
    dsimp [β]
    exact ENNReal.toReal_nonneg
  have hrne : r ≠ 0 := ne_of_gt (zero_lt_one.trans_le
    (ENNReal.HolderConjugate.one_le r r'))
  have hβlt : β < 1 := by
    have hinv : r⁻¹ < (1 : ℝ≥0∞) := ENNReal.inv_lt_one.mpr hr
    have hreal := (ENNReal.toReal_lt_toReal
      (ENNReal.inv_ne_top.mpr hrne) ENNReal.one_ne_top).2 hinv
    simpa only [β, invExponent, ENNReal.toReal_one] using hreal
  have hgapReal : 2 * s * α + D * β < 2 * s := by
    simpa only [α, β] using hgap
  have hnum := all_dimension_strict_mixed_iteration_exponents
    D s α β hs hD hα hβ hβlt hgapReal
  change 0 < κ ∧ κ ≤ 2 * s / D ∧ 0 < 1 - α ∧ 0 < 1 - β ∧
    2 < Q0 ∧ 2 < P0 ∧
    1 < U0 ∧ 1 < V0 ∧ D / P0 + 2 * s / Q0 = D / 2 ∧
    α + 1 / U0 + 1 / Q0 = 1 ∧ β + 1 / V0 + 1 / P0 = 1 at hnum
  rcases hnum with
    ⟨hκpos, _hκbound, hαpos, hβpos, hQ0gt, hP0gt,
      hU0gt, hV0gt, hline, htimeTriple, hspaceTriple⟩
  have hQ0pos : 0 < Q0 := lt_trans zero_lt_two hQ0gt
  have hP0pos : 0 < P0 := lt_trans zero_lt_two hP0gt
  have hU0pos : 0 < U0 := lt_trans zero_lt_one hU0gt
  have hV0pos : 0 < V0 := lt_trans zero_lt_one hV0gt
  have hconj (a b : ℝ≥0∞) [ENNReal.HolderConjugate a b] :
      invExponent b = 1 - invExponent a := by
    have ha : a ≠ 0 := ne_of_gt (zero_lt_one.trans_le
      (ENNReal.HolderConjugate.one_le a b))
    have hb : b ≠ 0 := ne_of_gt (zero_lt_one.trans_le
      (ENNReal.HolderConjugate.one_le b a))
    have h := congrArg ENNReal.toReal
      (ENNReal.HolderTriple.inv_add_inv_eq_inv a b 1)
    rw [ENNReal.toReal_add (ENNReal.inv_ne_top.mpr ha)
      (ENNReal.inv_ne_top.mpr hb)] at h
    simp only [inv_one, ENNReal.toReal_one] at h
    dsimp [invExponent]
    linarith only [h]
  have hq'Inv : invExponent q' = 1 - α := hconj q q'
  have hr'Inv : invExponent r' = 1 - β := hconj r r'
  have hq'neTop : q' ≠ ∞ := by
    intro htop
    rw [htop, invExponent_top] at hq'Inv
    linarith only [hαpos, hq'Inv]
  have hr'neTop : r' ≠ ∞ := by
    intro htop
    rw [htop, invExponent_top] at hr'Inv
    linarith only [hβpos, hr'Inv]
  have hq'finite : q' < ∞ := lt_top_iff_ne_top.mpr hq'neTop
  have hr'finite : r' < ∞ := lt_top_iff_ne_top.mpr hr'neTop
  have htimeReal : Real.HolderTriple Q0 U0 q'.toReal := by
    refine ⟨?_, hQ0pos, hU0pos⟩
    calc
      Q0⁻¹ + U0⁻¹ = 1 / Q0 + 1 / U0 := by
        rw [← one_div Q0, ← one_div U0]
      _ = 1 - α := by linarith only [htimeTriple]
      _ = invExponent q' := hq'Inv.symm
      _ = q'.toReal⁻¹ := by
        dsimp [invExponent]
        exact ENNReal.toReal_inv q'
  have hspaceReal : Real.HolderTriple P0 V0 r'.toReal := by
    refine ⟨?_, hP0pos, hV0pos⟩
    calc
      P0⁻¹ + V0⁻¹ = 1 / P0 + 1 / V0 := by
        rw [← one_div P0, ← one_div V0]
      _ = 1 - β := by linarith only [hspaceTriple]
      _ = invExponent r' := hr'Inv.symm
      _ = r'.toReal⁻¹ := by
        dsimp [invExponent]
        exact ENNReal.toReal_inv r'
  have htimeHolder : ENNReal.HolderTriple Q U q' := by
    simpa only [Q, U, ENNReal.ofReal_toReal hq'neTop] using
      htimeReal.ennrealOfReal
  have hspaceHolder : ENNReal.HolderTriple P V r' := by
    simpa only [P, V, ENNReal.ofReal_toReal hr'neTop] using
      hspaceReal.ennrealOfReal
  have hQgt : 2 < Q := by
    simpa only [Q, ENNReal.ofReal_ofNat] using
      (ENNReal.ofReal_lt_ofReal_iff hQ0pos).2 hQ0gt
  have hPgt : 2 < P := by
    simpa only [P, ENNReal.ofReal_ofNat] using
      (ENNReal.ofReal_lt_ofReal_iff hP0pos).2 hP0gt
  have hUgt : 1 < U := by
    simpa only [U, ENNReal.ofReal_one] using
      (ENNReal.ofReal_lt_ofReal_iff hU0pos).2 hU0gt
  have hVgt : 1 < V := by
    simpa only [V, ENNReal.ofReal_one] using
      (ENNReal.ofReal_lt_ofReal_iff hV0pos).2 hV0gt
  have hQfinite : Q < ∞ := by
    change ENNReal.ofReal Q0 < ∞
    exact ENNReal.ofReal_lt_top
  have hPfinite : P < ∞ := by
    change ENNReal.ofReal P0 < ∞
    exact ENNReal.ofReal_lt_top
  have hUfinite : U < ∞ := by
    change ENNReal.ofReal U0 < ∞
    exact ENNReal.ofReal_lt_top
  have hVfinite : V < ∞ := by
    change ENNReal.ofReal V0 < ∞
    exact ENNReal.ofReal_lt_top
  have hInvOfReal (x : ℝ) (hx : 0 < x) :
      invExponent (ENNReal.ofReal x) = 1 / x := by
    dsimp [invExponent]
    rw [← ENNReal.ofReal_inv_of_pos hx,
      ENNReal.toReal_ofReal (inv_nonneg.2 hx.le)]
    exact (one_div x).symm
  have hInvQ : invExponent Q = 1 / Q0 := by
    simpa only [Q] using hInvOfReal Q0 hQ0pos
  have hInvP : invExponent P = 1 / P0 := by
    simpa only [P] using hInvOfReal P0 hP0pos
  have hcritical : D * invExponent P + 2 * s * invExponent Q = D / 2 := by
    rw [hInvP, hInvQ]
    simpa only [div_eq_mul_inv, one_div, one_mul] using hline
  exact ⟨hκpos, hq'finite, hr'finite, hQgt, hQfinite, hPgt, hPfinite,
    hUgt, hUfinite, hVgt, hVfinite, hcritical,
    htimeHolder, hspaceHolder⟩

end MathLeanDirichletHeatKernelBounds.Internal.Interior
