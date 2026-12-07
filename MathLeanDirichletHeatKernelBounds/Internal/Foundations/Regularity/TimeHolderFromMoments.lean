/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Order.Interval.Set.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Time Hölder regularity from scale-indexed spatial moment and increment bounds. See the gluing
step in `Byun2023-main.tex`, lines 1491–1656. -/

@[expose] public section

namespace MathLeanDirichletHeatKernelBounds.Internal

/-- If every positive scale has a moment with a positive mass lower bound, a
pointwise comparison to `mass * F`, and a time increment estimate, then the
scale `|t-q|^(1/(2*s))` gives the stated time-Hölder estimate for `F`.

All constants are fixed before `F` and the moment witnesses. The moment data
are stated directly here rather than hidden in a theorem-shaped proposition.
-/
theorem time_holder_of_scaled_moment_bounds
    {s alpha d cd H E rmax TAU : ℝ}
    (hs : 0 < s) (halpha : 0 < alpha) (hcd : 0 < cd)
    (_hH : 0 ≤ H) (hE : 0 ≤ E) (hrmax : 0 < rmax)
    (_hTAU : 0 < TAU) (hTAUmax : TAU ≤ rmax ^ (2 * s))
    (F : Set.Ioc (-TAU) (0 : ℝ) → ℝ)
    (hmom : ∀ (r : ℝ), 0 < r → r ≤ rmax →
      ∃ mass : ℝ, ∃ m : Set.Ioc (-TAU) (0 : ℝ) → ℝ,
        cd * r ^ d ≤ mass ∧
        (∀ t : Set.Ioc (-TAU) (0 : ℝ),
          |m t - mass * F t| ≤ H * r ^ alpha * mass) ∧
        (∀ t q : Set.Ioc (-TAU) (0 : ℝ),
          |m t - m q| ≤ E * |(t : ℝ) - (q : ℝ)| *
            r ^ (d + alpha - 2 * s))) :
    ∀ t q : Set.Ioc (-TAU) (0 : ℝ),
      |F t - F q| ≤ (2 * H + E / cd) *
        |(t : ℝ) - (q : ℝ)| ^ (alpha / (2 * s)) := by
  intro t q
  by_cases htq : t = q
  · subst q
    have htimeExp : 0 < alpha / (2 * s) :=
      div_pos halpha (mul_pos two_pos hs)
    simp only [sub_self, abs_zero, Real.zero_rpow htimeExp.ne', mul_zero]
    exact le_rfl
  · let δ : ℝ := |(t : ℝ) - (q : ℝ)|
    have hδpos : 0 < δ := by
      dsimp [δ]
      apply abs_pos.mpr
      intro h
      apply htq
      exact Subtype.ext (sub_eq_zero.mp h)
    have hδle : δ ≤ TAU := by
      dsimp [δ]
      rw [abs_le]
      constructor
      · linarith [t.property.1, q.property.2]
      · linarith [t.property.2, q.property.1]
    let r : ℝ := δ ^ (1 / (2 * s))
    have hr : 0 < r := by
      dsimp [r]
      exact Real.rpow_pos_of_pos hδpos _
    have htwoS : 0 < 2 * s := by positivity
    have hrpow : r ^ (2 * s) = δ := by
      dsimp [r]
      rw [← Real.rpow_mul (le_of_lt hδpos) (1 / (2 * s)) (2 * s)]
      rw [show (1 / (2 * s)) * (2 * s) = 1 by
        rw [one_div, inv_mul_cancel₀ htwoS.ne']]
      rw [Real.rpow_one]
    have hrle : r ≤ rmax := by
      apply (Real.rpow_le_rpow_iff (le_of_lt hr) (le_of_lt hrmax) htwoS).mp
      rw [hrpow]
      exact hδle.trans hTAUmax
    obtain ⟨mass, m, hmassLower, hpoint, hinc⟩ := hmom r hr hrle
    have hmass : 0 < mass :=
      lt_of_lt_of_le (mul_pos hcd (Real.rpow_pos_of_pos hr d)) hmassLower
    have hpointT : |mass * F t - m t| ≤ H * r ^ alpha * mass := by
      rw [abs_sub_comm]
      exact hpoint t
    have hpointQ : |m q - mass * F q| ≤ H * r ^ alpha * mass := hpoint q
    have hincrement : |m t - m q| ≤ E * δ * r ^ (d + alpha - 2 * s) := by
      simpa only [δ] using hinc t q
    have hrpowerSplit :
        δ * r ^ (d + alpha - 2 * s) = r ^ d * r ^ alpha := by
      calc
        δ * r ^ (d + alpha - 2 * s) =
            r ^ (2 * s) * r ^ (d + alpha - 2 * s) := by rw [hrpow]
        _ = r ^ ((2 * s) + (d + alpha - 2 * s)) :=
          (Real.rpow_add hr (2 * s) (d + alpha - 2 * s)).symm
        _ = r ^ (d + alpha) := by
          congr 1
          ring
        _ = r ^ d * r ^ alpha := Real.rpow_add hr d alpha
    have hrdMass : r ^ d ≤ mass / cd := by
      rw [le_div_iff₀ hcd]
      calc
        r ^ d * cd = cd * r ^ d := mul_comm _ _
        _ ≤ mass := hmassLower
    have hErMass : E * r ^ d ≤ (E / cd) * mass := by
      calc
        E * r ^ d ≤ E * (mass / cd) := mul_le_mul_of_nonneg_left hrdMass hE
        _ = (E / cd) * mass := by ring
    have hscaledIncrement :
        E * δ * r ^ (d + alpha - 2 * s) ≤ (E / cd) * mass * r ^ alpha := by
      calc
        E * δ * r ^ (d + alpha - 2 * s) =
            E * (δ * r ^ (d + alpha - 2 * s)) := by ring
        _ = E * (r ^ d * r ^ alpha) := by rw [hrpowerSplit]
        _ = (E * r ^ d) * r ^ alpha := by ring
        _ ≤ ((E / cd) * mass) * r ^ alpha :=
          mul_le_mul_of_nonneg_right hErMass (Real.rpow_nonneg hr.le _)
        _ = (E / cd) * mass * r ^ alpha := by ring
    have htriangle (a b c : ℝ) : |a - c| ≤ |a - b| + |b - c| := by
      calc
        |a - c| = |(a - b) + (b - c)| := by congr 1; ring
        _ ≤ |a - b| + |b - c| := abs_add_le _ _
    have hmassTriangle :
        mass * |F t - F q| ≤
          |mass * F t - m t| + |m t - m q| + |m q - mass * F q| := by
      calc
        mass * |F t - F q| = |mass * F t - mass * F q| := by
          rw [← mul_sub, abs_mul, abs_of_pos hmass]
        _ ≤ |mass * F t - m t| + |m t - mass * F q| := htriangle _ _ _
        _ ≤ |mass * F t - m t| +
              (|m t - m q| + |m q - mass * F q|) :=
          add_le_add le_rfl (htriangle _ _ _)
        _ = |mass * F t - m t| + |m t - m q| +
              |m q - mass * F q| := by ring
    have hsum :
        |mass * F t - m t| + |m t - m q| + |m q - mass * F q| ≤
          H * r ^ alpha * mass +
            ((E / cd) * mass * r ^ alpha + H * r ^ alpha * mass) := by
      calc
        _ = |mass * F t - m t| +
              (|m t - m q| + |m q - mass * F q|) := by ring
        _ ≤ |mass * F t - m t| +
              (E * δ * r ^ (d + alpha - 2 * s) + H * r ^ alpha * mass) :=
          add_le_add le_rfl (add_le_add hincrement hpointQ)
        _ ≤ H * r ^ alpha * mass +
              ((E / cd) * mass * r ^ alpha + H * r ^ alpha * mass) :=
          add_le_add hpointT (add_le_add hscaledIncrement le_rfl)
    have hmassBound :
        mass * |F t - F q| ≤ mass * (2 * H + E / cd) * r ^ alpha := by
      calc
        mass * |F t - F q| ≤
            |mass * F t - m t| + |m t - m q| +
              |m q - mass * F q| := hmassTriangle
        _ = |mass * F t - m t| +
              (|m t - m q| + |m q - mass * F q|) := by ring
        _ ≤ H * r ^ alpha * mass +
              ((E / cd) * mass * r ^ alpha + H * r ^ alpha * mass) := by
          simpa only [add_assoc] using hsum
        _ = mass * (2 * H + E / cd) * r ^ alpha := by ring
    have hcancelMul :
        |F t - F q| * mass ≤ ((2 * H + E / cd) * r ^ alpha) * mass := by
      calc
        |F t - F q| * mass = mass * |F t - F q| := by ring
        _ ≤ mass * (2 * H + E / cd) * r ^ alpha := hmassBound
        _ = ((2 * H + E / cd) * r ^ alpha) * mass := by ring
    have hcancel : |F t - F q| ≤ (2 * H + E / cd) * r ^ alpha :=
      (mul_le_mul_iff_left₀ hmass).mp hcancelMul
    have hfinalPower : r ^ alpha = δ ^ (alpha / (2 * s)) := by
      dsimp [r]
      rw [← Real.rpow_mul (le_of_lt hδpos) (1 / (2 * s)) alpha]
      congr 1
      ring
    rw [hfinalPower] at hcancel
    exact hcancel

end MathLeanDirichletHeatKernelBounds.Internal
