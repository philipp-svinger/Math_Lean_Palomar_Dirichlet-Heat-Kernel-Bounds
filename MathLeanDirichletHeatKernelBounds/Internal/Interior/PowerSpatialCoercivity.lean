/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Interior.PowerCutoffAlgebra

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Pointwise coercivity for signed powers and their cutoff errors. -/

public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

private theorem cutoff_product_power_square_lower (a b tauA tauB : ℝ)
    (_htauA : 0 ≤ tauA) (_htauB : 0 ≤ tauB) :
    (min tauA tauB) ^ 2 * (a - b) ^ 2 ≥
      (1 / 2 : ℝ) * (tauA * a - tauB * b) ^ 2 -
        (tauA - tauB) ^ 2 * (a ^ 2 + b ^ 2) := by
  by_cases h : tauA ≤ tauB
  · rw [min_eq_left h]
    let X := tauA * (a - b)
    let Y := (tauB - tauA) * b
    have hId : tauA * a - tauB * b = X - Y := by dsimp [X, Y]; ring
    have hsq : (X - Y) ^ 2 ≤ 2 * X ^ 2 + 2 * Y ^ 2 := by
      nlinarith only [sq_nonneg (X + Y)]
    have hY : Y ^ 2 ≤ (tauB - tauA) ^ 2 * (a ^ 2 + b ^ 2) := by
      dsimp [Y]
      have hδ : 0 ≤ (tauB - tauA) ^ 2 := sq_nonneg _
      have hb : b ^ 2 ≤ a ^ 2 + b ^ 2 := le_add_of_nonneg_left (sq_nonneg a)
      have hprod := mul_le_mul_of_nonneg_left hb hδ
      nlinarith only [hprod]
    rw [← hId] at hsq
    dsimp only [X, Y] at hsq hY
    nlinarith only [hsq, hY]
  · have h' : tauB ≤ tauA := le_of_not_ge h
    rw [min_eq_right h']
    let X := tauB * (a - b)
    let Y := (tauA - tauB) * a
    have hId : tauA * a - tauB * b = X + Y := by dsimp [X, Y]; ring
    have hsq : (X + Y) ^ 2 ≤ 2 * X ^ 2 + 2 * Y ^ 2 := by
      nlinarith only [sq_nonneg (X - Y)]
    have hY : Y ^ 2 ≤ (tauA - tauB) ^ 2 * (a ^ 2 + b ^ 2) := by
      dsimp [Y]
      have hδ : 0 ≤ (tauA - tauB) ^ 2 := sq_nonneg _
      have ha : a ^ 2 ≤ a ^ 2 + b ^ 2 := le_add_of_nonneg_right (sq_nonneg b)
      have hprod := mul_le_mul_of_nonneg_left ha hδ
      nlinarith only [hprod]
    rw [← hId] at hsq
    dsimp only [X, Y] at hsq hY
    nlinarith only [hsq, hY]

theorem power_cutoff_product_coercivity (a b theta tauA tauB : ℝ)
    (ha : 0 < a) (hb : 0 < b) (htauA : 0 ≤ tauA) (htauB : 0 ≤ tauB)
    (htheta : theta < 1) (htheta0 : theta ≠ 0) :
    ((1 - theta) / theta ^ 2) *
        (tauA * a ^ (theta / 2) - tauB * b ^ (theta / 2)) ^ 2 ≤
      -(a - b) * (tauA ^ 2 * a ^ (theta - 1) - tauB ^ 2 * b ^ (theta - 1)) +
        (2 * ((1 - theta) / theta ^ 2) + 1 + 2 / (1 - theta)) *
          (tauA - tauB) ^ 2 * (a ^ theta + b ^ theta) := by
  let q := (1 - theta) / theta ^ 2
  let B := 1 + 2 / (1 - theta)
  have hq : 0 < q := by
    dsimp [q]
    exact div_pos (sub_pos.mpr htheta) (sq_pos_of_ne_zero htheta0)
  have hmain : powerCutoffMainCoeff theta = 2 * q := by
    simp only [powerCutoffMainCoeff, ite_eq_right htheta0]
    dsimp [q]
    ring
  have hcoerc := power_cutoff_coercivity a b theta tauA tauB
    ha hb htauA htauB htheta
  rw [hmain] at hcoerc
  have hprod := cutoff_product_power_square_lower
    (a ^ (theta / 2)) (b ^ (theta / 2)) tauA tauB htauA htauB
  have hpowA : (a ^ (theta / 2)) ^ 2 = a ^ theta := by
    calc
      _ = a ^ ((theta / 2) * 2) :=
        (Real.rpow_mul_natCast (le_of_lt ha) (theta / 2) 2).symm
      _ = _ := by congr 1; ring
  have hpowB : (b ^ (theta / 2)) ^ 2 = b ^ theta := by
    calc
      _ = b ^ ((theta / 2) * 2) :=
        (Real.rpow_mul_natCast (le_of_lt hb) (theta / 2) 2).symm
      _ = _ := by congr 1; ring
  have hscaled := mul_le_mul_of_nonneg_left hprod (by positivity : 0 ≤ 2 * q)
  have hpowA' : a * a ^ (theta - 1) = a ^ theta := by
    calc
      _ = a ^ 1 * a ^ (theta - 1) := by rw [Real.rpow_one]
      _ = a ^ (1 + (theta - 1)) := (Real.rpow_add ha _ _).symm
      _ = _ := by congr 1; ring
  have hpowB' : b * b ^ (theta - 1) = b ^ theta := by
    calc
      _ = b ^ 1 * b ^ (theta - 1) := by rw [Real.rpow_one]
      _ = b ^ (1 + (theta - 1)) := (Real.rpow_add hb _ _).symm
      _ = _ := by congr 1; ring
  rw [hpowA, hpowB] at hscaled
  dsimp only [q, B] at hcoerc hscaled ⊢
  nlinarith only [hcoerc, hscaled]

theorem power_cutoff_pair_nonnegative_error_lower
    (a b theta tauA tauB : ℝ) (ha : 0 < a) (hb : 0 < b)
    (_htauA : 0 ≤ tauA) (_htauB : 0 ≤ tauB) :
    -(a - b) * (tauA ^ 2 * a ^ (theta - 1) - tauB ^ 2 * b ^ (theta - 1)) ≥
      -(tauA ^ 2 * a ^ theta + tauB ^ 2 * b ^ theta) := by
  have hcrossA : 0 ≤ tauA ^ 2 * b * a ^ (theta - 1) := by positivity
  have hcrossB : 0 ≤ tauB ^ 2 * a * b ^ (theta - 1) := by positivity
  have hpowA : a * a ^ (theta - 1) = a ^ theta := by
    calc
      _ = a ^ 1 * a ^ (theta - 1) := by rw [Real.rpow_one]
      _ = a ^ (1 + (theta - 1)) := (Real.rpow_add ha _ _).symm
      _ = _ := by congr 1; ring
  have hpowB : b * b ^ (theta - 1) = b ^ theta := by
    calc
      _ = b ^ 1 * b ^ (theta - 1) := by rw [Real.rpow_one]
      _ = b ^ (1 + (theta - 1)) := (Real.rpow_add hb _ _).symm
      _ = _ := by congr 1; ring
  have hId :
      -(a - b) * (tauA ^ 2 * a ^ (theta - 1) - tauB ^ 2 * b ^ (theta - 1)) =
        -(tauA ^ 2 * a ^ theta) + tauA ^ 2 * b * a ^ (theta - 1) +
          tauB ^ 2 * a * b ^ (theta - 1) - tauB ^ 2 * b ^ theta := by
    rw [← hpowA, ← hpowB]
    ring
  nlinarith only [hcrossA, hcrossB, hId]

end MathLeanDirichletHeatKernelBounds.Internal.Interior
