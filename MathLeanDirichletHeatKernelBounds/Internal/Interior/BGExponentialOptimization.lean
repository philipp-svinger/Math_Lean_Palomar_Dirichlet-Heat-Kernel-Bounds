/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A scalar exponential optimization used in the finite-target BG route. -/

@[expose] public section

namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

/-- The scalar exponential bound in the three ranges `2 * D ≤ L`,
`L ≤ D`, and `D < L < 2 * D`. This is only a real-variable inequality. -/
theorem exponential_optimization_bound {c0 D L : ℝ}
    (hc0 : 0 ≤ c0) (hD : 0 ≤ D) (hL : 1 ≤ L) :
    c0 * Real.exp L * (D / L - (1 / 2 : ℝ)) ≤ c0 * Real.exp (2 * D) := by
  have hLpos : 0 < L := lt_of_lt_of_le zero_lt_one hL
  by_cases h2DL : 2 * D ≤ L
  · have hdiv : D / L ≤ (1 / 2 : ℝ) :=
      (div_le_iff₀ hLpos).2 (by nlinarith [h2DL])
    have hfactor : D / L - (1 / 2 : ℝ) ≤ 0 := by linarith
    have hcoef : 0 ≤ c0 * Real.exp L :=
      mul_nonneg hc0 (Real.exp_pos L).le
    have hleft :
        c0 * Real.exp L * (D / L - (1 / 2 : ℝ)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hcoef hfactor
    exact hleft.trans (mul_nonneg hc0 (Real.exp_pos _).le)
  · have hL2D : L < 2 * D := lt_of_not_ge h2DL
    by_cases hLD : L ≤ D
    · have hmul : D ≤ D * L := by
        calc
          D = D * 1 := by ring
          _ ≤ D * L := mul_le_mul_of_nonneg_left hL hD
      have hdiv : D / L ≤ D := (div_le_iff₀ hLpos).2 hmul
      have hDexp : D ≤ Real.exp D := by
        have hexp := Real.add_one_le_exp D
        linarith
      have hfactor : D / L - (1 / 2 : ℝ) ≤ Real.exp D := by
        linarith
      have hExpLD : Real.exp L ≤ Real.exp D := Real.exp_le_exp.mpr hLD
      have hcoef : 0 ≤ c0 * Real.exp L :=
        mul_nonneg hc0 (Real.exp_pos L).le
      calc
        c0 * Real.exp L * (D / L - (1 / 2 : ℝ))
            ≤ c0 * Real.exp L * Real.exp D :=
              mul_le_mul_of_nonneg_left hfactor hcoef
        _ = (c0 * Real.exp D) * Real.exp L := by ring
        _ ≤ (c0 * Real.exp D) * Real.exp D :=
              mul_le_mul_of_nonneg_left hExpLD
                (mul_nonneg hc0 (Real.exp_pos D).le)
        _ = c0 * (Real.exp D * Real.exp D) := by ring
        _ = c0 * Real.exp (D + D) := by rw [← Real.exp_add]
        _ = c0 * Real.exp (2 * D) := by rw [show D + D = 2 * D by ring]
    · have hDL : D < L := lt_of_not_ge hLD
      have hdiv : D / L ≤ 1 :=
        (div_le_iff₀ hLpos).2 (by simpa using hDL.le)
      have hfactor : D / L - (1 / 2 : ℝ) ≤ 1 := by linarith
      have hExpL2D : Real.exp L ≤ Real.exp (2 * D) :=
        Real.exp_le_exp.mpr hL2D.le
      have hcoef : 0 ≤ c0 * Real.exp L :=
        mul_nonneg hc0 (Real.exp_pos L).le
      calc
        c0 * Real.exp L * (D / L - (1 / 2 : ℝ))
            ≤ c0 * Real.exp L * 1 :=
              mul_le_mul_of_nonneg_left hfactor hcoef
        _ = c0 * Real.exp L := by ring
        _ ≤ c0 * Real.exp (2 * D) :=
              mul_le_mul_of_nonneg_left hExpL2D hc0

/-- Algebraic contraction consequence of the reverse estimate used in the
finite-target BG route. The reverse estimate is an explicit input here; this
lemma makes no PDE or full Bombieri--Giusti claim. -/
theorem bg_exponential_optimization_contraction
    {c0 ψ L D φ q : ℝ} (hc0 : 0 < c0) (hψ : 0 < ψ)
    (hL : 1 ≤ L) (hlog : L = Real.log (ψ / (2 * c0)))
    (hD : 0 ≤ D) (_hq : 0 < q)
    (hbound : φ ≤ ψ / 2 + (ψ / (2 * L)) * D + Real.log 2 / q) :
    φ ≤ (3 / 4 : ℝ) * ψ + c0 * Real.exp (2 * D) + Real.log 2 / q := by
  have hLpos : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have hratio : 0 < ψ / (2 * c0) := div_pos hψ (by positivity)
  have hexpL : Real.exp L = ψ / (2 * c0) := by
    rw [hlog]
    exact Real.exp_log hratio
  have hψeq : ψ = 2 * c0 * Real.exp L := by
    calc
      ψ = (ψ / (2 * c0)) * (2 * c0) := by
        field_simp [ne_of_gt hc0]
      _ = Real.exp L * (2 * c0) := by rw [← hexpL]
      _ = 2 * c0 * Real.exp L := by ring
  have hopt := exponential_optimization_bound hc0.le hD hL
  have hkeyeq :
      ψ / 2 + (ψ / (2 * L)) * D - (3 / 4 : ℝ) * ψ =
        c0 * Real.exp L * (D / L - (1 / 2 : ℝ)) := by
    rw [hψeq]
    field_simp [ne_of_gt hLpos]; ring
  have hbase :
      ψ / 2 + (ψ / (2 * L)) * D ≤
        (3 / 4 : ℝ) * ψ + c0 * Real.exp (2 * D) := by
    have hdiff :
        ψ / 2 + (ψ / (2 * L)) * D - (3 / 4 : ℝ) * ψ ≤
          c0 * Real.exp (2 * D) := by
      rw [hkeyeq]
      exact hopt
    linarith
  exact hbound.trans (add_le_add hbase (le_refl (Real.log 2 / q)))

end MathLeanDirichletHeatKernelBounds.Internal.Interior
