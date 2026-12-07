/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! A scalar difference estimate for the signed power `V_p` using superadditivity and Jensen's
inequality. See Step 3 in Byun2023. -/

public section
noncomputable section
open scoped NNReal

namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

private theorem signed_power_difference_rpow_mul_nonneg (r x : ℝ)
    (hr : 0 ≤ r) (hx : 0 ≤ x) :
    |x| ^ r * x = x ^ (r + 1) := by
  rw [abs_of_nonneg hx]
  by_cases hx0 : x = 0
  · subst x
    have hrpos : 0 < r + 1 := by linarith
    simp [Real.zero_rpow, hrpos.ne']
  · have hxpos : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
    calc
      x ^ r * x = x ^ r * x ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = x ^ (r + 1) := by rw [← Real.rpow_add hxpos r 1]

private theorem signed_power_difference_rpow_mul_nonpos (r x : ℝ)
    (hr : 0 ≤ r) (hx : x ≤ 0) :
    |x| ^ r * x = -((-x) ^ (r + 1)) := by
  rw [abs_of_nonpos hx]
  have h := signed_power_difference_rpow_mul_nonneg r (-x) hr (neg_nonneg.mpr hx)
  have h' : (-x) ^ r * (-x) = (-x) ^ (r + 1) := by
    simpa only [abs_of_nonneg (neg_nonneg.mpr hx)] using h
  calc
    (-x) ^ r * x = -((-x) ^ r * (-x)) := by ring
    _ = -((-x) ^ (r + 1)) := by rw [h']

private theorem signed_power_difference_V_nonneg (p x : ℝ)
    (hp : 1 ≤ p) (hx : 0 ≤ x) :
    |x| ^ ((p - 1) / 2) * x = x ^ ((p + 1) / 2) := by
  have h := signed_power_difference_rpow_mul_nonneg ((p - 1) / 2) x (by linarith) hx
  have hexp : (p - 1) / 2 + 1 = (p + 1) / 2 := by ring
  rw [hexp] at h
  exact h

private theorem signed_power_difference_V_nonpos (p x : ℝ)
    (hp : 1 ≤ p) (hx : x ≤ 0) :
    |x| ^ ((p - 1) / 2) * x = -((-x) ^ ((p + 1) / 2)) := by
  have h := signed_power_difference_rpow_mul_nonpos ((p - 1) / 2) x (by linarith) hx
  have hexp : (p - 1) / 2 + 1 = (p + 1) / 2 := by ring
  rw [hexp] at h
  exact h

/-- For nonnegative inputs, the power difference dominates the power of the
input difference. The reverse ordering is handled symmetrically. -/
private theorem signed_power_difference_nonnegative (q x y : ℝ)
    (hq : 1 ≤ q) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |x - y| ^ (q * 2) ≤ (x ^ q - y ^ q) ^ 2 := by
  rcases le_total y x with hyx | hxy
  · have hsum := Real.add_rpow_le_rpow_add (sub_nonneg.mpr hyx) hy hq
    have hpower : (x - y) ^ q + y ^ q ≤ x ^ q := by
      simpa only [sub_add_cancel] using hsum
    have hgap : (x - y) ^ q ≤ x ^ q - y ^ q := by
      have hyq : 0 ≤ y ^ q := Real.rpow_nonneg hy q
      linarith
    have hdiff : 0 ≤ x ^ q - y ^ q := by
      have hgap_nonneg : 0 ≤ (x - y) ^ q := Real.rpow_nonneg (sub_nonneg.mpr hyx) q
      linarith
    calc
      |x - y| ^ (q * 2) = ((x - y) ^ q) ^ 2 := by
        rw [abs_of_nonneg (sub_nonneg.mpr hyx)]
        simpa only [Nat.cast_ofNat] using
          (Real.rpow_mul_natCast (sub_nonneg.mpr hyx) q 2)
      _ ≤ (x ^ q - y ^ q) ^ 2 :=
        (sq_le_sq₀ (Real.rpow_nonneg (sub_nonneg.mpr hyx) q) hdiff).2 hgap
  · have hsum := Real.add_rpow_le_rpow_add (sub_nonneg.mpr hxy) hx hq
    have hpower : (y - x) ^ q + x ^ q ≤ y ^ q := by
      simpa only [sub_add_cancel] using hsum
    have hgap : (y - x) ^ q ≤ y ^ q - x ^ q := by
      have hxq : 0 ≤ x ^ q := Real.rpow_nonneg hx q
      linarith
    have hdiff : 0 ≤ y ^ q - x ^ q := by
      have hgap_nonneg : 0 ≤ (y - x) ^ q := Real.rpow_nonneg (sub_nonneg.mpr hxy) q
      linarith
    have habs : |x - y| = y - x := by
      rw [abs_of_nonpos (sub_nonpos.mpr hxy)]
      ring
    calc
      |x - y| ^ (q * 2) = ((y - x) ^ q) ^ 2 := by
        rw [habs]
        simpa only [Nat.cast_ofNat] using
          (Real.rpow_mul_natCast (sub_nonneg.mpr hxy) q 2)
      _ ≤ (y ^ q - x ^ q) ^ 2 :=
        (sq_le_sq₀ (Real.rpow_nonneg (sub_nonneg.mpr hxy) q) hdiff).2 hgap
      _ = (x ^ q - y ^ q) ^ 2 := by ring

private theorem signed_power_difference_opposite (p A B : ℝ)
    (hp : 1 ≤ p) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    |A + B| ^ (p + 1) ≤
      (2 : ℝ) ^ (p - 1) * (A ^ ((p + 1) / 2) + B ^ ((p + 1) / 2)) ^ 2 := by
  let q : ℝ := (p + 1) / 2
  have hq : 1 ≤ q := by dsimp [q]; linarith
  have hqexp : q * 2 = p + 1 := by dsimp [q]; ring
  have hJensen : (A + B) ^ q ≤
      (2 : ℝ) ^ (q - 1) * (A ^ q + B ^ q) := by
    have h := NNReal.rpow_add_le_mul_rpow_add_rpow
      (⟨A, hA⟩ : ℝ≥0) (⟨B, hB⟩ : ℝ≥0) hq
    exact_mod_cast h
  have hcoeff : ((2 : ℝ) ^ (q - 1)) ^ 2 = (2 : ℝ) ^ (p - 1) := by
    calc
      ((2 : ℝ) ^ (q - 1)) ^ 2 = (2 : ℝ) ^ ((q - 1) * 2) :=
        (Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2) (q - 1) 2).symm
      _ = (2 : ℝ) ^ (p - 1) := by congr 1; dsimp [q]; ring
  have hsum_nonneg : 0 ≤ A ^ q + B ^ q :=
    add_nonneg (Real.rpow_nonneg hA q) (Real.rpow_nonneg hB q)
  have hJensen_nonneg : 0 ≤ (2 : ℝ) ^ (q - 1) * (A ^ q + B ^ q) :=
    mul_nonneg (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _) hsum_nonneg
  calc
    |A + B| ^ (p + 1) = ((A + B) ^ q) ^ 2 := by
      rw [abs_of_nonneg (add_nonneg hA hB)]
      calc
        (A + B) ^ (p + 1) = (A + B) ^ (q * 2) := by rw [← hqexp]
        _ = ((A + B) ^ q) ^ 2 := Real.rpow_mul_natCast (add_nonneg hA hB) q 2
    _ ≤ ((2 : ℝ) ^ (q - 1) * (A ^ q + B ^ q)) ^ 2 :=
      (sq_le_sq₀ (Real.rpow_nonneg (add_nonneg hA hB) q) hJensen_nonneg).2 hJensen
    _ = (2 : ℝ) ^ (p - 1) * (A ^ q + B ^ q) ^ 2 := by rw [mul_pow, hcoeff]

/-- Generic all-real signed-power difference gain, with its exact coefficient
`2^(p - 1)`. Here `V_p(x)` is written inline as `|x|^((p - 1)/2) * x`.
The statement includes `p = 1`, zero inputs, and both sign configurations. -/
theorem signed_power_difference_gain (p a b : ℝ) (hp : 1 ≤ p) :
    |a - b| ^ (p + 1) ≤
      (2 : ℝ) ^ (p - 1) *
        ((|a| ^ ((p - 1) / 2) * a) - (|b| ^ ((p - 1) / 2) * b)) ^ 2 := by
  let q : ℝ := (p + 1) / 2
  have hq : 1 ≤ q := by dsimp [q]; linarith
  have hqexp : q * 2 = p + 1 := by dsimp [q]; ring
  have hconst : 1 ≤ (2 : ℝ) ^ (p - 1) :=
    Real.one_le_rpow (by norm_num) (by linarith)
  by_cases ha : 0 ≤ a
  · by_cases hb : 0 ≤ b
    · have hVa := signed_power_difference_V_nonneg p a hp ha
      have hVb := signed_power_difference_V_nonneg p b hp hb
      have hbase := signed_power_difference_nonnegative q a b hq ha hb
      rw [hqexp] at hbase
      calc
        |a - b| ^ (p + 1) ≤ (a ^ q - b ^ q) ^ 2 := hbase
        _ = 1 * ((|a| ^ ((p - 1) / 2) * a) -
            (|b| ^ ((p - 1) / 2) * b)) ^ 2 := by
          rw [hVa, hVb]
          dsimp [q]
          ring
        _ ≤ (2 : ℝ) ^ (p - 1) *
            ((|a| ^ ((p - 1) / 2) * a) - (|b| ^ ((p - 1) / 2) * b)) ^ 2 :=
          mul_le_mul_of_nonneg_right hconst (sq_nonneg _)
    · have hb' : b ≤ 0 := le_of_not_ge hb
      have hVa := signed_power_difference_V_nonneg p a hp ha
      have hVb := signed_power_difference_V_nonpos p b hp hb'
      have hbase := signed_power_difference_opposite p a (-b) hp ha (neg_nonneg.mpr hb')
      calc
        |a - b| ^ (p + 1) = |a + (-b)| ^ (p + 1) := by rw [sub_eq_add_neg]
        _ ≤ (2 : ℝ) ^ (p - 1) * (a ^ q + (-b) ^ q) ^ 2 := by
          simpa only [q] using hbase
        _ = (2 : ℝ) ^ (p - 1) *
            ((|a| ^ ((p - 1) / 2) * a) -
              (|b| ^ ((p - 1) / 2) * b)) ^ 2 := by
          rw [hVa, hVb]
          dsimp [q]
          ring
  · have ha' : a ≤ 0 := le_of_not_ge ha
    by_cases hb : 0 ≤ b
    · have hVa := signed_power_difference_V_nonpos p a hp ha'
      have hVb := signed_power_difference_V_nonneg p b hp hb
      have hbase := signed_power_difference_opposite p (-a) b hp (neg_nonneg.mpr ha') hb
      have harg : a - b = -((-a) + b) := by ring
      have habs : |a - b| = |(-a) + b| := by rw [harg, abs_neg]
      calc
        |a - b| ^ (p + 1) = |(-a) + b| ^ (p + 1) := by rw [habs]
        _ ≤ (2 : ℝ) ^ (p - 1) * ((-a) ^ q + b ^ q) ^ 2 := by
          simpa only [q] using hbase
        _ = (2 : ℝ) ^ (p - 1) *
            ((|a| ^ ((p - 1) / 2) * a) -
              (|b| ^ ((p - 1) / 2) * b)) ^ 2 := by
          rw [hVa, hVb]
          dsimp [q]
          ring
    · have hb' : b ≤ 0 := le_of_not_ge hb
      have hVa := signed_power_difference_V_nonpos p a hp ha'
      have hVb := signed_power_difference_V_nonpos p b hp hb'
      have hbase := signed_power_difference_nonnegative q (-a) (-b) hq
        (neg_nonneg.mpr ha') (neg_nonneg.mpr hb')
      rw [hqexp] at hbase
      have harg : a - b = -((-a) - (-b)) := by ring
      have habs : |a - b| = |(-a) - (-b)| := by rw [harg, abs_neg]
      calc
        |a - b| ^ (p + 1) = |(-a) - (-b)| ^ (p + 1) := by rw [habs]
        _ ≤ ((-a) ^ q - (-b) ^ q) ^ 2 := hbase
        _ = 1 * ((|a| ^ ((p - 1) / 2) * a) -
            (|b| ^ ((p - 1) / 2) * b)) ^ 2 := by
          rw [hVa, hVb]
          dsimp [q]
          ring
        _ ≤ (2 : ℝ) ^ (p - 1) *
            ((|a| ^ ((p - 1) / 2) * a) - (|b| ^ ((p - 1) / 2) * b)) ^ 2 :=
          mul_le_mul_of_nonneg_right hconst (sq_nonneg _)

end MathLeanDirichletHeatKernelBounds.Internal.Interior

