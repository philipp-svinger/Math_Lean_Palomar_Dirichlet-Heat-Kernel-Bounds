/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Exact scalar coercivity for reciprocal powers with exponent parameter `p > -1`.

The proof reconstructs the one-dimensional Cauchy--Schwarz argument in
Kassmann--Weidner, Lemma `genaux1`, using interval integrals and the fundamental theorem of
calculus. 
-/

public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open Set MeasureTheory

/-- A continuous function on an ordered interval satisfies the integral Cauchy--Schwarz bound. -/
private theorem intervalIntegral_sq_le_mul_length {a b : ℝ} (hab : a < b)
    (f : ℝ → ℝ) (hf : ContinuousOn f (Icc a b)) :
    (∫ x in a..b, f x) ^ 2 ≤ (b - a) * ∫ x in a..b, f x ^ 2 := by
  let I := ∫ x in a..b, f x
  let J := ∫ x in a..b, f x ^ 2
  let avg := I / (b - a)
  have hlen : 0 < b - a := sub_pos.mpr hab
  have hf2 : ContinuousOn (fun x => f x ^ 2) (Icc a b) := hf.pow 2
  have hmul : ContinuousOn (fun x => (2 * avg) * f x) (Icc a b) :=
    continuousOn_const.mul hf
  have hconst : ContinuousOn (fun _ : ℝ => avg ^ 2) (Icc a b) := continuousOn_const
  have hfi : IntervalIntegrable f volume a b := hf.intervalIntegrable_of_Icc hab.le
  have hf2i : IntervalIntegrable (fun x => f x ^ 2) volume a b :=
    hf2.intervalIntegrable_of_Icc hab.le
  have hmulti : IntervalIntegrable (fun x => (2 * avg) * f x) volume a b :=
    hmul.intervalIntegrable_of_Icc hab.le
  have hconsti : IntervalIntegrable (fun _ : ℝ => avg ^ 2) volume a b :=
    hconst.intervalIntegrable_of_Icc hab.le
  have hnonneg : 0 ≤ ∫ x in a..b, (f x - avg) ^ 2 :=
    intervalIntegral.integral_nonneg hab.le fun _ _ => sq_nonneg _
  have hexpand : (∫ x in a..b, (f x - avg) ^ 2) =
      J - 2 * avg * I + (b - a) * avg ^ 2 := by
    calc
      _ = ∫ x in a..b, (f x ^ 2 - (2 * avg) * f x + avg ^ 2) := by
        apply intervalIntegral.integral_congr
        intro x hx
        ring
      _ = _ := by
        rw [intervalIntegral.integral_add (hf2i.sub hmulti) hconsti,
          intervalIntegral.integral_sub hf2i hmulti,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const]
        simp only [smul_eq_mul]
        dsimp [I, J]
  have hcenter : (∫ x in a..b, (f x - avg) ^ 2) = J - I ^ 2 / (b - a) := by
    rw [hexpand]
    dsimp [I, J, avg]
    field_simp [hlen.ne']
    ring
  have hvariance : 0 ≤ J - I ^ 2 / (b - a) := by
    rw [← hcenter]
    exact hnonneg
  have hquot : I ^ 2 / (b - a) ≤ J := by
    linarith only [hvariance]
  have hbound : I ^ 2 ≤ (b - a) * J := by
    calc
      I ^ 2 ≤ J * (b - a) := (div_le_iff₀ hlen).mp hquot
      _ = (b - a) * J := by ring
  simpa only [I, J] using hbound

private theorem power_reciprocal_coercivity_of_le (a b p : ℝ)
    (ha : 0 < a) (hp : -1 < p) (hab : a ≤ b) :
    4 * (p + 1) * (a ^ (-p / 2) - b ^ (-p / 2)) ^ 2 ≤
      p ^ 2 * (a - b) * (b ^ (-p - 1) - a ^ (-p - 1)) := by
  by_cases hab' : a = b
  · subst b
    simp
  · have hlt : a < b := lt_of_le_of_ne hab hab'
    let q : ℝ := -p / 2
    let r : ℝ := -p - 1
    let I := ∫ x in a..b, x ^ (q - 1)
    let J := ∫ x in a..b, x ^ (r - 1)
    have hpow_cont (z : ℝ) : ContinuousOn (fun x : ℝ => x ^ z) (Icc a b) :=
      continuousOn_id.rpow_const fun x hx => Or.inl (ne_of_gt (ha.trans_le hx.1))
    have hqFTC : (∫ x in a..b, q * x ^ (q - 1)) = b ^ q - a ^ q := by
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hlt.le (hpow_cont q)
        (fun x hx => Real.hasDerivAt_rpow_const (p := q)
          (Or.inl (ne_of_gt (lt_trans ha hx.1))))
      exact (continuousOn_const.mul (hpow_cont (q - 1))).intervalIntegrable_of_Icc hlt.le
    have hrFTC : (∫ x in a..b, r * x ^ (r - 1)) = b ^ r - a ^ r := by
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hlt.le (hpow_cont r)
        (fun x hx => Real.hasDerivAt_rpow_const (p := r)
          (Or.inl (ne_of_gt (lt_trans ha hx.1))))
      exact (continuousOn_const.mul (hpow_cont (r - 1))).intervalIntegrable_of_Icc hlt.le
    have hqI : q * I = b ^ q - a ^ q := by
      simpa only [I, intervalIntegral.integral_const_mul] using hqFTC
    have hrJ : r * J = b ^ r - a ^ r := by
      simpa only [J, intervalIntegral.integral_const_mul] using hrFTC
    have hsqfun (x : ℝ) (hx : x ∈ Icc a b) :
        (x ^ (q - 1)) ^ 2 = x ^ (r - 1) := by
      calc
        _ = x ^ ((q - 1) * 2) :=
          (Real.rpow_mul_natCast (le_of_lt (ha.trans_le hx.1)) (q - 1) 2).symm
        _ = x ^ (r - 1) := by
          congr 1
          dsimp [q, r]
          ring
    have hJidentity : (∫ x in a..b, (x ^ (q - 1)) ^ 2) = J := by
      apply intervalIntegral.integral_congr_Ioo_of_le hlt.le
      intro x hx
      exact hsqfun x ⟨hx.1.le, hx.2.le⟩
    have hcs : I ^ 2 ≤ (b - a) * J := by
      calc
        I ^ 2 = (∫ x in a..b, x ^ (q - 1)) ^ 2 := rfl
        _ ≤ (b - a) * ∫ x in a..b, (x ^ (q - 1)) ^ 2 :=
          intervalIntegral_sq_le_mul_length hlt _ (hpow_cont (q - 1))
        _ = (b - a) * J := by rw [hJidentity]
    have hqdiff : a ^ q - b ^ q = -(q * I) := by
      calc
        _ = -(b ^ q - a ^ q) := by ring
        _ = -(q * I) := by rw [← hqI]
    have hr : r = -(p + 1) := by
      dsimp [r]
      ring
    have hJvalue : (p + 1) * J = a ^ r - b ^ r := by
      calc
        (p + 1) * J = (-r) * J := by rw [hr]; ring
        _ = -(r * J) := by ring
        _ = -(b ^ r - a ^ r) := by rw [hrJ]
        _ = a ^ r - b ^ r := by ring
    have hp1 : 0 < p + 1 := by linarith
    have hcoef : 0 ≤ 4 * (p + 1) * q ^ 2 :=
      mul_nonneg (mul_nonneg (by positivity) hp1.le) (sq_nonneg q)
    change 4 * (p + 1) * (a ^ q - b ^ q) ^ 2 ≤
      p ^ 2 * (a - b) * (b ^ r - a ^ r)
    calc
      _ = (4 * (p + 1) * q ^ 2) * I ^ 2 := by rw [hqdiff]; ring
      _ ≤ (4 * (p + 1) * q ^ 2) * ((b - a) * J) :=
        mul_le_mul_of_nonneg_left hcs hcoef
      _ = p ^ 2 * (b - a) * ((p + 1) * J) := by dsimp [q]; ring
      _ = p ^ 2 * (b - a) * (a ^ r - b ^ r) := by rw [hJvalue]
      _ = p ^ 2 * (a - b) * (b ^ r - a ^ r) := by ring

/-- Exact division-free reciprocal coercivity for every real exponent greater than `-1`. -/
theorem power_reciprocal_coercivity_of_gt_neg_one (a b p : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hp : -1 < p) :
    4 * (p + 1) * (a ^ (-p / 2) - b ^ (-p / 2)) ^ 2 ≤
      p ^ 2 * (a - b) * (b ^ (-p - 1) - a ^ (-p - 1)) := by
  rcases le_total a b with hab | hba
  · exact power_reciprocal_coercivity_of_le a b p ha hp hab
  · have h := power_reciprocal_coercivity_of_le b a p hb hp hba
    convert h using 1 <;> ring

/-- The negative-power specialization for a positive real exponent. -/
theorem power_reciprocal_coercivity (a b p : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hp : 0 < p) :
    4 * (p + 1) * (a ^ (-p / 2) - b ^ (-p / 2)) ^ 2 ≤
      p ^ 2 * (a - b) * (b ^ (-p - 1) - a ^ (-p - 1)) := by
  exact power_reciprocal_coercivity_of_gt_neg_one a b p ha hb (by linarith)

/-- Positive small-power coercivity, derived from the all-exponents reciprocal inequality. -/
theorem power_reciprocal_coercivity_positive (a b theta : ℝ)
    (ha : 0 < a) (hb : 0 < b) (_htheta : 0 < theta) (htheta_one : theta < 1) :
    4 * (1 - theta) * (a ^ (theta / 2) - b ^ (theta / 2)) ^ 2 ≤
      theta ^ 2 * (a - b) * (b ^ (theta - 1) - a ^ (theta - 1)) := by
  have h := power_reciprocal_coercivity_of_gt_neg_one a b (-theta) ha hb (by linarith)
  have hhalf : -(-theta) / 2 = theta / 2 := by rw [neg_neg]
  have hminus : -(-theta) - 1 = theta - 1 := by rw [neg_neg]
  have hcoeff : -theta + 1 = 1 - theta := by
    rw [sub_eq_add_neg]
    ring
  rw [hhalf, hminus, neg_sq, hcoeff] at h
  exact h

end MathLeanDirichletHeatKernelBounds.Internal.Interior

end
