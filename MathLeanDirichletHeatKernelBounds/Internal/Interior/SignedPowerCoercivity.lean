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

/-! Scalar signed-power coercivity for all real inputs, proved by the fundamental theorem of
calculus and Cauchy–Schwarz. -/

public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open Set MeasureTheory

/-- Interval Cauchy--Schwarz, proved by integrating the nonnegative square
around the average. -/
private theorem signedPower_interval_sq_le_mul_length {a b : ℝ} (hab : a < b)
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

private theorem signedRpow_mul_nonneg (r x : ℝ) (hr : 0 ≤ r) (hx : 0 ≤ x) :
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

private theorem signedPower_p_nonneg (p x : ℝ) (hp : 1 ≤ p) (hx : 0 ≤ x) :
    |x| ^ (p - 1) * x = x ^ p := by
  have h := signedRpow_mul_nonneg (p - 1) x (by linarith) hx
  have hexp : (p - 1) + 1 = p := by ring
  rw [hexp] at h
  exact h

private theorem signedPower_q_nonneg (p x : ℝ) (hp : 1 ≤ p) (hx : 0 ≤ x) :
    |x| ^ ((p - 1) / 2) * x = x ^ ((p + 1) / 2) := by
  have h := signedRpow_mul_nonneg ((p - 1) / 2) x (by linarith) hx
  have hexp : (p - 1) / 2 + 1 = (p + 1) / 2 := by ring
  rw [hexp] at h
  exact h

private theorem signedRpow_mul_nonpos (r x : ℝ) (hr : 0 ≤ r) (hx : x ≤ 0) :
    |x| ^ r * x = -((-x) ^ (r + 1)) := by
  rw [abs_of_nonpos hx]
  have h := signedRpow_mul_nonneg r (-x) hr (neg_nonneg.mpr hx)
  have h' : (-x) ^ r * (-x) = (-x) ^ (r + 1) := by
    simpa only [abs_of_nonneg (neg_nonneg.mpr hx)] using h
  calc
    (-x) ^ r * x = -((-x) ^ r * (-x)) := by ring
    _ = -((-x) ^ (r + 1)) := by rw [h']

private theorem signedPower_p_nonpos (p x : ℝ) (hp : 1 ≤ p) (hx : x ≤ 0) :
    |x| ^ (p - 1) * x = -((-x) ^ p) := by
  have h := signedRpow_mul_nonpos (p - 1) x (by linarith) hx
  have hexp : (p - 1) + 1 = p := by ring
  rw [hexp] at h
  exact h

private theorem signedPower_q_nonpos (p x : ℝ) (hp : 1 ≤ p) (hx : x ≤ 0) :
    |x| ^ ((p - 1) / 2) * x = -((-x) ^ ((p + 1) / 2)) := by
  have h := signedRpow_mul_nonpos ((p - 1) / 2) x (by linarith) hx
  have hexp : (p - 1) / 2 + 1 = (p + 1) / 2 := by ring
  rw [hexp] at h
  exact h

private theorem signedPower_rpow_coercivity_ordered (p x y : ℝ)
    (hp : 1 ≤ p) (hy : 0 ≤ y) (hyx : y ≤ x) :
    (4 * p / (p + 1) ^ 2) *
        (x ^ ((p + 1) / 2) - y ^ ((p + 1) / 2)) ^ 2 ≤
      (x - y) * (x ^ p - y ^ p) := by
  by_cases hxy : x = y
  · subst y
    simp
  · have hlt : y < x := lt_of_le_of_ne hyx (Ne.symm hxy)
    let q : ℝ := (p + 1) / 2
    let I : ℝ := ∫ t in y..x, t ^ (q - 1)
    let J : ℝ := ∫ t in y..x, t ^ (p - 1)
    have hp0 : 0 ≤ p - 1 := by linarith
    have hq : 1 ≤ q := by dsimp [q]; linarith
    have hq0 : 0 ≤ q := by linarith
    have hqminus : 0 ≤ q - 1 := by linarith
    have hpow_cont (r : ℝ) (hr : 0 ≤ r) :
        ContinuousOn (fun t : ℝ => t ^ r) (Icc y x) :=
      continuousOn_id.rpow_const fun _ _ => Or.inr hr
    have hqFTC : (∫ t in y..x, q * t ^ (q - 1)) = x ^ q - y ^ q := by
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hlt.le
        (hpow_cont q hq0)
        (fun t _ => Real.hasDerivAt_rpow_const (p := q) (Or.inr hq))
      exact (continuousOn_const.mul (hpow_cont (q - 1) hqminus)).intervalIntegrable_of_Icc hlt.le
    have hpFTC : (∫ t in y..x, p * t ^ (p - 1)) = x ^ p - y ^ p := by
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hlt.le
        (hpow_cont p (by linarith))
        (fun t _ => Real.hasDerivAt_rpow_const (p := p) (Or.inr hp))
      exact (continuousOn_const.mul (hpow_cont (p - 1) hp0)).intervalIntegrable_of_Icc hlt.le
    have hqI : q * I = x ^ q - y ^ q := by
      simpa only [I, intervalIntegral.integral_const_mul] using hqFTC
    have hpJ : p * J = x ^ p - y ^ p := by
      simpa only [J, intervalIntegral.integral_const_mul] using hpFTC
    have hsqfun (t : ℝ) (ht : t ∈ Icc y x) :
        (t ^ (q - 1)) ^ 2 = t ^ (p - 1) := by
      calc
        _ = t ^ ((q - 1) * 2) :=
          (Real.rpow_mul_natCast (le_trans hy ht.1) (q - 1) 2).symm
        _ = t ^ (p - 1) := by congr 1; dsimp [q]; ring
    have hJidentity : (∫ t in y..x, (t ^ (q - 1)) ^ 2) = J := by
      apply intervalIntegral.integral_congr_Ioo_of_le hlt.le
      intro t ht
      exact hsqfun t ⟨ht.1.le, ht.2.le⟩
    have hcs : I ^ 2 ≤ (x - y) * J := by
      calc
        I ^ 2 = (∫ t in y..x, t ^ (q - 1)) ^ 2 := rfl
        _ ≤ (x - y) * ∫ t in y..x, (t ^ (q - 1)) ^ 2 :=
          signedPower_interval_sq_le_mul_length hlt _ (hpow_cont (q - 1) hqminus)
        _ = (x - y) * J := by rw [hJidentity]
    have hden : 0 < p + 1 := by linarith
    calc
      _ = p * I ^ 2 := by
        rw [← hqI]
        dsimp [q]
        field_simp [hden.ne']
        ring
      _ ≤ p * ((x - y) * J) :=
        mul_le_mul_of_nonneg_left hcs (by linarith)
      _ = (x - y) * (x ^ p - y ^ p) := by rw [← hpJ]; ring

private theorem signedPower_rpow_coercivity_nonneg (p x y : ℝ)
    (hp : 1 ≤ p) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (1 / (p + 1)) *
        (x ^ ((p + 1) / 2) - y ^ ((p + 1) / 2)) ^ 2 ≤
      (x - y) * (x ^ p - y ^ p) := by
  have hcoef : 1 / (p + 1) ≤ 4 * p / (p + 1) ^ 2 := by
    have hden : 0 < p + 1 := by linarith
    have hbase : 1 ≤ 4 * p / (p + 1) := by
      rw [le_div_iff₀ hden]
      nlinarith only [hp]
    calc
      1 / (p + 1) ≤ (4 * p / (p + 1)) / (p + 1) :=
        div_le_div_of_nonneg_right hbase hden.le
      _ = 4 * p / (p + 1) ^ 2 := by field_simp [hden.ne']
  rcases le_total y x with hyx | hxy
  · exact (mul_le_mul_of_nonneg_right hcoef (sq_nonneg _)).trans
      (signedPower_rpow_coercivity_ordered p x y hp hy hyx)
  · have h := (mul_le_mul_of_nonneg_right hcoef
        (sq_nonneg (y ^ ((p + 1) / 2) - x ^ ((p + 1) / 2)))).trans
      (signedPower_rpow_coercivity_ordered p y x hp hx hxy)
    convert h using 1 <;> ring

private theorem signedPower_rpow_coercivity_opposite (p x y : ℝ)
    (hp : 1 ≤ p) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (1 / (p + 1)) * (x ^ ((p + 1) / 2) + y ^ ((p + 1) / 2)) ^ 2 ≤
      (x + y) * (x ^ p + y ^ p) := by
  let q : ℝ := (p + 1) / 2
  have hq2 : q * 2 = p + 1 := by dsimp [q]; ring
  have hdiagx : (x ^ q) ^ 2 = x ^ (p + 1) := by
    calc
      _ = x ^ (q * 2) := by rw [← Real.rpow_mul_natCast hx q 2]; norm_num
      _ = x ^ (p + 1) := by rw [hq2]
  have hdiagy : (y ^ q) ^ 2 = y ^ (p + 1) := by
    calc
      _ = y ^ (q * 2) := by rw [← Real.rpow_mul_natCast hy q 2]; norm_num
      _ = y ^ (p + 1) := by rw [hq2]
  have hsum : (x ^ q + y ^ q) ^ 2 ≤ 2 * (x ^ (p + 1) + y ^ (p + 1)) := by
    rw [← hdiagx, ← hdiagy]
    nlinarith only [sq_nonneg (x ^ q - y ^ q)]
  have hxpow : x ^ (p + 1) = x ^ p * x := by
    rw [Real.rpow_add' hx (by linarith : p + 1 ≠ 0), Real.rpow_one]
  have hypow : y ^ (p + 1) = y ^ p * y := by
    rw [Real.rpow_add' hy (by linarith : p + 1 ≠ 0), Real.rpow_one]
  have hdiag : x ^ (p + 1) + y ^ (p + 1) ≤ (x + y) * (x ^ p + y ^ p) := by
    have hcrossx : 0 ≤ x ^ p * y := mul_nonneg (Real.rpow_nonneg hx _) hy
    have hcrossy : 0 ≤ y ^ p * x := mul_nonneg (Real.rpow_nonneg hy _) hx
    rw [hxpow, hypow]
    nlinarith only [hcrossx, hcrossy]
  have hhalf : 1 / (p + 1) ≤ (1 / 2 : ℝ) := by
    have hden : 0 < p + 1 := by linarith
    rw [div_le_iff₀ hden]
    nlinarith only [hp]
  have hhalfbound : (1 / 2 : ℝ) * (x ^ q + y ^ q) ^ 2 ≤
      (x + y) * (x ^ p + y ^ p) := by
    calc
      _ ≤ (1 / 2) * (2 * (x ^ (p + 1) + y ^ (p + 1))) :=
        mul_le_mul_of_nonneg_left hsum (by norm_num)
      _ = x ^ (p + 1) + y ^ (p + 1) := by ring
      _ ≤ (x + y) * (x ^ p + y ^ p) := hdiag
  exact (mul_le_mul_of_nonneg_right hhalf (sq_nonneg _)).trans hhalfbound

/-- The explicit coefficient used below is strictly positive for every
exponent in the stated range. -/
theorem signed_power_coercivity_coefficient_pos (p : ℝ) (hp : 1 ≤ p) :
    0 < 1 / (p + 1) := by
  have hden : 0 < p + 1 := by linarith
  exact div_pos (by norm_num) hden

/-- Signed Stroock--Varopoulos coercivity on all of the real line. For every
p ≥ 1, the positive coefficient 1/(p+1) controls the square difference of
the signed power with exponent (p+1)/2 by the monotone signed p-power pairing.
On a common half-line the proof obtains the sharper factor 4p/(p+1)^2. -/
theorem signed_power_coercivity (p a b : ℝ) (hp : 1 ≤ p) :
    (1 / (p + 1)) *
        (|a| ^ ((p - 1) / 2) * a - |b| ^ ((p - 1) / 2) * b) ^ 2 ≤
      (a - b) * (|a| ^ (p - 1) * a - |b| ^ (p - 1) * b) := by
  by_cases ha : 0 ≤ a
  · by_cases hb : 0 ≤ b
    · rw [signedPower_q_nonneg p a hp ha, signedPower_q_nonneg p b hp hb,
        signedPower_p_nonneg p a hp ha, signedPower_p_nonneg p b hp hb]
      exact signedPower_rpow_coercivity_nonneg p a b hp ha hb
    · have hb' : b ≤ 0 := le_of_not_ge hb
      rw [signedPower_q_nonneg p a hp ha, signedPower_q_nonpos p b hp hb',
        signedPower_p_nonneg p a hp ha, signedPower_p_nonpos p b hp hb']
      convert signedPower_rpow_coercivity_opposite p a (-b) hp ha
        (neg_nonneg.mpr hb') using 1 <;> ring
  · have ha' : a ≤ 0 := le_of_not_ge ha
    by_cases hb : 0 ≤ b
    · rw [signedPower_q_nonpos p a hp ha', signedPower_q_nonneg p b hp hb,
        signedPower_p_nonpos p a hp ha', signedPower_p_nonneg p b hp hb]
      convert signedPower_rpow_coercivity_opposite p b (-a) hp hb
        (neg_nonneg.mpr ha') using 1 <;> ring
    · have hb' : b ≤ 0 := le_of_not_ge hb
      rw [signedPower_q_nonpos p a hp ha', signedPower_q_nonpos p b hp hb',
        signedPower_p_nonpos p a hp ha', signedPower_p_nonpos p b hp hb']
      convert signedPower_rpow_coercivity_nonneg p (-b) (-a) hp
        (neg_nonneg.mpr hb') (neg_nonneg.mpr ha') using 1 <;> ring

end MathLeanDirichletHeatKernelBounds.Internal.Interior

end
