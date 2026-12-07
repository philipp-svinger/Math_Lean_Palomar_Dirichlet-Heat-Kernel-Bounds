/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Interior.PowerReciprocalCoercivity
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Scalar cutoff algebra for `g(t) = t^(theta - 1)` and `G(t) = t^(theta / 2)` for `theta < 1`.
At zero exponent, `G` is constant and its difference term vanishes. See Kassmann–Weidner,
`genaux1`, `genaux4`, and Lemma MSgen. -/

public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open Set MeasureTheory

private theorem power_gap_ratio_bound (a b theta : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hba : b < a) (htheta : theta < 1) :
    (1 - theta) * ((a - b) * a ^ (theta - 1)) ^ 2 ≤
      a ^ theta * ((a - b) * (b ^ (theta - 1) - a ^ (theta - 1))) := by
  let K : ℝ := ∫ x in b..a, x ^ (theta - 2)
  have htheta' : 0 < 1 - theta := sub_pos.mpr htheta
  have hpow_cont (q : ℝ) : ContinuousOn (fun x : ℝ => x ^ q) (Icc b a) :=
    continuousOn_id.rpow_const fun x hx => Or.inl (ne_of_gt (hb.trans_le hx.1))
  have hKint : IntervalIntegrable (fun x : ℝ => x ^ (theta - 2)) volume b a :=
    (hpow_cont (theta - 2)).intervalIntegrable_of_Icc hba.le
  have hconstint : IntervalIntegrable (fun _ : ℝ => a ^ (theta - 2)) volume b a :=
    continuousOn_const.intervalIntegrable_of_Icc hba.le
  have hpoint (x : ℝ) (hx : x ∈ Icc b a) :
      a ^ (theta - 2) ≤ x ^ (theta - 2) :=
    Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le hb hx.1) hx.2 (by linarith)
  have hnonneg : 0 ≤ ∫ x in b..a, (x ^ (theta - 2) - a ^ (theta - 2)) :=
    intervalIntegral.integral_nonneg hba.le fun x hx =>
      sub_nonneg.mpr (hpoint x hx)
  have hexpand :
      (∫ x in b..a, (x ^ (theta - 2) - a ^ (theta - 2))) =
        K - (a - b) * a ^ (theta - 2) := by
    rw [intervalIntegral.integral_sub hKint hconstint,
      intervalIntegral.integral_const]
    simp only [K, smul_eq_mul]
  have hKlower : (a - b) * a ^ (theta - 2) ≤ K := by
    linarith only [hnonneg, hexpand]
  have hderiv (x : ℝ) (hx : x ∈ Ioo b a) :
      HasDerivAt (fun y : ℝ => y ^ (theta - 1))
        ((theta - 1) * x ^ (theta - 2)) x := by
    have hexp : (theta - 1) - 1 = theta - 2 := by ring
    simpa only [hexp] using
      (Real.hasDerivAt_rpow_const (p := theta - 1)
        (Or.inl (ne_of_gt (lt_trans hb hx.1))))
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hba.le
    (hpow_cont (theta - 1)) hderiv
    ((continuousOn_const.mul (hpow_cont (theta - 2))).intervalIntegrable_of_Icc hba.le)
  have hFTC' : (theta - 1) * K = a ^ (theta - 1) - b ^ (theta - 1) := by
    simpa only [K, intervalIntegral.integral_const_mul] using hFTC
  have hgap : (1 - theta) * (a - b) * a ^ (theta - 2) ≤
      b ^ (theta - 1) - a ^ (theta - 1) := by
    calc
      (1 - theta) * (a - b) * a ^ (theta - 2) ≤ (1 - theta) * K :=
        by simpa only [mul_assoc] using
          mul_le_mul_of_nonneg_left hKlower htheta'.le
      _ = -((theta - 1) * K) := by ring
      _ = -(a ^ (theta - 1) - b ^ (theta - 1)) := by rw [hFTC']
      _ = b ^ (theta - 1) - a ^ (theta - 1) := by ring
  have hpowid : a ^ (theta - 1) * a ^ (theta - 1) =
      a ^ theta * a ^ (theta - 2) := by
    calc
      _ = a ^ ((theta - 1) + (theta - 1)) := (Real.rpow_add ha _ _).symm
      _ = a ^ (theta + (theta - 2)) := by congr 1; ring
      _ = _ := Real.rpow_add ha _ _
  calc
    (1 - theta) * ((a - b) * a ^ (theta - 1)) ^ 2 =
        (a - b) * a ^ theta * ((1 - theta) * (a - b) * a ^ (theta - 2)) := by
      rw [pow_two]
      calc
        _ = (1 - theta) * (a - b)^2 *
            (a ^ (theta - 1) * a ^ (theta - 1)) := by ring
        _ = _ := by rw [hpowid]; ring
    _ ≤ (a - b) * a ^ theta * (b ^ (theta - 1) - a ^ (theta - 1)) :=
      mul_le_mul_of_nonneg_left hgap
        (mul_nonneg (sub_nonneg.mpr hba.le) (Real.rpow_pos_of_pos ha theta).le)
    _ = a ^ theta * ((a - b) * (b ^ (theta - 1) - a ^ (theta - 1))) := by ring

private theorem power_cutoff_coercivity_ordered (a b theta tauA tauB : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hba : b ≤ a)
    (htauA : 0 ≤ tauA) (htauB : 0 ≤ tauB) (htheta : theta < 1) :
    -(a - b) * (tauA ^ 2 * a ^ (theta - 1) - tauB ^ 2 * b ^ (theta - 1)) ≥
      (1 / 2) * (min tauA tauB) ^ 2 *
          ((a - b) * (b ^ (theta - 1) - a ^ (theta - 1))) -
        (1 + 2 / (1 - theta)) * (tauA - tauB) ^ 2 * a ^ theta := by
  have hden : 0 < 1 - theta := sub_pos.mpr htheta
  have hD : 0 ≤ (a - b) * (b ^ (theta - 1) - a ^ (theta - 1)) := by
    apply mul_nonneg (sub_nonneg.mpr hba)
    exact sub_nonneg.mpr (Real.rpow_le_rpow_of_nonpos hb hba (by linarith))
  have herr : 0 ≤ (1 + 2 / (1 - theta)) * (tauA - tauB) ^ 2 * a ^ theta := by
    positivity
  by_cases heq : a = b
  · subst b
    simp only [sub_self, mul_zero]
    linarith
  have hba' : b < a := lt_of_le_of_ne hba (Ne.symm heq)
  let D : ℝ := (a - b) * (b ^ (theta - 1) - a ^ (theta - 1))
  let X : ℝ := (a - b) * a ^ (theta - 1)
  have hDpos : 0 < D := by
    apply mul_pos (sub_pos.mpr hba')
    exact sub_pos.mpr (Real.rpow_lt_rpow_of_neg hb hba' (by linarith))
  have hXle : X ≤ a ^ theta := by
    dsimp [X]
    calc
      (a - b) * a ^ (theta - 1) ≤ a * a ^ (theta - 1) :=
        mul_le_mul_of_nonneg_right (sub_le_self a hb.le)
          (Real.rpow_pos_of_pos ha (theta - 1)).le
      _ = a ^ theta := by
        calc
          _ = a ^ 1 * a ^ (theta - 1) := by rw [Real.rpow_one]
          _ = a ^ (1 + (theta - 1)) := (Real.rpow_add ha _ _).symm
          _ = _ := by congr 1; ring
  by_cases htaus : tauA ≤ tauB
  · have hsq : tauA ^ 2 ≤ tauB ^ 2 := by
      calc
        tauA ^ 2 = tauA * tauA := by ring
        _ ≤ tauA * tauB := mul_le_mul_of_nonneg_left htaus htauA
        _ ≤ tauB * tauB := mul_le_mul_of_nonneg_right htaus htauB
        _ = tauB ^ 2 := by ring
    have hrem : 0 ≤ (tauB ^ 2 - tauA ^ 2) * (a - b) * b ^ (theta - 1) :=
      mul_nonneg (mul_nonneg (sub_nonneg.mpr (by linarith [hsq]))
        (sub_nonneg.mpr hba)) (Real.rpow_pos_of_pos hb (theta - 1)).le
    have hidentity :
        -(a - b) * (tauA ^ 2 * a ^ (theta - 1) - tauB ^ 2 * b ^ (theta - 1)) =
          tauA ^ 2 * D + (tauB ^ 2 - tauA ^ 2) * (a - b) * b ^ (theta - 1) := by
      dsimp [D]
      ring
    have hD' : 0 ≤ D := by simpa [D] using hD
    have hmainNonneg : 0 ≤ tauA ^ 2 * D := mul_nonneg (sq_nonneg tauA) hD'
    have hmin : min tauA tauB = tauA := min_eq_left htaus
    rw [hmin]
    change -(a - b) * (tauA ^ 2 * a ^ (theta - 1) - tauB ^ 2 * b ^ (theta - 1)) ≥
      (1 / 2) * tauA ^ 2 * D -
        (1 + 2 / (1 - theta)) * (tauA - tauB) ^ 2 * a ^ theta
    nlinarith [hidentity, hrem, hmainNonneg, herr]
  · have htaus' : tauB ≤ tauA := le_of_not_ge htaus
    let delta : ℝ := tauA - tauB
    let A : ℝ := a ^ theta / (1 - theta)
    have hdelta : 0 ≤ delta := sub_nonneg.mpr htaus'
    have hratio := power_gap_ratio_bound a b theta ha hb hba' htheta
    have hXsq : X ^ 2 ≤ A * D := by
      have hdiv : X ^ 2 ≤ (a ^ theta * D) / (1 - theta) := by
        apply (le_div_iff₀ hden).2
        simpa [D, X, mul_comm] using hratio
      dsimp [A]
      calc
        X ^ 2 ≤ (a ^ theta * D) / (1 - theta) := hdiv
        _ = (a ^ theta / (1 - theta)) * D := by ring
    have hYoungMul : 4 * tauB * delta * X * D ≤
        tauB ^ 2 * D ^ 2 + 4 * A * delta ^ 2 * D := by
      have hsquare := sq_nonneg (tauB * D - 2 * delta * X)
      have hscaled := mul_le_mul_of_nonneg_left hXsq (by positivity : 0 ≤ 4 * delta ^ 2)
      nlinarith [hsquare, hscaled]
    have hYoung : 2 * tauB * delta * X ≤
        tauB ^ 2 * D / 2 + 2 * A * delta ^ 2 := by
      have hYoungDiv : 2 * tauB * delta * X ≤
          (tauB ^ 2 * D ^ 2 + 4 * A * delta ^ 2 * D) / (2 * D) := by
        apply (le_div_iff₀ (show 0 < 2 * D by positivity)).2
        convert hYoungMul using 1; ring
      calc
        _ ≤ (tauB ^ 2 * D ^ 2 + 4 * A * delta ^ 2 * D) / (2 * D) := hYoungDiv
        _ = tauB ^ 2 * D / 2 + 2 * A * delta ^ 2 := by
          field_simp [hDpos.ne']
          ring
    have hidentity :
        -(a - b) * (tauA ^ 2 * a ^ (theta - 1) - tauB ^ 2 * b ^ (theta - 1)) =
          tauB ^ 2 * D - (2 * tauB * delta + delta ^ 2) * X := by
      dsimp [D, X, delta]
      ring
    have hdeltaX : delta ^ 2 * X ≤ delta ^ 2 * a ^ theta :=
      mul_le_mul_of_nonneg_left hXle (sq_nonneg delta)
    have herror : 2 * A + a ^ theta = (1 + 2 / (1 - theta)) * a ^ theta := by
      dsimp [A]
      field_simp [hden.ne']
      ring
    have hmin : min tauA tauB = tauB := min_eq_right htaus'
    rw [hmin]
    change -(a - b) * (tauA ^ 2 * a ^ (theta - 1) - tauB ^ 2 * b ^ (theta - 1)) ≥
      (1 / 2) * tauB ^ 2 * D -
        (1 + 2 / (1 - theta)) * (tauA - tauB) ^ 2 * a ^ theta
    simp only [delta] at hYoung hdeltaX
    nlinarith [hidentity, hYoung, hdeltaX, herror]

private theorem power_cutoff_coercivity_pre (a b theta tauA tauB : ℝ)
    (ha : 0 < a) (hb : 0 < b) (htauA : 0 ≤ tauA) (htauB : 0 ≤ tauB)
    (htheta : theta < 1) :
    -(a - b) * (tauA ^ 2 * a ^ (theta - 1) - tauB ^ 2 * b ^ (theta - 1)) ≥
      (1 / 2) * (min tauA tauB) ^ 2 *
          ((a - b) * (b ^ (theta - 1) - a ^ (theta - 1))) -
        (1 + 2 / (1 - theta)) * (tauA - tauB) ^ 2 * (a ^ theta + b ^ theta) := by
  rcases le_total b a with hba | hab
  · have h := power_cutoff_coercivity_ordered a b theta tauA tauB ha hb hba
      htauA htauB htheta
    have hweight : a ^ theta ≤ a ^ theta + b ^ theta :=
      le_add_of_nonneg_right (Real.rpow_pos_of_pos hb theta).le
    have herr := mul_le_mul_of_nonneg_left hweight (by positivity :
      0 ≤ (1 + 2 / (1 - theta)) * (tauA - tauB) ^ 2)
    nlinarith [h]
  · have h := power_cutoff_coercivity_ordered b a theta tauB tauA hb ha hab
      htauB htauA htheta
    have hD : (b - a) * (a ^ (theta - 1) - b ^ (theta - 1)) =
        (a - b) * (b ^ (theta - 1) - a ^ (theta - 1)) := by ring
    have hmin : min tauB tauA = min tauA tauB := min_comm _ _
    have hdelta : (tauB - tauA) ^ 2 = (tauA - tauB) ^ 2 := by ring
    have hweight : b ^ theta ≤ b ^ theta + a ^ theta :=
      le_add_of_nonneg_right (Real.rpow_pos_of_pos ha theta).le
    have herr := mul_le_mul_of_nonneg_left hweight (by positivity :
      0 ≤ (1 + 2 / (1 - theta)) * (tauA - tauB) ^ 2)
    have hmain :
        (1 / 2) * (min tauB tauA) ^ 2 *
            ((b - a) * (a ^ (theta - 1) - b ^ (theta - 1))) =
          (1 / 2) * (min tauA tauB) ^ 2 *
            ((a - b) * (b ^ (theta - 1) - a ^ (theta - 1))) := by
      rw [hmin, hD]
    have hleft :
        -(a - b) * (tauA ^ 2 * a ^ (theta - 1) - tauB ^ 2 * b ^ (theta - 1)) =
          -(b - a) * (tauB ^ 2 * b ^ (theta - 1) - tauA ^ 2 * a ^ (theta - 1)) := by
      ring
    rw [← hleft, hmain, hdelta] at h
    nlinarith [h, herr]

/-- A division-free-at-zero cutoff coercivity estimate for every real `theta < 1`.

For nonzero `theta`, its main coefficient is `2(1-theta)/theta^2`. At `theta = 0`,
`G(t)=t^(theta/2)` is constant and this power-difference term vanishes; the estimate
still gives the explicit cutoff error bound. -/
@[expose] def powerCutoffMainCoeff (theta : ℝ) : ℝ :=
  if theta = 0 then 0 else 2 * (1 - theta) / theta ^ 2

theorem power_cutoff_coercivity (a b theta tauA tauB : ℝ)
    (ha : 0 < a) (hb : 0 < b) (htauA : 0 ≤ tauA) (htauB : 0 ≤ tauB)
    (htheta : theta < 1) :
    -(a - b) * (tauA ^ 2 * a ^ (theta - 1) - tauB ^ 2 * b ^ (theta - 1)) ≥
      powerCutoffMainCoeff theta * (min tauA tauB) ^ 2 *
          (a ^ (theta / 2) - b ^ (theta / 2)) ^ 2 -
        (1 + 2 / (1 - theta)) * (tauA - tauB) ^ 2 * (a ^ theta + b ^ theta) := by
  have hpre := power_cutoff_coercivity_pre a b theta tauA tauB ha hb htauA htauB htheta
  have hden : 0 < 1 - theta := sub_pos.mpr htheta
  have hpower :
      4 * (1 - theta) * (a ^ (theta / 2) - b ^ (theta / 2)) ^ 2 ≤
        theta ^ 2 * ((a - b) * (b ^ (theta - 1) - a ^ (theta - 1))) := by
    have h := power_reciprocal_coercivity_of_gt_neg_one a b (-theta) ha hb (by linarith)
    have hhalf : -(-theta) / 2 = theta / 2 := by rw [neg_neg]
    have hminus : -(-theta) - 1 = theta - 1 := by rw [neg_neg]
    have hcoeff : -theta + 1 = 1 - theta := by
      rw [sub_eq_add_neg]
      ring
    rw [hhalf, hminus, neg_sq, hcoeff] at h
    simpa only [mul_assoc] using h
  have hDglobal : 0 ≤ (a - b) * (b ^ (theta - 1) - a ^ (theta - 1)) := by
    have hq : theta - 1 ≤ 0 := by linarith
    rcases le_total a b with hab | hba
    · have hpow : b ^ (theta - 1) ≤ a ^ (theta - 1) :=
        Real.rpow_le_rpow_of_nonpos ha hab hq
      have hleft : 0 ≤ -(a - b) := neg_nonneg.mpr (sub_nonpos.mpr hab)
      have hright : 0 ≤ -(b ^ (theta - 1) - a ^ (theta - 1)) :=
        neg_nonneg.mpr (sub_nonpos.mpr hpow)
      calc
        _ = (-(a - b)) * (-(b ^ (theta - 1) - a ^ (theta - 1))) := by ring
        _ ≥ 0 := mul_nonneg hleft hright
    · have hpow : a ^ (theta - 1) ≤ b ^ (theta - 1) :=
        Real.rpow_le_rpow_of_nonpos hb hba hq
      exact mul_nonneg (sub_nonneg.mpr hba) (sub_nonneg.mpr hpow)
  by_cases htheta0 : theta = 0
  · have hcoeff0 : powerCutoffMainCoeff theta = 0 := by
      simp [powerCutoffMainCoeff, htheta0]
    have hG0 : a ^ (theta / 2) - b ^ (theta / 2) = 0 := by
      rw [htheta0]
      simp
    rw [hcoeff0, hG0]
    have hmain : 0 ≤ (1 / 2) * (min tauA tauB) ^ 2 *
        ((a - b) * (b ^ (theta - 1) - a ^ (theta - 1))) :=
      mul_nonneg (by positivity) hDglobal
    nlinarith [hpre, hmain]
  · have hthetaSq : 0 < theta ^ 2 := sq_pos_of_ne_zero htheta0
    have hdiv :
        (4 * (1 - theta) * (a ^ (theta / 2) - b ^ (theta / 2)) ^ 2) / theta ^ 2 ≤
          (a - b) * (b ^ (theta - 1) - a ^ (theta - 1)) := by
      apply (div_le_iff₀ hthetaSq).2
      nlinarith [hpower]
    have hmain :
        powerCutoffMainCoeff theta * (min tauA tauB) ^ 2 *
            (a ^ (theta / 2) - b ^ (theta / 2)) ^ 2 ≤
          (1 / 2) * (min tauA tauB) ^ 2 *
            ((a - b) * (b ^ (theta - 1) - a ^ (theta - 1))) := by
      have hm : 0 ≤ (min tauA tauB) ^ 2 / 2 := by positivity
      calc
        _ = ((min tauA tauB) ^ 2 / 2) *
            ((4 * (1 - theta) * (a ^ (theta / 2) - b ^ (theta / 2)) ^ 2) / theta ^ 2) := by
              simp [powerCutoffMainCoeff, htheta0]
              field_simp [htheta0]
              ring
        _ ≤ ((min tauA tauB) ^ 2 / 2) *
            ((a - b) * (b ^ (theta - 1) - a ^ (theta - 1))) :=
              mul_le_mul_of_nonneg_left hdiv hm
        _ = (1 / 2) * (min tauA tauB) ^ 2 *
            ((a - b) * (b ^ (theta - 1) - a ^ (theta - 1))) := by ring
    nlinarith [hpre, hmain]

end MathLeanDirichletHeatKernelBounds.Internal.Interior

end
