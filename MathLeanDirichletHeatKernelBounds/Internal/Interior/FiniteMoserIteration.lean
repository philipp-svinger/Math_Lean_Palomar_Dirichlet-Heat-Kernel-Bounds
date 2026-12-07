/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Finite upward Moser iteration for an actual one-gain estimate.  The one-gain
estimate is an explicit analytic input; this file does not produce it from a
PDE.  The proof iterates in `ENNReal`, stops at the first exponent reaching
`q`, and then descends to `q` using the finite-measure exponent embedding.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

private theorem finite_geom_sum_identity (x : ℝ) (n : ℕ) :
    (1 - x) * (∑ i ∈ Finset.range n, x ^ i) = 1 - x ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ]
      calc
        (1 - x) * (∑ i ∈ Finset.range n, x ^ i + x ^ n) =
            (1 - x) * (∑ i ∈ Finset.range n, x ^ i) + (1 - x) * x ^ n := by
              rw [mul_add]
        _ = (1 - x ^ n) + (1 - x) * x ^ n := by rw [ih]
        _ = 1 - x ^ (n + 1) := by rw [pow_succ]; ring

/-- Bound a finite geometric sum by its infinite-series value. -/
theorem finite_geom_sum_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1)
    (n : ℕ) :
    (∑ i ∈ Finset.range n, x ^ i) ≤ 1 / (1 - x) := by
  have hden : 0 < 1 - x := sub_pos.mpr hx1
  have hEq : (∑ i ∈ Finset.range n, x ^ i) = (1 - x ^ n) / (1 - x) := by
    apply (eq_div_iff (ne_of_gt hden)).2
    nlinarith [finite_geom_sum_identity x n]
  rw [hEq]
  apply (div_le_div_iff₀ hden hden).2
  nlinarith [pow_nonneg hx0 n]

private theorem finite_weighted_geom_sum_identity (x : ℝ) (n : ℕ) :
    (1 - x) * (∑ i ∈ Finset.range n, ((i : ℝ) + 1) * x ^ i) =
      (∑ i ∈ Finset.range n, x ^ i) - (n : ℝ) * x ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Nat.cast_succ]
      calc
        (1 - x) *
            (∑ i ∈ Finset.range n, ((i : ℝ) + 1) * x ^ i +
              ((n : ℝ) + 1) * x ^ n) =
            (1 - x) * (∑ i ∈ Finset.range n, ((i : ℝ) + 1) * x ^ i) +
              (1 - x) * (((n : ℝ) + 1) * x ^ n) := by rw [mul_add]
        _ = ((∑ i ∈ Finset.range n, x ^ i) - (n : ℝ) * x ^ n) +
              (1 - x) * (((n : ℝ) + 1) * x ^ n) := by rw [ih]
        _ = (∑ i ∈ Finset.range n, x ^ i) + x ^ n -
              ((n : ℝ) + 1) * x ^ (n + 1) := by rw [pow_succ]; ring
        _ = (∑ i ∈ Finset.range n, x ^ i + x ^ n) -
              ((n : ℝ) + 1) * x ^ (n + 1) := by ring

/-- Bound the finite first-moment geometric sum by `(1-x)⁻²`. -/
theorem finite_weighted_geom_sum_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1)
    (n : ℕ) :
    (∑ i ∈ Finset.range n, ((i : ℝ) + 1) * x ^ i) ≤ (1 / (1 - x)) ^ 2 := by
  have hden : 0 < 1 - x := sub_pos.mpr hx1
  have hgeom := finite_geom_sum_le hx0 hx1 n
  have hnum :
      (∑ i ∈ Finset.range n, x ^ i) - (n : ℝ) * x ^ n ≤ 1 / (1 - x) := by
    calc
      (∑ i ∈ Finset.range n, x ^ i) - (n : ℝ) * x ^ n ≤
          ∑ i ∈ Finset.range n, x ^ i := by
            exact sub_le_self _ (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hx0 _))
      _ ≤ 1 / (1 - x) := hgeom
  have hEq :
      (∑ i ∈ Finset.range n, ((i : ℝ) + 1) * x ^ i) =
        ((∑ i ∈ Finset.range n, x ^ i) - (n : ℝ) * x ^ n) / (1 - x) := by
    apply (eq_div_iff (ne_of_gt hden)).2
    nlinarith [finite_weighted_geom_sum_identity x n]
  rw [hEq]
  calc
    _ ≤ (1 / (1 - x)) / (1 - x) := div_le_div_of_nonneg_right hnum hden.le
    _ = (1 / (1 - x)) ^ 2 := by
      field_simp

private theorem half_pow_pos (n : ℕ) : 0 < (1 / 2 : ℝ) ^ n :=
  pow_pos (by norm_num) _

private theorem half_pow_le_one (n : ℕ) : (1 / 2 : ℝ) ^ n ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [pow_succ]
      calc
        (1 / 2 : ℝ) ^ n * (1 / 2) ≤ 1 * (1 / 2) :=
          mul_le_mul_of_nonneg_right ih (by norm_num)
        _ ≤ 1 := by norm_num

/-- Turn a finite product of positive real exponentials into one exponential. -/
theorem finite_prod_ofReal_exp (g : ℕ → ℝ) (n : ℕ) :
    (∏ i ∈ Finset.range n, ENNReal.ofReal (Real.exp (g i))) =
      ENNReal.ofReal (Real.exp (∑ i ∈ Finset.range n, g i)) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.prod_range_succ, ih, Finset.sum_range_succ]
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]

private theorem finite_norm_recurrence_bound {normAt factor : ℕ → ℝ≥0∞}
    (N : ℕ) (hstep : ∀ i, i < N → normAt (i + 1) ≤ factor i * normAt i) :
    ∀ k, k ≤ N → normAt k ≤ (∏ i ∈ Finset.range k, factor i) * normAt 0 := by
  intro k hk
  induction k with
  | zero => simp
  | succ k ih =>
      have hkN : k < N := Nat.lt_of_succ_le hk
      calc
        normAt (k + 1) ≤ factor k * normAt k := hstep k hkN
        _ ≤ factor k * ((∏ i ∈ Finset.range k, factor i) * normAt 0) :=
          mul_le_mul_of_nonneg_left (ih (Nat.le_of_lt hkN)) bot_le
        _ = ((∏ i ∈ Finset.range k, factor i) * factor k) * normAt 0 := by
          calc
            _ = (factor k * (∏ i ∈ Finset.range k, factor i)) * normAt 0 := by
              rw [← mul_assoc]
            _ = ((∏ i ∈ Finset.range k, factor i) * factor k) * normAt 0 := by
              exact congrArg (fun z : ℝ≥0∞ => z * normAt 0)
                (mul_comm (factor k) (∏ i ∈ Finset.range k, factor i))
        _ = (∏ i ∈ Finset.range (k + 1), factor i) * normAt 0 := by
          rw [Finset.prod_range_succ]

private theorem finite_moser_product_bound
    (gamma q eta m A S T C mOut delta p : ℝ)
    (hγ : 1 < gamma) (hq : 0 < q) (hη1 : eta < 1) (hm : 0 < m)
    (hA : 1 ≤ A) (hC : 1 ≤ C) (_hmOut : 0 < mOut)
    (hS : S = gamma / (gamma - 1))
    (hT : T = gamma ^ 2 / (gamma - 1) ^ 2)
    (hCformula : C = Real.exp ((S * Real.log A + T * m * Real.log 2) / (1 - eta)))
    (hmOutformula : mOut = m * S / (1 - eta))
    (hdeltaPos : 0 < delta) (hdeltaLe : delta ≤ 1)
    (hp : 0 < p) (hpη : p < eta * q) (N : ℕ) :
    (∏ i ∈ Finset.range N,
      ENNReal.ofReal (A * (delta * (1 / 2 : ℝ) ^ (i + 1)) ^ (-m)) ^
        (1 / (p * gamma ^ i))) ≤
      ENNReal.ofReal (C * delta ^ (-mOut)) ^ (1 / p - 1 / q) := by
  have hγpos : 0 < gamma := lt_trans zero_lt_one hγ
  have hgammaMinus : 0 < gamma - 1 := by linarith
  have hηgap : 0 < 1 - eta := sub_pos.mpr hη1
  have hApos : 0 < A := lt_of_lt_of_le zero_lt_one hA
  have hEtaBracket : 1 / p ≤ (1 / p - 1 / q) / (1 - eta) := by
    apply (div_le_div_iff₀ hp hηgap).2
    field_simp [hp.ne', hq.ne']
    nlinarith [hpη]
  let rho : ℝ := gamma⁻¹
  have hrhoPos : 0 < rho := by dsimp [rho]; positivity
  have hrhoLt : rho < 1 := by
    exact inv_lt_one_of_one_lt₀ hγ
  have hSgeom : 1 / (1 - rho) = S := by
    rw [hS]
    dsimp [rho]
    field_simp [ne_of_gt hγpos, ne_of_gt hgammaMinus]
  have hTgeom : (1 / (1 - rho)) ^ 2 = T := by
    rw [hSgeom, hS, hT]
    field_simp [ne_of_gt hgammaMinus]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogA : 0 ≤ Real.log A := Real.log_nonneg hA
  have hlogdelta : Real.log delta ≤ 0 := by
    calc
      Real.log delta ≤ Real.log 1 := Real.log_le_log hdeltaPos hdeltaLe
      _ = 0 := Real.log_one
  let L : ℝ := Real.log A - m * Real.log delta
  have hL : 0 ≤ L := by
    dsimp [L]
    nlinarith [mul_nonneg hm.le (neg_nonneg.mpr hlogdelta)]
  have hSpos : 0 < S := by rw [hS]; positivity
  have hTpos : 0 < T := by rw [hT]; positivity
  have hZ : 0 ≤ S * L + T * (m * Real.log 2) := by positivity
  let Cprod : ℝ := C * delta ^ (-mOut)
  have hCpos : 0 < C := lt_of_lt_of_le zero_lt_one hC
  have hCprodPos : 0 < Cprod := by
    dsimp [Cprod]
    exact mul_pos hCpos (Real.rpow_pos_of_pos hdeltaPos _)
  have hlogCprod : Real.log Cprod =
      (S * L + T * (m * Real.log 2)) / (1 - eta) := by
    rw [show Cprod = C * delta ^ (-mOut) by rfl]
    rw [Real.log_mul (ne_of_gt hCpos)
      (ne_of_gt (Real.rpow_pos_of_pos hdeltaPos _))]
    rw [hCformula, Real.log_exp, Real.log_rpow hdeltaPos, hmOutformula]
    dsimp [L]
    field_simp [ne_of_gt hηgap]
    ring
  let invPi : ℕ → ℝ := fun i => 1 / (p * gamma ^ i)
  have hRecip (i : ℕ) : invPi i = (1 / p) * rho ^ i := by
    dsimp [invPi, rho]
    rw [inv_pow]
    field_simp [hp.ne', pow_ne_zero i hγpos.ne']
  let F : ℕ → ℝ := fun i => A * (delta * (1 / 2 : ℝ) ^ (i + 1)) ^ (-m)
  have hFpos (i : ℕ) : 0 < F i := by
    dsimp [F]
    exact mul_pos hApos (Real.rpow_pos_of_pos
      (mul_pos hdeltaPos (half_pow_pos _)) _)
  have hlogHalf : Real.log (1 / 2 : ℝ) = -Real.log 2 := by
    rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.log_inv]
  have hlogGap (i : ℕ) :
      Real.log (delta * (1 / 2 : ℝ) ^ (i + 1)) =
        Real.log delta - ((i : ℝ) + 1) * Real.log 2 := by
    rw [Real.log_mul (ne_of_gt hdeltaPos) (pow_ne_zero _ (by norm_num)),
      Real.log_pow, hlogHalf]
    push_cast
    ring
  have hlogF (i : ℕ) :
      Real.log (F i) = L + m * ((i : ℝ) + 1) * Real.log 2 := by
    dsimp [F]
    rw [Real.log_mul (ne_of_gt hApos)
      (ne_of_gt (Real.rpow_pos_of_pos (mul_pos hdeltaPos (half_pow_pos _)) _)),
      Real.log_rpow (mul_pos hdeltaPos (half_pow_pos _)), hlogGap]
    dsimp [L]
    ring
  let g : ℕ → ℝ := fun i => invPi i * Real.log (F i)
  have hterm (i : ℕ) :
      g i = (1 / p) * (L * rho ^ i +
        (m * Real.log 2) * ((i : ℝ) + 1) * rho ^ i) := by
    dsimp [g]
    rw [hRecip i, hlogF i]
    dsimp [L]
    ring
  have hSumFormula :
      (∑ i ∈ Finset.range N, g i) =
        (1 / p) * (L * (∑ i ∈ Finset.range N, rho ^ i) +
          (m * Real.log 2) *
            (∑ i ∈ Finset.range N, ((i : ℝ) + 1) * rho ^ i)) := by
    have hSumA :
        (∑ i ∈ Finset.range N, (1 / p) * (L * rho ^ i)) =
          (1 / p) * (L * (∑ i ∈ Finset.range N, rho ^ i)) := by
      rw [← Finset.mul_sum, ← Finset.mul_sum]
    have hSumB :
        (∑ i ∈ Finset.range N,
          (1 / p) * ((m * Real.log 2) * ((i : ℝ) + 1) * rho ^ i)) =
          (1 / p) * ((m * Real.log 2) *
            (∑ i ∈ Finset.range N, ((i : ℝ) + 1) * rho ^ i)) := by
      rw [← Finset.mul_sum]
      congr 1
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      ring
    calc
      _ = ∑ i ∈ Finset.range N,
            (1 / p) * (L * rho ^ i +
              (m * Real.log 2) * ((i : ℝ) + 1) * rho ^ i) := by
              apply Finset.sum_congr rfl
              intro i hi
              exact hterm i
      _ = (∑ i ∈ Finset.range N, (1 / p) * (L * rho ^ i)) +
          (∑ i ∈ Finset.range N,
            (1 / p) * ((m * Real.log 2) * ((i : ℝ) + 1) * rho ^ i)) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i hi
        ring
      _ = _ := by rw [hSumA, hSumB]; ring
  have hSumGeom : (∑ i ∈ Finset.range N, rho ^ i) ≤ S := by
    calc
      _ ≤ 1 / (1 - rho) := finite_geom_sum_le hrhoPos.le hrhoLt N
      _ = S := hSgeom
  have hSumWeighted :
      (∑ i ∈ Finset.range N, ((i : ℝ) + 1) * rho ^ i) ≤ T := by
    calc
      _ ≤ (1 / (1 - rho)) ^ 2 :=
        finite_weighted_geom_sum_le hrhoPos.le hrhoLt N
      _ = T := hTgeom
  have hsumInner :
      L * (∑ i ∈ Finset.range N, rho ^ i) +
          (m * Real.log 2) *
            (∑ i ∈ Finset.range N, ((i : ℝ) + 1) * rho ^ i) ≤
        S * L + T * (m * Real.log 2) := by
    nlinarith [
      mul_le_mul_of_nonneg_left hSumGeom hL,
      mul_le_mul_of_nonneg_left hSumWeighted (mul_nonneg hm.le hlog2.le)]
  have hsumg : (∑ i ∈ Finset.range N, g i) ≤
      (1 / p) * (S * L + T * (m * Real.log 2)) := by
    rw [hSumFormula]
    exact mul_le_mul_of_nonneg_left hsumInner (by positivity)
  have hsumExp : Real.exp (∑ i ∈ Finset.range N, g i) ≤
      Cprod ^ (1 / p - 1 / q) := by
    calc
      Real.exp (∑ i ∈ Finset.range N, g i) ≤
          Real.exp ((1 / p) * (S * L + T * (m * Real.log 2))) :=
        Real.exp_le_exp.mpr hsumg
      _ ≤ Real.exp ((1 / p - 1 / q) *
            ((S * L + T * (m * Real.log 2)) / (1 - eta))) := by
        apply Real.exp_le_exp.mpr
        calc
          (1 / p) * (S * L + T * (m * Real.log 2)) ≤
              ((1 / p - 1 / q) / (1 - eta)) *
                (S * L + T * (m * Real.log 2)) :=
            mul_le_mul_of_nonneg_right hEtaBracket hZ
          _ = (1 / p - 1 / q) *
                ((S * L + T * (m * Real.log 2)) / (1 - eta)) := by ring
      _ = Cprod ^ (1 / p - 1 / q) := by
        rw [Real.rpow_def_of_pos hCprodPos, hlogCprod]
        congr 1
        ring
  have hProdEq :
      (∏ i ∈ Finset.range N,
        ENNReal.ofReal (F i) ^ invPi i) =
          ENNReal.ofReal (Real.exp (∑ i ∈ Finset.range N, g i)) := by
    calc
      _ = ∏ i ∈ Finset.range N, ENNReal.ofReal (Real.exp (g i)) := by
        apply Finset.prod_congr rfl
        intro i hi
        rw [ENNReal.ofReal_rpow_of_pos (hFpos i), Real.rpow_def_of_pos (hFpos i)]
        apply congrArg ENNReal.ofReal
        apply congrArg Real.exp
        dsimp [g]
        ring
      _ = ENNReal.ofReal (Real.exp (∑ i ∈ Finset.range N, g i)) :=
        finite_prod_ofReal_exp g N
  calc
    (∏ i ∈ Finset.range N,
      ENNReal.ofReal (A * (delta * (1 / 2 : ℝ) ^ (i + 1)) ^ (-m)) ^
        (1 / (p * gamma ^ i))) =
        ENNReal.ofReal (Real.exp (∑ i ∈ Finset.range N, g i)) := by
          simpa only [F, invPi] using hProdEq
    _ ≤ ENNReal.ofReal (Cprod ^ (1 / p - 1 / q)) :=
      ENNReal.ofReal_le_ofReal hsumExp
    _ = ENNReal.ofReal Cprod ^ (1 / p - 1 / q) :=
      (ENNReal.ofReal_rpow_of_pos hCprodPos).symm
    _ = ENNReal.ofReal (C * delta ^ (-mOut)) ^ (1 / p - 1 / q) := rfl

private theorem finite_moser_iteration_at {α : Type*} [MeasurableSpace α]
    (theta gamma q eta m A S T C mOut : ℝ)
    (hθ0 : 0 < theta) (hγ : 1 < gamma) (hq : 0 < q)
    (hη1 : eta < 1) (hm : 0 < m) (hA : 1 ≤ A)
    (hC : 1 ≤ C) (hmOut : 0 < mOut)
    (hS : S = gamma / (gamma - 1))
    (hT : T = gamma ^ 2 / (gamma - 1) ^ 2)
    (hCformula : C = Real.exp ((S * Real.log A + T * m * Real.log 2) / (1 - eta)))
    (hmOutformula : mOut = m * S / (1 - eta))
    (μ : Measure α) (hμ : μ Set.univ ≤ 1)
    (f : α → ℝ) (hf : Measurable f)
    (U : ℝ → Set α)
    (hUmeas : ∀ r, theta ≤ r → r < 1 → MeasurableSet (U r))
    (hUnested : ∀ r R, theta ≤ r → r ≤ R → R < 1 → U r ⊆ U R)
    (hsource : ∀ R : ℝ, theta < R → R < 1 →
      ∀ p : ℝ, 0 < p → p < q →
        eLpNorm f (ENNReal.ofReal p) (μ.restrict (U R)) < ∞)
    (hgain : ∀ r R : ℝ, theta ≤ r → r < R → R < 1 →
      ∀ p : ℝ, 0 < p → p < q →
        eLpNorm f (ENNReal.ofReal (p * gamma)) (μ.restrict (U r)) ≤
          ENNReal.ofReal (A * (R - r) ^ (-m)) ^ (1 / p) *
            eLpNorm f (ENNReal.ofReal p) (μ.restrict (U R)))
    (r R p : ℝ) (hθr : theta ≤ r) (hrR : r < R) (hR1 : R < 1)
    (hp : 0 < p) (hpmin : p < min 1 (eta * q)) :
    (eLpNorm f (ENNReal.ofReal q) (μ.restrict (U r)) ≤
      ENNReal.ofReal (C * (R - r) ^ (-mOut)) ^ (1 / p - 1 / q) *
        eLpNorm f (ENNReal.ofReal p) (μ.restrict (U R))) ∧
    eLpNorm f (ENNReal.ofReal q) (μ.restrict (U r)) < ∞ := by
  have hγpos : 0 < gamma := lt_trans zero_lt_one hγ
  have hpη : p < eta * q := lt_of_lt_of_le hpmin (min_le_right _ _)
  have hηq : eta * q < q := by
    simpa only [one_mul] using (mul_lt_mul_of_pos_right hη1 hq)
  have hpq : p < q := hpη.trans hηq
  have hdeltaPos : 0 < R - r := sub_pos.mpr hrR
  have hdeltaLe : R - r ≤ 1 := by
    linarith [hθ0, hθr, hR1]
  let delta : ℝ := R - r
  let rad : ℕ → ℝ := fun i => r + delta * (1 / 2 : ℝ) ^ i
  have hdeltaPos' : 0 < delta := by dsimp [delta]; exact hdeltaPos
  have hdeltaLe' : delta ≤ 1 := by dsimp [delta]; exact hdeltaLe
  have hRadGt (i : ℕ) : r < rad i := by
    dsimp [rad]
    have hpos := mul_pos hdeltaPos' (half_pow_pos i)
    linarith
  have hRadLe (i : ℕ) : rad i ≤ R := by
    dsimp [rad]
    calc
      r + delta * (1 / 2 : ℝ) ^ i ≤ r + delta * 1 :=
        add_le_add le_rfl
          (mul_le_mul_of_nonneg_left (half_pow_le_one i) hdeltaPos'.le)
      _ = R := by dsimp [delta]; ring
  have hRadTheta (i : ℕ) : theta ≤ rad i :=
    le_trans hθr (le_of_lt (hRadGt i))
  have hRadTop (i : ℕ) : rad i < 1 := (hRadLe i).trans_lt hR1
  have hRadZero : rad 0 = R := by
    dsimp [rad, delta]
    ring
  have hRadGap (i : ℕ) :
      rad i - rad (i + 1) = delta * (1 / 2 : ℝ) ^ (i + 1) := by
    dsimp [rad]
    rw [pow_succ]
    ring
  have hRadStepPos (i : ℕ) : 0 < rad i - rad (i + 1) := by
    rw [hRadGap]
    exact mul_pos hdeltaPos' (half_pow_pos _)
  have hRadiiNested (i : ℕ) : rad (i + 1) < rad i :=
    sub_pos.mp (hRadStepPos i)
  let pi : ℕ → ℝ := fun i => p * gamma ^ i
  let invPi : ℕ → ℝ := fun i => 1 / (p * gamma ^ i)
  have hpiPos (i : ℕ) : 0 < pi i := by
    dsimp [pi]
    exact mul_pos hp (pow_pos hγpos _)
  have hExistsN : ∃ n : ℕ, q ≤ p * gamma ^ n := by
    have hEv : ∀ᶠ n : ℕ in Filter.atTop, q / p < gamma ^ n :=
      (tendsto_pow_atTop_atTop_of_one_lt hγ).eventually_gt_atTop _
    obtain ⟨n, hn⟩ := hEv.exists
    refine ⟨n, le_of_lt ?_⟩
    have hn' := (div_lt_iff₀ hp).mp hn
    nlinarith [hn']
  let N : ℕ := Nat.find hExistsN
  have hNspec : q ≤ pi N := by
    dsimp [N, pi]
    exact Nat.find_spec hExistsN
  have hNmin : ∀ i : ℕ, i < N → pi i < q := by
    intro i hi
    dsimp [N, pi]
    exact lt_of_not_ge (Nat.find_min hExistsN hi)
  have hFpos (i : ℕ) :
      0 < A * (delta * (1 / 2 : ℝ) ^ (i + 1)) ^ (-m) := by
    exact mul_pos (lt_of_lt_of_le zero_lt_one hA)
      (Real.rpow_pos_of_pos (mul_pos hdeltaPos' (half_pow_pos _)) _)
  let F : ℕ → ℝ := fun i => A * (delta * (1 / 2 : ℝ) ^ (i + 1)) ^ (-m)
  let factor : ℕ → ℝ≥0∞ := fun i => ENNReal.ofReal (F i) ^ invPi i
  let P : ℕ → ℝ≥0∞ := fun k => ∏ i ∈ Finset.range k, factor i
  let normAt : ℕ → ℝ≥0∞ := fun i =>
    eLpNorm f (ENNReal.ofReal (pi i)) (μ.restrict (U (rad i)))
  have hStep (i : ℕ) (hi : i < N) : normAt (i + 1) ≤ factor i * normAt i := by
    have h := hgain (rad (i + 1)) (rad i) (hRadTheta (i + 1))
      (hRadiiNested i) (hRadTop i) (pi i) (hpiPos i) (hNmin i hi)
    have hExponent : pi i * gamma = pi (i + 1) := by
      dsimp [pi]
      rw [pow_succ]
      ring
    have hRadius : A * (rad i - rad (i + 1)) ^ (-m) = F i := by
      rw [hRadGap i]
    have hPower : 1 / pi i = invPi i := by
      rfl
    rw [hExponent, hRadius, hPower] at h
    simpa only [normAt, factor, pi, F] using h
  have hFactorFinite (i : ℕ) : factor i < ∞ := by
    dsimp [factor]
    rw [ENNReal.ofReal_rpow_of_pos (hFpos i)]
    exact ENNReal.ofReal_lt_top
  have hsourceAt (i : ℕ) (hi : i < N) : normAt i < ∞ := by
    have h := hsource (rad i) (lt_of_le_of_lt hθr (hRadGt i))
      (hRadTop i) (pi i) (hpiPos i) (hNmin i hi)
    simpa only [normAt] using h
  have hnormFinite (k : ℕ) (hk : k ≤ N) : normAt k < ∞ := by
    cases k with
    | zero =>
        have htheta0 : theta < rad 0 := by
          rw [hRadZero]
          exact lt_of_le_of_lt hθr hrR
        have hsource0 := hsource (rad 0) htheta0 (hRadTop 0) p hp hpq
        simpa only [normAt, pi, pow_zero, mul_one, hRadZero] using hsource0
    | succ j =>
        have hjN : j < N := Nat.lt_of_succ_le hk
        have hfinite := hsourceAt j hjN
        exact lt_of_le_of_lt (hStep j hjN)
          (ENNReal.mul_lt_top (hFactorFinite j) hfinite)
  have hIter := finite_norm_recurrence_bound N hStep
  have hPbound : P N ≤
      ENNReal.ofReal (C * delta ^ (-mOut)) ^ (1 / p - 1 / q) := by
    have h := finite_moser_product_bound gamma q eta m A S T C mOut delta p
      hγ hq hη1 hm hA hC hmOut hS hT hCformula hmOutformula
      hdeltaPos' hdeltaLe' hp hpη N
    simpa only [P, factor, F, invPi] using h
  have hmassN : (μ.restrict (U (rad N))) Set.univ ≤ 1 := by
    rw [Measure.restrict_apply' (hUmeas (rad N) (hRadTheta N) (hRadTop N))]
    exact (measure_mono Set.inter_subset_left).trans hμ
  have hpiNpos : 0 < pi N := hpiPos N
  have hExpMass : 0 ≤ 1 / q - 1 / pi N := by
    have hInv : 1 / pi N ≤ 1 / q := by
      apply (div_le_div_iff₀ hpiNpos hq).2
      nlinarith [hNspec]
    linarith
  have hMassPow :
      (μ.restrict (U (rad N)) Set.univ) ^ (1 / q - 1 / pi N) ≤ 1 := by
    calc
      _ ≤ (1 : ℝ≥0∞) ^ (1 / q - 1 / pi N) :=
        ENNReal.rpow_le_rpow hmassN hExpMass
      _ = 1 := ENNReal.one_rpow _
  have hEmbed :
      eLpNorm f (ENNReal.ofReal q) (μ.restrict (U (rad N))) ≤ normAt N := by
    have hExp : ENNReal.ofReal q ≤ ENNReal.ofReal (pi N) :=
      ENNReal.ofReal_le_ofReal hNspec
    have hcompare := eLpNorm_le_eLpNorm_mul_rpow_measure_univ
      (f := f) (μ := μ.restrict (U (rad N))) hExp
      (hf.aestronglyMeasurable.restrict)
    have hcompare' :
        eLpNorm f (ENNReal.ofReal q) (μ.restrict (U (rad N))) ≤
          normAt N * (μ.restrict (U (rad N)) Set.univ) ^
            (1 / q - 1 / pi N) := by
      simpa only [normAt, ENNReal.toReal_ofReal hq.le,
        ENNReal.toReal_ofReal (hpiNpos.le)] using hcompare
    calc
      eLpNorm f (ENNReal.ofReal q) (μ.restrict (U (rad N))) ≤
          normAt N * (μ.restrict (U (rad N)) Set.univ) ^
            (1 / q - 1 / pi N) := hcompare'
      _ ≤ normAt N * 1 := mul_le_mul_of_nonneg_left hMassPow bot_le
      _ = normAt N := by simp only [mul_one]
  have htargetSet : U r ⊆ U (rad N) :=
    hUnested r (rad N) hθr (le_of_lt (hRadGt N)) (hRadTop N)
  have htargetMeasure : μ.restrict (U r) ≤ μ.restrict (U (rad N)) :=
    Measure.restrict_mono htargetSet le_rfl
  have htargetNorm : eLpNorm f (ENNReal.ofReal q) (μ.restrict (U r)) ≤
      eLpNorm f (ENNReal.ofReal q) (μ.restrict (U (rad N))) :=
    eLpNorm_mono_measure f htargetMeasure
  have htargetFinite : eLpNorm f (ENNReal.ofReal q) (μ.restrict (U r)) < ∞ :=
    lt_of_le_of_lt (htargetNorm.trans hEmbed) (hnormFinite N le_rfl)
  have hnormAtZero :
      normAt 0 = eLpNorm f (ENNReal.ofReal p) (μ.restrict (U R)) := by
    simp only [normAt, pi, pow_zero, mul_one, hRadZero]
  have hreverse :
      eLpNorm f (ENNReal.ofReal q) (μ.restrict (U r)) ≤
        ENNReal.ofReal (C * delta ^ (-mOut)) ^ (1 / p - 1 / q) *
          eLpNorm f (ENNReal.ofReal p) (μ.restrict (U R)) := by
    calc
      eLpNorm f (ENNReal.ofReal q) (μ.restrict (U r)) ≤
          eLpNorm f (ENNReal.ofReal q) (μ.restrict (U (rad N))) := htargetNorm
      _ ≤ normAt N := hEmbed
      _ ≤ P N * normAt 0 := hIter N le_rfl
      _ ≤ ENNReal.ofReal (C * delta ^ (-mOut)) ^ (1 / p - 1 / q) * normAt 0 :=
        mul_le_mul_of_nonneg_right hPbound bot_le
      _ = ENNReal.ofReal (C * delta ^ (-mOut)) ^ (1 / p - 1 / q) *
          eLpNorm f (ENNReal.ofReal p) (μ.restrict (U R)) := by
        rw [hnormAtZero]
  constructor
  · simpa only [delta] using hreverse
  · exact htargetFinite

/-- Derive the reverse-q/p family required by the finite-target
Bombieri--Giusti estimate from an actual finite Moser one-gain inequality.
The constants depend only on `(gamma,q,eta,m,A)` and are selected before the
measure, function, or nested family.  The source p-norms remain genuine finite
norm hypotheses.  The conclusion also derives q-finiteness on every proper
radius. -/
theorem finite_moser_iteration_reverse_family_exists {α : Type*} [MeasurableSpace α]
    (theta gamma q eta m A : ℝ)
    (hθ0 : 0 < theta) (_hθ1 : theta < 1) (hγ : 1 < gamma) (hq : 0 < q)
    (hη0 : 0 < eta) (hη1 : eta < 1) (hm : 0 < m) (hA : 1 ≤ A) :
    ∃ C mOut : ℝ, 1 ≤ C ∧ 0 < mOut ∧
      ∀ μ : Measure α, μ Set.univ ≤ 1 →
      ∀ f : α → ℝ, Measurable f →
      ∀ U : ℝ → Set α,
        (∀ r, theta ≤ r → r < 1 → MeasurableSet (U r)) →
        (∀ r R, theta ≤ r → r ≤ R → R < 1 → U r ⊆ U R) →
        (∀ R : ℝ, theta < R → R < 1 →
          ∀ p : ℝ, 0 < p → p < q →
            eLpNorm f (ENNReal.ofReal p) (μ.restrict (U R)) < ∞) →
        (∀ r R : ℝ, theta ≤ r → r < R → R < 1 →
          ∀ p : ℝ, 0 < p → p < q →
            eLpNorm f (ENNReal.ofReal (p * gamma)) (μ.restrict (U r)) ≤
              ENNReal.ofReal (A * (R - r) ^ (-m)) ^ (1 / p) *
                eLpNorm f (ENNReal.ofReal p) (μ.restrict (U R))) →
        (∀ r R : ℝ, theta ≤ r → r < R → R < 1 →
          ∀ p : ℝ, 0 < p → p < min 1 (eta * q) →
            eLpNorm f (ENNReal.ofReal q) (μ.restrict (U r)) ≤
              ENNReal.ofReal (C * (R - r) ^ (-mOut)) ^ (1 / p - 1 / q) *
                eLpNorm f (ENNReal.ofReal p) (μ.restrict (U R))) ∧
        (∀ r : ℝ, theta ≤ r → r < 1 →
          eLpNorm f (ENNReal.ofReal q) (μ.restrict (U r)) < ∞) := by
  let S : ℝ := gamma / (gamma - 1)
  let T : ℝ := gamma ^ 2 / (gamma - 1) ^ 2
  let C : ℝ := Real.exp ((S * Real.log A + T * m * Real.log 2) / (1 - eta))
  let mOut : ℝ := m * S / (1 - eta)
  have hgammaMinus : 0 < gamma - 1 := by linarith
  have hSpos : 0 < S := by dsimp [S]; positivity
  have hTpos : 0 < T := by dsimp [T]; positivity
  have hEtaGap : 0 < 1 - eta := sub_pos.mpr hη1
  have hlogA : 0 ≤ Real.log A := Real.log_nonneg hA
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hCexp : 0 ≤ (S * Real.log A + T * m * Real.log 2) / (1 - eta) := by
    apply div_nonneg
    · positivity
    · exact hEtaGap.le
  have hC : 1 ≤ C := by
    dsimp [C]
    calc
      1 = Real.exp 0 := Real.exp_zero.symm
      _ ≤ Real.exp ((S * Real.log A + T * m * Real.log 2) / (1 - eta)) :=
        Real.exp_le_exp.mpr hCexp
  have hmOut : 0 < mOut := by
    dsimp [mOut]
    exact div_pos (mul_pos hm hSpos) hEtaGap
  refine ⟨C, mOut, hC, hmOut, ?_⟩
  intro μ hμ f hf U hUmeas hUnested hsource hgain
  constructor
  · intro r R hθr hrR hR1 p hp hpmin
    exact (finite_moser_iteration_at theta gamma q eta m A S T C mOut
      hθ0 hγ hq hη1 hm hA hC hmOut
      (by rfl) (by rfl) (by rfl) (by rfl)
      μ hμ f hf U hUmeas hUnested hsource hgain
      r R p hθr hrR hR1 hp hpmin).1
  · intro r hθr hr1
    let R : ℝ := (r + 1) / 2
    let p : ℝ := min 1 (eta * q) / 2
    have hrR : r < R := by dsimp [R]; linarith
    have hR1 : R < 1 := by dsimp [R]; linarith
    have hminpos : 0 < min 1 (eta * q) := lt_min one_pos (mul_pos hη0 hq)
    have hp : 0 < p := by dsimp [p]; positivity
    have hpmin : p < min 1 (eta * q) := by dsimp [p]; linarith
    exact (finite_moser_iteration_at theta gamma q eta m A S T C mOut
      hθ0 hγ hq hη1 hm hA hC hmOut
      (by rfl) (by rfl) (by rfl) (by rfl)
      μ hμ f hf U hUmeas hUnested hsource hgain
      r R p hθr hrR hR1 hp hpmin).2

end MathLeanDirichletHeatKernelBounds.Internal.Interior
