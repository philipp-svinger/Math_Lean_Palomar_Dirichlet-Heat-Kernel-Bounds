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
import MathLeanDirichletHeatKernelBounds.Internal.Interior.FiniteMoserIteration
import MathLeanDirichletHeatKernelBounds.Internal.Interior.UniformMomentEssSup

/-! Negative-power Moser iteration from a polynomial one-step gain to an infinity-exponent bound.
See Kassmann–Weidner's Lemma MSgen. -/

public section

open MeasureTheory Filter
open scoped ENNReal

namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

private theorem infinite_half_pow_pos (n : ℕ) : 0 < (1 / 2 : ℝ) ^ n :=
  pow_pos (by norm_num) _

private theorem infinite_half_pow_le_one (n : ℕ) : (1 / 2 : ℝ) ^ n ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [pow_succ]
      calc
        (1 / 2 : ℝ) ^ n * (1 / 2) ≤ 1 * (1 / 2) :=
          mul_le_mul_of_nonneg_right ih (by norm_num)
        _ ≤ 1 := by norm_num

private theorem infinite_one_le_pow_of_one_le {x : ℝ} (hx : 1 ≤ x) (n : ℕ) :
    1 ≤ x ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [pow_succ]
      calc
        1 = 1 * 1 := by ring
        _ ≤ x ^ n * x := mul_le_mul ih hx (by norm_num) (by linarith)

private theorem infinite_norm_recurrence_bound {normAt factor : ℕ → ℝ≥0∞}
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

private theorem sum_weighted_geometric_le
    {p a b rho S T : ℝ} (hp : 0 < p) (ha : 0 ≤ a) (hb₀ : 0 ≤ b)
    (hrhoPos : 0 < rho) (hrhoLt : rho < 1)
    (hSgeom : 1 / (1 - rho) = S) (hTgeom : (1 / (1 - rho)) ^ 2 = T)
    (N : ℕ) (g : ℕ → ℝ)
    (hTermBound : ∀ i : ℕ, g i ≤ (1 / p) *
      (a * rho ^ i + b * ((i : ℝ) + 1) * rho ^ i)) :
    (∑ i ∈ Finset.range N, g i) ≤ (1 / p) * (S * a + T * b) := by
  have hSumA :
      (∑ i ∈ Finset.range N, (1 / p) * (a * rho ^ i)) =
        (1 / p) * (a * (∑ i ∈ Finset.range N, rho ^ i)) := by
    rw [← Finset.mul_sum, ← Finset.mul_sum]
  have hSumB :
      (∑ i ∈ Finset.range N,
        (1 / p) * (b * ((i : ℝ) + 1) * rho ^ i)) =
        (1 / p) * (b *
          (∑ i ∈ Finset.range N, ((i : ℝ) + 1) * rho ^ i)) := by
    rw [← Finset.mul_sum]
    congr 1
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  have hSumTermwise :
      (∑ i ∈ Finset.range N, g i) ≤
        ∑ i ∈ Finset.range N,
          (1 / p) * (a * rho ^ i + b * ((i : ℝ) + 1) * rho ^ i) := by
    apply Finset.sum_le_sum
    intro i hi
    exact hTermBound i
  have hSumRhsFormula :
      (∑ i ∈ Finset.range N,
        (1 / p) * (a * rho ^ i + b * ((i : ℝ) + 1) * rho ^ i)) =
        (1 / p) *
          (a * (∑ i ∈ Finset.range N, rho ^ i) +
            b * (∑ i ∈ Finset.range N, ((i : ℝ) + 1) * rho ^ i)) := by
    calc
      _ = ∑ i ∈ Finset.range N,
          ((1 / p) * (a * rho ^ i) +
            (1 / p) * (b * ((i : ℝ) + 1) * rho ^ i)) := by
              apply Finset.sum_congr rfl
              intro i hi
              ring
      _ = (∑ i ∈ Finset.range N, (1 / p) * (a * rho ^ i)) +
          (∑ i ∈ Finset.range N,
            (1 / p) * (b * ((i : ℝ) + 1) * rho ^ i)) := by
              rw [← Finset.sum_add_distrib]
      _ = _ := by rw [hSumA, hSumB]; ring
  have hSumGeom :
      (∑ i ∈ Finset.range N, rho ^ i) ≤ S := by
    calc
      _ ≤ 1 / (1 - rho) := finite_geom_sum_le hrhoPos.le hrhoLt N
      _ = S := hSgeom
  have hSumWeighted :
      (∑ i ∈ Finset.range N, ((i : ℝ) + 1) * rho ^ i) ≤ T := by
    calc
      _ ≤ (1 / (1 - rho)) ^ 2 :=
        finite_weighted_geom_sum_le hrhoPos.le hrhoLt N
      _ = T := hTgeom
  have hSumInner :
      a * (∑ i ∈ Finset.range N, rho ^ i) +
          b * (∑ i ∈ Finset.range N, ((i : ℝ) + 1) * rho ^ i) ≤
        S * a + T * b := by
    calc
      _ ≤ a * S + b * T :=
        add_le_add
          (mul_le_mul_of_nonneg_left hSumGeom ha)
          (mul_le_mul_of_nonneg_left hSumWeighted hb₀)
      _ = S * a + T * b := by ring
  have hsumg :
      (∑ i ∈ Finset.range N, g i) ≤ (1 / p) * (S * a + T * b) := by
    calc
      _ ≤ ∑ i ∈ Finset.range N,
          (1 / p) * (a * rho ^ i + b * ((i : ℝ) + 1) * rho ^ i) := hSumTermwise
      _ = (1 / p) *
          (a * (∑ i ∈ Finset.range N, rho ^ i) +
            b * (∑ i ∈ Finset.range N, ((i : ℝ) + 1) * rho ^ i)) :=
        hSumRhsFormula
      _ ≤ (1 / p) * (S * a + T * b) :=
        mul_le_mul_of_nonneg_left hSumInner (by positivity)
  exact hsumg

/-- The finite scalar products in the infinite iteration have a bound
independent of the stopping index. -/
private theorem infinite_moser_product_bound
    (gamma m A S T C mOut delta p : ℝ)
    (hγ : 1 < gamma) (hm : 0 < m) (hA : 1 ≤ A)
    (hS : S = gamma / (gamma - 1))
    (hT : T = gamma ^ 2 / (gamma - 1) ^ 2)
    (hC : C = Real.exp (S * Real.log A + T * m * (Real.log gamma + Real.log 2)))
    (hmOut : mOut = m * S)
    (hdeltaPos : 0 < delta) (hdeltaLe : delta ≤ 1) (hp : 0 < p)
    (N : ℕ) :
    (∏ i ∈ Finset.range N,
      ENNReal.ofReal
        (A * ((1 + p * gamma ^ i) ^ m *
          (delta * (1 / 2 : ℝ) ^ (i + 1)) ^ (-m))) ^
          (1 / (p * gamma ^ i))) ≤
      ENNReal.ofReal
        (C * (1 + p) ^ mOut * delta ^ (-mOut)) ^ (1 / p) := by
  have hγpos : 0 < gamma := lt_trans zero_lt_one hγ
  have hgammaMinus : 0 < gamma - 1 := by linarith
  have hApos : 0 < A := lt_of_lt_of_le zero_lt_one hA
  let rho : ℝ := gamma⁻¹
  have hrhoPos : 0 < rho := by dsimp [rho]; positivity
  have hrhoLt : rho < 1 := inv_lt_one_of_one_lt₀ hγ
  have hSgeom : 1 / (1 - rho) = S := by
    rw [hS]
    dsimp [rho]
    field_simp [ne_of_gt hγpos, ne_of_gt hgammaMinus]
  have hTgeom : (1 / (1 - rho)) ^ 2 = T := by
    rw [hSgeom, hS, hT]
    field_simp [ne_of_gt hgammaMinus]
  have hlogA : 0 ≤ Real.log A := Real.log_nonneg hA
  have hlogGamma : 0 < Real.log gamma := Real.log_pos hγ
  have hlogTwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogDelta : Real.log delta ≤ 0 := by
    calc
      Real.log delta ≤ Real.log 1 := Real.log_le_log hdeltaPos hdeltaLe
      _ = 0 := Real.log_one
  have hlogOnePlus : 0 ≤ Real.log (1 + p) :=
    Real.log_nonneg (by linarith : 1 ≤ 1 + p)
  let a : ℝ := Real.log A + m * Real.log (1 + p) - m * Real.log delta
  let b : ℝ := m * (Real.log gamma + Real.log 2)
  have ha : 0 ≤ a := by
    dsimp [a]
    nlinarith [mul_nonneg hm.le hlogOnePlus,
      mul_nonneg hm.le (neg_nonneg.mpr hlogDelta)]
  have hb : 0 < b := by
    dsimp [b]
    positivity
  have hQpos :
      0 < C * (1 + p) ^ mOut * delta ^ (-mOut) := by
    rw [hC]
    exact mul_pos (mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos (by linarith) _))
      (Real.rpow_pos_of_pos hdeltaPos _)
  let Q : ℝ := C * (1 + p) ^ mOut * delta ^ (-mOut)
  have hCpos : 0 < C := by rw [hC]; exact Real.exp_pos _
  have hbaseOnePos : 0 < (1 + p) ^ mOut :=
    Real.rpow_pos_of_pos (by linarith) _
  have hgapOnePos : 0 < delta ^ (-mOut) :=
    Real.rpow_pos_of_pos hdeltaPos _
  have hlogQ : Real.log Q = S * a + T * b := by
    dsimp [Q]
    rw [Real.log_mul (ne_of_gt (mul_pos hCpos hbaseOnePos))
        (ne_of_gt hgapOnePos)]
    rw [Real.log_mul (ne_of_gt hCpos) (ne_of_gt hbaseOnePos)]
    rw [Real.log_rpow (by linarith : 0 < 1 + p),
      Real.log_rpow hdeltaPos, hC, Real.log_exp]
    dsimp [a, b]
    rw [hmOut]
    ring
  have hlogHalf : Real.log (1 / 2 : ℝ) = -Real.log 2 := by
    rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.log_inv]
  have hlogGap (i : ℕ) :
      Real.log (delta * (1 / 2 : ℝ) ^ (i + 1)) =
        Real.log delta - ((i : ℝ) + 1) * Real.log 2 := by
    rw [Real.log_mul (ne_of_gt hdeltaPos)
        (pow_ne_zero _ (by norm_num : (1 / 2 : ℝ) ≠ 0)),
      Real.log_pow, hlogHalf]
    push_cast
    ring
  have hgammaPow (i : ℕ) : 1 ≤ gamma ^ i :=
    infinite_one_le_pow_of_one_le hγ.le i
  have hlogPi (i : ℕ) :
      Real.log (1 + p * gamma ^ i) ≤ Real.log (1 + p) + (i : ℝ) * Real.log gamma := by
    have hPiLe : 1 + p * gamma ^ i ≤ (1 + p) * gamma ^ i := by
      calc
        1 + p * gamma ^ i ≤ gamma ^ i + p * gamma ^ i :=
          add_le_add (hgammaPow i) le_rfl
        _ = (1 + p) * gamma ^ i := by ring
    calc
      Real.log (1 + p * gamma ^ i) ≤ Real.log ((1 + p) * gamma ^ i) :=
        Real.log_le_log (by positivity) hPiLe
      _ = Real.log (1 + p) + (i : ℝ) * Real.log gamma := by
        rw [Real.log_mul (ne_of_gt (by linarith))
          (pow_ne_zero _ hγpos.ne'), Real.log_pow]
  let F : ℕ → ℝ := fun i =>
    A * ((1 + p * gamma ^ i) ^ m *
      (delta * (1 / 2 : ℝ) ^ (i + 1)) ^ (-m))
  have hbasePos (i : ℕ) : 0 < 1 + p * gamma ^ i := by positivity
  have hgapPos (i : ℕ) : 0 < delta * (1 / 2 : ℝ) ^ (i + 1) :=
    mul_pos hdeltaPos (infinite_half_pow_pos _)
  have hFpos (i : ℕ) : 0 < F i := by
    dsimp [F]
    exact mul_pos hApos (mul_pos
      (Real.rpow_pos_of_pos (hbasePos i) _)
      (Real.rpow_pos_of_pos (hgapPos i) _))
  have hlogF (i : ℕ) :
      Real.log (F i) =
        Real.log A + m * Real.log (1 + p * gamma ^ i) -
          m * Real.log delta + m * ((i : ℝ) + 1) * Real.log 2 := by
    dsimp [F]
    rw [Real.log_mul (ne_of_gt hApos)
        (ne_of_gt (mul_pos
          (Real.rpow_pos_of_pos (hbasePos i) _)
          (Real.rpow_pos_of_pos (hgapPos i) _)))]
    rw [Real.log_mul
        (ne_of_gt (Real.rpow_pos_of_pos (hbasePos i) _))
        (ne_of_gt (Real.rpow_pos_of_pos (hgapPos i) _))]
    rw [Real.log_rpow (hbasePos i), Real.log_rpow (hgapPos i), hlogGap i]
    ring
  have hlogFBound (i : ℕ) :
      Real.log (F i) ≤ a + b * ((i : ℝ) + 1) := by
    rw [hlogF i]
    have hmPi := mul_le_mul_of_nonneg_left (hlogPi i) hm.le
    have hGammaExtra : 0 ≤ m * Real.log gamma :=
      mul_nonneg hm.le hlogGamma.le
    calc
      Real.log A + m * Real.log (1 + p * gamma ^ i) -
          m * Real.log delta + m * ((i : ℝ) + 1) * Real.log 2
        ≤ Real.log A + m * (Real.log (1 + p) + (i : ℝ) * Real.log gamma) -
            m * Real.log delta + m * ((i : ℝ) + 1) * Real.log 2 := by
              nlinarith only [hmPi]
      _ ≤ a + b * ((i : ℝ) + 1) := by
        dsimp [a, b]
        nlinarith only [hGammaExtra]
  let invPi : ℕ → ℝ := fun i => 1 / (p * gamma ^ i)
  have hRecip (i : ℕ) : invPi i = (1 / p) * rho ^ i := by
    dsimp [invPi, rho]
    rw [inv_pow]
    field_simp [hp.ne', pow_ne_zero i hγpos.ne']
  let g : ℕ → ℝ := fun i => invPi i * Real.log (F i)
  have hTermBound (i : ℕ) :
      g i ≤ (1 / p) *
        (a * rho ^ i + b * ((i : ℝ) + 1) * rho ^ i) := by
    have hRhoPow : 0 ≤ rho ^ i := pow_nonneg hrhoPos.le _
    have hCoeff : 0 ≤ (1 / p) * rho ^ i := mul_nonneg (by positivity) hRhoPow
    calc
      g i = ((1 / p) * rho ^ i) * Real.log (F i) := by
        dsimp [g]
        rw [hRecip i]
      _ ≤ ((1 / p) * rho ^ i) * (a + b * ((i : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left (hlogFBound i) hCoeff
      _ = (1 / p) *
          (a * rho ^ i + b * ((i : ℝ) + 1) * rho ^ i) := by ring
  have hsumg := sum_weighted_geometric_le hp ha hb.le hrhoPos hrhoLt hSgeom hTgeom N g hTermBound
  have hsumExp :
      Real.exp (∑ i ∈ Finset.range N, g i) ≤ Q ^ (1 / p) := by
    calc
      Real.exp (∑ i ∈ Finset.range N, g i) ≤
          Real.exp ((1 / p) * (S * a + T * b)) :=
        Real.exp_le_exp.mpr hsumg
      _ = Q ^ (1 / p) := by
        rw [Real.rpow_def_of_pos hQpos, hlogQ]
        congr 1
        ring
  have hProdEq :
      (∏ i ∈ Finset.range N, ENNReal.ofReal (F i) ^ invPi i) =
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
      ENNReal.ofReal
        (A * ((1 + p * gamma ^ i) ^ m *
          (delta * (1 / 2 : ℝ) ^ (i + 1)) ^ (-m))) ^
          (1 / (p * gamma ^ i))) =
        ENNReal.ofReal (Real.exp (∑ i ∈ Finset.range N, g i)) := by
          simpa only [F, invPi] using hProdEq
    _ ≤ ENNReal.ofReal (Q ^ (1 / p)) :=
      ENNReal.ofReal_le_ofReal hsumExp
    _ = ENNReal.ofReal Q ^ (1 / p) :=
      (ENNReal.ofReal_rpow_of_pos hQpos).symm
    _ = ENNReal.ofReal
        (C * (1 + p) ^ mOut * delta ^ (-mOut)) ^ (1 / p) := rfl

private theorem infinite_moser_iteration_at
    {α : Type*} [MeasurableSpace α]
    (theta gamma m A S T C mOut : ℝ)
    (hθ0 : 0 < theta) (hγ : 1 < gamma) (hm : 0 < m) (hA : 1 ≤ A)
    (hS : S = gamma / (gamma - 1))
    (hT : T = gamma ^ 2 / (gamma - 1) ^ 2)
    (hC : C = Real.exp (S * Real.log A + T * m * (Real.log gamma + Real.log 2)))
    (hmOut : mOut = m * S)
    (μ : Measure α) (f : α → ℝ) (U : ℝ → Set α)
    (hUnested : ∀ r R, theta ≤ r → r ≤ R → R < 1 → U r ⊆ U R)
    (hsource : ∀ R : ℝ, theta < R → R < 1 →
      ∀ p : ℝ, 0 < p →
        eLpNorm f (ENNReal.ofReal p) (μ.restrict (U R)) < ∞)
    (hgain : ∀ r R : ℝ, theta ≤ r → r < R → R < 1 →
      ∀ p : ℝ, 0 < p →
        eLpNorm f (ENNReal.ofReal (p * gamma)) (μ.restrict (U r)) ≤
          ENNReal.ofReal
              (A * (1 + p) ^ m * (R - r) ^ (-m)) ^ (1 / p) *
            eLpNorm f (ENNReal.ofReal p) (μ.restrict (U R)))
    (r R p : ℝ) (hθr : theta ≤ r) (hrR : r < R) (hR1 : R < 1)
    (hp : 0 < p) :
    (eLpNorm f ∞ (μ.restrict (U r)) ≤
      ENNReal.ofReal
          (C * (1 + p) ^ mOut * (R - r) ^ (-mOut)) ^ (1 / p) *
        eLpNorm f (ENNReal.ofReal p) (μ.restrict (U R))) ∧
    eLpNorm f ∞ (μ.restrict (U r)) < ∞ := by
  have hdeltaPos : 0 < R - r := sub_pos.mpr hrR
  have hdeltaLe : R - r ≤ 1 := by
    have hrPos : 0 < r := lt_of_lt_of_le hθ0 hθr
    linarith
  let delta : ℝ := R - r
  have hdeltaPos' : 0 < delta := by dsimp [delta]; exact hdeltaPos
  have hdeltaLe' : delta ≤ 1 := by dsimp [delta]; exact hdeltaLe
  let rad : ℕ → ℝ := fun i => r + delta * (1 / 2 : ℝ) ^ i
  have hRadGt (i : ℕ) : r < rad i := by
    dsimp [rad]
    have hpos := mul_pos hdeltaPos' (infinite_half_pow_pos i)
    linarith
  have hRadLe (i : ℕ) : rad i ≤ R := by
    dsimp [rad]
    calc
      r + delta * (1 / 2 : ℝ) ^ i ≤ r + delta * 1 :=
        add_le_add le_rfl
          (mul_le_mul_of_nonneg_left (infinite_half_pow_le_one i) hdeltaPos'.le)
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
    rw [hRadGap i]
    exact mul_pos hdeltaPos' (infinite_half_pow_pos _)
  have hRadiiNested (i : ℕ) : rad (i + 1) < rad i :=
    sub_pos.mp (hRadStepPos i)
  let pi : ℕ → ℝ := fun i => p * gamma ^ i
  let invPi : ℕ → ℝ := fun i => 1 / (p * gamma ^ i)
  have hpiPos (i : ℕ) : 0 < pi i := by
    dsimp [pi]
    exact mul_pos hp (pow_pos (lt_trans zero_lt_one hγ) _)
  have hpiTop : Tendsto pi atTop atTop := by
    apply Filter.tendsto_atTop.2
    intro b
    have hpow := (tendsto_pow_atTop_atTop_of_one_lt hγ).eventually_gt_atTop (b / p)
    filter_upwards [hpow] with n hn
    have hn' : b < gamma ^ n * p := (div_lt_iff₀ hp).mp hn
    dsimp [pi]
    nlinarith
  let F : ℕ → ℝ := fun i =>
    A * ((1 + p * gamma ^ i) ^ m *
      (delta * (1 / 2 : ℝ) ^ (i + 1)) ^ (-m))
  let factor : ℕ → ℝ≥0∞ := fun i => ENNReal.ofReal (F i) ^ invPi i
  let P : ℕ → ℝ≥0∞ := fun k => ∏ i ∈ Finset.range k, factor i
  let normAt : ℕ → ℝ≥0∞ := fun i =>
    eLpNorm f (ENNReal.ofReal (pi i)) (μ.restrict (U (rad i)))
  have hStep (i : ℕ) :
      normAt (i + 1) ≤ factor i * normAt i := by
    have h := hgain (rad (i + 1)) (rad i) (hRadTheta (i + 1))
      (hRadiiNested i) (hRadTop i) (pi i) (hpiPos i)
    have hExponent : pi i * gamma = pi (i + 1) := by
      dsimp [pi]
      rw [pow_succ]
      ring
    have hRadius :
        A * (1 + pi i) ^ m * (rad i - rad (i + 1)) ^ (-m) = F i := by
      rw [hRadGap i]
      dsimp [F, pi]
      ring
    have hPower : 1 / pi i = invPi i := rfl
    rw [hExponent, hRadius, hPower] at h
    simpa only [normAt, factor, pi, F] using h
  have hIter (k : ℕ) : normAt k ≤ P k * normAt 0 := by
    exact infinite_norm_recurrence_bound k (fun i _ => hStep i) k le_rfl
  have hPbound (k : ℕ) :
      P k ≤ ENNReal.ofReal
        (C * (1 + p) ^ mOut * delta ^ (-mOut)) ^ (1 / p) := by
    have h := infinite_moser_product_bound gamma m A S T C mOut delta p
      hγ hm hA hS hT hC hmOut hdeltaPos' hdeltaLe' hp k
    simpa only [P, factor, F, invPi] using h
  have hSourceNorm :
      eLpNorm f (ENNReal.ofReal p) (μ.restrict (U R)) < ∞ :=
    hsource R (lt_of_le_of_lt hθr hrR) hR1 p hp
  let sourceNorm : ℝ≥0∞ :=
    eLpNorm f (ENNReal.ofReal p) (μ.restrict (U R))
  let coeff : ℝ≥0∞ := ENNReal.ofReal
      (C * (1 + p) ^ mOut * delta ^ (-mOut)) ^ (1 / p)
  let B : ℝ :=
    (C * (1 + p) ^ mOut * delta ^ (-mOut)) ^ (1 / p) * sourceNorm.toReal
  have hCpos : 0 < C := by rw [hC]; exact Real.exp_pos _
  have hQpos :
      0 < C * (1 + p) ^ mOut * delta ^ (-mOut) :=
    mul_pos
      (mul_pos hCpos (Real.rpow_pos_of_pos (by linarith) _))
      (Real.rpow_pos_of_pos hdeltaPos' _)
  have hCoeffRealPos :
      0 < (C * (1 + p) ^ mOut * delta ^ (-mOut)) ^ (1 / p) :=
    Real.rpow_pos_of_pos hQpos _
  have hB : 0 ≤ B := by
    dsimp [B]
    exact mul_nonneg hCoeffRealPos.le ENNReal.toReal_nonneg
  have hBEq : ENNReal.ofReal B = coeff * sourceNorm := by
    dsimp [B, coeff]
    calc
      ENNReal.ofReal
          ((C * (1 + p) ^ mOut * delta ^ (-mOut)) ^ (1 / p) *
            (eLpNorm f (ENNReal.ofReal p) (μ.restrict (U R))).toReal) =
          ENNReal.ofReal
            ((C * (1 + p) ^ mOut * delta ^ (-mOut)) ^ (1 / p)) *
            ENNReal.ofReal
              ((eLpNorm f (ENNReal.ofReal p) (μ.restrict (U R))).toReal) :=
        ENNReal.ofReal_mul hCoeffRealPos.le
      _ = ENNReal.ofReal
            (C * (1 + p) ^ mOut * delta ^ (-mOut)) ^ (1 / p) *
            eLpNorm f (ENNReal.ofReal p) (μ.restrict (U R)) := by
        rw [ENNReal.ofReal_rpow_of_pos hQpos,
          ENNReal.ofReal_toReal hSourceNorm.ne]
  have hnormAtZero :
      normAt 0 = sourceNorm := by
    simp only [normAt, sourceNorm, pi, pow_zero, mul_one, hRadZero]
  have hMomentBound (n : ℕ) :
      eLpNorm f (ENNReal.ofReal (pi n)) (μ.restrict (U r)) ≤ ENNReal.ofReal B := by
    have htargetSet : U r ⊆ U (rad n) :=
      hUnested r (rad n) hθr (le_of_lt (hRadGt n)) (hRadTop n)
    have htargetMeasure : μ.restrict (U r) ≤ μ.restrict (U (rad n)) :=
      Measure.restrict_mono htargetSet le_rfl
    calc
      eLpNorm f (ENNReal.ofReal (pi n)) (μ.restrict (U r)) ≤ normAt n :=
        eLpNorm_mono_measure f htargetMeasure
      _ ≤ P n * normAt 0 := hIter n
      _ ≤ coeff * sourceNorm := by
        calc
          P n * normAt 0 ≤ coeff * normAt 0 :=
            mul_le_mul_of_nonneg_right (hPbound n) bot_le
          _ = coeff * sourceNorm := by rw [hnormAtZero]
      _ = ENNReal.ofReal B := hBEq.symm
  have hUniform := ae_norm_le_and_eLpNorm_top_le_of_unbounded_moments
    (μ.restrict (U r)) f pi hpiPos hpiTop hB hMomentBound
  have hTopBound :
      eLpNorm f ∞ (μ.restrict (U r)) ≤ coeff * sourceNorm := by
    calc
      eLpNorm f ∞ (μ.restrict (U r)) ≤ ENNReal.ofReal B := hUniform.2
      _ = coeff * sourceNorm := hBEq
  have hTopFinite : eLpNorm f ∞ (μ.restrict (U r)) < ∞ :=
    lt_of_le_of_lt hUniform.2 ENNReal.ofReal_lt_top
  constructor
  · simpa only [coeff, sourceNorm, delta] using hTopBound
  · exact hTopFinite

/-- An actual polynomial one-gain estimate at every positive exponent yields
the actual infinity-exponent norm bound, with data-only constants selected
before the measure, function, nested sets, radii, and starting exponent. -/
theorem polynomial_one_gain_infinite_moser_iteration_exists
    {α : Type*} [MeasurableSpace α]
    (theta gamma m A : ℝ)
    (hθ0 : 0 < theta) (_hθ1 : theta < 1) (hγ : 1 < gamma)
    (hm : 0 < m) (hA : 1 ≤ A) :
    ∃ C mOut : ℝ, 1 ≤ C ∧ 0 < mOut ∧
      ∀ μ : Measure α,
      ∀ f : α → ℝ, Measurable f →
      ∀ U : ℝ → Set α,
        (∀ r, theta ≤ r → r < 1 → MeasurableSet (U r)) →
        (∀ r R, theta ≤ r → r ≤ R → R < 1 → U r ⊆ U R) →
        (∀ R : ℝ, theta < R → R < 1 →
          ∀ p : ℝ, 0 < p →
            eLpNorm f (ENNReal.ofReal p) (μ.restrict (U R)) < ∞) →
        (∀ r R : ℝ, theta ≤ r → r < R → R < 1 →
          ∀ p : ℝ, 0 < p →
            eLpNorm f (ENNReal.ofReal (p * gamma)) (μ.restrict (U r)) ≤
              ENNReal.ofReal
                  (A * (1 + p) ^ m * (R - r) ^ (-m)) ^ (1 / p) *
                eLpNorm f (ENNReal.ofReal p) (μ.restrict (U R))) →
        (∀ r R p : ℝ, theta ≤ r → r < R → R < 1 → 0 < p →
          eLpNorm f ∞ (μ.restrict (U r)) ≤
            ENNReal.ofReal
                (C * (1 + p) ^ mOut * (R - r) ^ (-mOut)) ^ (1 / p) *
              eLpNorm f (ENNReal.ofReal p) (μ.restrict (U R))) ∧
        (∀ r : ℝ, theta ≤ r → r < 1 →
          eLpNorm f ∞ (μ.restrict (U r)) < ∞) := by
  let S : ℝ := gamma / (gamma - 1)
  let T : ℝ := gamma ^ 2 / (gamma - 1) ^ 2
  let C : ℝ := Real.exp (S * Real.log A + T * m * (Real.log gamma + Real.log 2))
  let mOut : ℝ := m * S
  have hgammaMinus : 0 < gamma - 1 := by linarith
  have hSpos : 0 < S := by dsimp [S]; positivity
  have hTpos : 0 < T := by dsimp [T]; positivity
  have hlogA : 0 ≤ Real.log A := Real.log_nonneg hA
  have hlogGamma : 0 < Real.log gamma := Real.log_pos hγ
  have hlogTwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hCexp :
      0 ≤ S * Real.log A + T * m * (Real.log gamma + Real.log 2) := by
    positivity
  have hC : 1 ≤ C := by
    dsimp [C]
    calc
      1 = Real.exp 0 := Real.exp_zero.symm
      _ ≤ Real.exp (S * Real.log A + T * m * (Real.log gamma + Real.log 2)) :=
        Real.exp_le_exp.mpr hCexp
  have hmOut : 0 < mOut := by
    dsimp [mOut]
    exact mul_pos hm hSpos
  refine ⟨C, mOut, hC, hmOut, ?_⟩
  intro μ f hf U hUmeas hUnested hsource hgain
  constructor
  · intro r R p hθr hrR hR1 hp
    exact (infinite_moser_iteration_at theta gamma m A S T C mOut
      hθ0 hγ hm hA (by rfl) (by rfl) (by rfl) (by rfl)
      μ f U hUnested hsource hgain r R p hθr hrR hR1 hp).1
  · intro r hθr hr1
    let R : ℝ := (r + 1) / 2
    have hrR : r < R := by dsimp [R]; linarith
    have hR1 : R < 1 := by dsimp [R]; linarith
    have hp : 0 < (1 : ℝ) := by norm_num
    exact (infinite_moser_iteration_at theta gamma m A S T C mOut
      hθ0 hγ hm hA (by rfl) (by rfl) (by rfl) (by rfl)
      μ f U hUnested hsource hgain r R 1 hθr hrR hR1 hp).2

end MathLeanDirichletHeatKernelBounds.Internal.Interior
