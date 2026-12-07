/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! Elementary iteration estimates with constants fixed before the sequence. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

/-- A forcing recurrence with a strictly faster homogeneous decay. -/
theorem geometric_forcing_recurrence (a q b : ℝ) (X : ℕ → ℝ)
    (ha : 0 ≤ a) (haq : a < q) (_hq : q < 1) (hb : 0 ≤ b)
    (hX : ∀ n, 0 ≤ X n)
    (hstep : ∀ n, X (n + 1) ≤ a * X n + b * q ^ n) :
    ∀ n, X n ≤ (1 + (q - a)⁻¹) * q ^ n * (X 0 + b) := by
  have hq0 : 0 < q := lt_of_le_of_lt ha haq
  have hd : 0 < q - a := sub_pos.mpr haq
  have hdi : 0 < (q - a)⁻¹ := inv_pos.mpr hd
  have hmul : (q - a) * (q - a)⁻¹ = 1 := mul_inv_cancel₀ (ne_of_gt hd)
  have hC : 0 ≤ 1 + (q - a)⁻¹ := by positivity
  have hbase : X 0 ≤ (1 + (q - a)⁻¹) * (X 0 + b) := by
    nlinarith [mul_nonneg hdi.le (hX 0), mul_nonneg hC hb]
  intro n
  induction n with
  | zero => simpa using hbase
  | succ n ih =>
    have hqn : 0 ≤ q ^ n := pow_nonneg hq0.le _
    have hdata : 0 ≤ X 0 + b := add_nonneg (hX 0) hb
    have hscaled := mul_le_mul_of_nonneg_left ih ha
    have hgap : a * (1 + (q - a)⁻¹) + 1 ≤
        q * (1 + (q - a)⁻¹) := by nlinarith
    calc
      X (n + 1) ≤ a * X n + b * q ^ n := hstep n
      _ ≤ a * ((1 + (q - a)⁻¹) * q ^ n * (X 0 + b)) + b * q ^ n := by
        gcongr
      _ ≤ (a * (1 + (q - a)⁻¹) + 1) * q ^ n * (X 0 + b) := by
        nlinarith [mul_nonneg hqn (hX 0), mul_nonneg hqn hb]
      _ ≤ (1 + (q - a)⁻¹) * q ^ (n + 1) * (X 0 + b) := by
        rw [pow_succ]
        nlinarith [mul_nonneg hqn hdata, mul_nonneg (sub_nonneg.mpr hgap)
          (mul_nonneg hqn hdata)]

/-- The geometric error sequence is summable, including zero ratio and amplitude. -/
theorem summable_geometric_errors (q M : ℝ) (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Summable (fun n : ℕ => M * q ^ n) :=
  (summable_geometric_of_lt_one hq0 hq1).mul_left M

/-- Any signed error bounded by a geometric envelope is summable. -/
theorem summable_geometric_errors_of_abs_le (q M : ℝ) (e : ℕ → ℝ)
    (hq0 : 0 ≤ q) (hq1 : q < 1)
    (he : ∀ n, |e n| ≤ M * q ^ n) : Summable e := by
  apply Summable.of_norm_bounded (summable_geometric_errors q M hq0 hq1)
  intro n
  simpa only [Real.norm_eq_abs] using he n

/-- Summable increments give a real limit and the exact geometric tail estimate. -/
theorem geometric_increment_limit (q M : ℝ) (c : ℕ → ℝ)
    (_hq0 : 0 ≤ q) (hq1 : q < 1) (_hM : 0 ≤ M)
    (hinc : ∀ n, |c (n + 1) - c n| ≤ M * q ^ n) :
    ∃ L : ℝ, Filter.Tendsto c Filter.atTop (nhds L) ∧
      ∀ n, |c n - L| ≤ M * q ^ n / (1 - q) := by
  have hdist : ∀ n, dist (c n) (c (n + 1)) ≤ M * q ^ n := by
    intro n
    simpa [Real.dist_eq, abs_sub_comm] using hinc n
  have hc : CauchySeq c := cauchySeq_of_le_geometric q M hq1 hdist
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨L, hL, fun n => ?_⟩
  simpa [Real.dist_eq] using
    (dist_le_of_le_geometric_of_tendsto q M hq1 hdist hL n)

/-- An integer block makes a positive power gap dominate any fixed coefficient. -/
theorem exists_geometric_block_gap (θ α β K : ℝ)
    (hθ : 1 < θ) (hgap : β < α) (hK : 0 ≤ K) :
    ∃ k : ℕ, K * (θ⁻¹) ^ ((k : ℝ) * α) <
      (θ⁻¹) ^ ((k : ℝ) * β) := by
  have hθ0 : 0 < θ := lt_trans zero_lt_one hθ
  have hr0 : 0 < θ⁻¹ := inv_pos.mpr hθ0
  have hr1 : θ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hθ
  let r : ℝ := (θ⁻¹) ^ (α - β)
  have hr : 0 ≤ r ∧ r < 1 := ⟨(Real.rpow_pos_of_pos hr0 _).le,
    Real.rpow_lt_one hr0.le hr1 (sub_pos.mpr hgap)⟩
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (by positivity : 0 < (K + 1)⁻¹) hr.2
  refine ⟨k, ?_⟩
  have hsmall : K * r ^ k < 1 := by
    have hK1 : 0 < K + 1 := by linarith
    have hh := mul_lt_mul_of_pos_left hk hK1
    have hrk : 0 ≤ r ^ k := pow_nonneg hr.1 _
    nlinarith [mul_inv_cancel₀ (ne_of_gt hK1)]
  have hβ : 0 < (θ⁻¹) ^ ((k : ℝ) * β) := Real.rpow_pos_of_pos hr0 _
  have heq : (θ⁻¹) ^ ((k : ℝ) * α) =
      r ^ k * (θ⁻¹) ^ ((k : ℝ) * β) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr0.le]
    rw [← Real.rpow_add hr0]
    congr 1
    ring
  rw [heq]
  nlinarith [mul_pos (sub_pos.mpr hsmall) hβ]

/-- The geometric majorant used in the nonlinear iteration. -/
theorem nonlinear_recurrence_majorant (A B δ t q : ℝ) (Y : ℕ → ℝ)
    (hA : 0 < A) (hB : 1 < B) (hδ : 0 < δ) (ht : 0 < t)
    (hq : 0 < q) (hq1 : q < 1)
    (hsmall : A * t ^ δ ≤ q) (hratio : B * q ^ δ ≤ 1)
    (hY : ∀ n, 0 ≤ Y n) (hY0 : Y 0 ≤ t)
    (hstep : ∀ n, Y (n + 1) ≤ A * B ^ n * (Y n) ^ (1 + δ)) :
    ∀ n, Y n ≤ t * q ^ n := by
  intro n
  induction n with
  | zero => simpa using hY0
  | succ n ih =>
    have hqn : 0 ≤ q ^ n := pow_nonneg hq.le _
    have htn : 0 ≤ t * q ^ n := mul_nonneg ht.le hqn
    have hpow : (Y n) ^ (1 + δ) ≤ (t * q ^ n) ^ (1 + δ) := by
      exact Real.rpow_le_rpow (hY n) ih (by linarith)
    have hdelta : (t * q ^ n) ^ δ = t ^ δ * (q ^ δ) ^ n := by
      rw [Real.mul_rpow ht.le hqn]
      congr 1
      calc
        (q ^ n) ^ δ = q ^ ((n : ℝ) * δ) := by
          rw [← Real.rpow_natCast, Real.rpow_mul hq.le]
        _ = q ^ (δ * (n : ℝ)) := by rw [mul_comm]
        _ = (q ^ δ) ^ n := by rw [Real.rpow_mul hq.le, Real.rpow_natCast]
    have hsplit : (t * q ^ n) ^ (1 + δ) =
        (t * q ^ n) * (t ^ δ * (q ^ δ) ^ n) := by
      rw [Real.rpow_add_of_nonneg htn (by norm_num : (0 : ℝ) ≤ 1) hδ.le,
        Real.rpow_one, hdelta]
    have hratioN : B ^ n * (q ^ δ) ^ n ≤ 1 := by
      rw [← mul_pow]
      exact (pow_le_pow_left₀ (by positivity) hratio n).trans (by simp)
    calc
      Y (n + 1) ≤ A * B ^ n * (Y n) ^ (1 + δ) := hstep n
      _ ≤ A * B ^ n * (t * q ^ n) ^ (1 + δ) := by gcongr
      _ = (t * q ^ n) * ((A * t ^ δ) * (B ^ n * (q ^ δ) ^ n)) := by
        rw [hsplit]
        ring
      _ ≤ (t * q ^ n) * q := by
        have hp : 0 ≤ B ^ n * (q ^ δ) ^ n := by positivity
        have hp1 : (A * t ^ δ) * (B ^ n * (q ^ δ) ^ n) ≤ q := by
          calc
            _ ≤ (A * t ^ δ) * 1 := by gcongr
            _ ≤ q := by simpa using hsmall
        exact mul_le_mul_of_nonneg_left hp1 htn
      _ = t * q ^ (n + 1) := by rw [pow_succ]; ring

/-- A threshold fixed solely by the recurrence coefficients. -/
def nonlinearSmallnessThreshold (A B δ : ℝ) : ℝ :=
  ((B ^ (-1 / δ)) / A) ^ (1 / δ)

theorem nonlinearSmallnessThreshold_pos (A B δ : ℝ)
    (hA : 0 < A) (hB : 1 < B) (_hδ : 0 < δ) :
    0 < nonlinearSmallnessThreshold A B δ := by
  unfold nonlinearSmallnessThreshold
  exact Real.rpow_pos_of_pos
    (div_pos (Real.rpow_pos_of_pos (lt_trans zero_lt_one hB) _) hA) _

/-- Small initial data in the nonlinear De Giorgi recurrence decay geometrically. -/
theorem nonlinear_small_data_recurrence (A B δ : ℝ) (Y : ℕ → ℝ)
    (hA : 0 < A) (hB : 1 < B) (hδ : 0 < δ)
    (hY : ∀ n, 0 ≤ Y n)
    (hY0 : Y 0 ≤ nonlinearSmallnessThreshold A B δ)
    (hstep : ∀ n, Y (n + 1) ≤ A * B ^ n * (Y n) ^ (1 + δ)) :
    ∀ n, Y n ≤ nonlinearSmallnessThreshold A B δ *
      (B ^ (-1 / δ)) ^ n := by
  let q : ℝ := B ^ (-1 / δ)
  let t : ℝ := nonlinearSmallnessThreshold A B δ
  have hB0 : 0 < B := lt_trans zero_lt_one hB
  have hq0 : 0 < q := Real.rpow_pos_of_pos hB0 _
  have hexp : -1 / δ < 0 := div_neg_of_neg_of_pos (by norm_num) hδ
  have hq1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg hB hexp
  have hδne : δ ≠ 0 := ne_of_gt hδ
  have hqpow : q ^ δ = B⁻¹ := by
    dsimp [q]
    rw [← Real.rpow_mul hB0.le]
    have he : (-1 / δ) * δ = -1 := by field_simp
    rw [he, Real.rpow_neg_one]
  have hratio : B * q ^ δ ≤ 1 := by
    rw [hqpow]
    exact le_of_eq (mul_inv_cancel₀ (ne_of_gt hB0))
  have ht0 : 0 < t := nonlinearSmallnessThreshold_pos A B δ hA hB hδ
  have htpow : t ^ δ = q / A := by
    change ((q / A) ^ (1 / δ)) ^ δ = q / A
    simpa [one_div] using
      (Real.rpow_inv_rpow (div_nonneg hq0.le hA.le) hδne)
  have hsmall : A * t ^ δ ≤ q := by
    rw [htpow]
    exact le_of_eq (mul_div_cancel₀ q (ne_of_gt hA))
  exact nonlinear_recurrence_majorant A B δ t q Y hA hB hδ ht0 hq0 hq1
    hsmall hratio hY hY0 hstep

end MathLeanDirichletHeatKernelBounds.Internal
