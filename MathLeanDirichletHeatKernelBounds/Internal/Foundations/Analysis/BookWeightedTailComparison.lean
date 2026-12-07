/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.WeightedTailRealIntegral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Comparison of the weighted L¹ norms with denominators `(1 + ‖x‖)^(d+2s)` and `1 + ‖x‖^(d+2s)`. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open MeasureTheory
open scoped ENNReal

private theorem book_weight_denominator_comparisons
    {r N : ℝ} (hr : 0 ≤ r) (hN : 0 < N) :
    1 + r ^ N ≤ 2 * (1 + r) ^ N ∧
      (1 + r) ^ N ≤ 2 ^ N * (1 + r ^ N) := by
  have hNnonneg : 0 ≤ N := hN.le
  have hbasePos : 0 < 1 + r := by positivity
  have hone : 1 ≤ (1 + r) ^ N :=
    Real.one_le_rpow (by linarith) hNnonneg
  have hrpow : r ^ N ≤ (1 + r) ^ N :=
    Real.rpow_le_rpow hr (by linarith) hNnonneg
  have hfirst : 1 + r ^ N ≤ 2 * (1 + r) ^ N := by
    calc
      1 + r ^ N ≤ (1 + r) ^ N + (1 + r) ^ N := add_le_add hone hrpow
      _ = 2 * (1 + r) ^ N := by ring
  have hsecond : (1 + r) ^ N ≤ 2 ^ N * (1 + r ^ N) := by
    by_cases hr1 : r ≤ 1
    · have hbase : 1 + r ≤ 2 := by linarith
      have hpow : (1 + r) ^ N ≤ (2 : ℝ) ^ N :=
        Real.rpow_le_rpow hbasePos.le hbase hNnonneg
      have hbracket : 1 ≤ 1 + r ^ N := by
        have hnonneg : 0 ≤ r ^ N := Real.rpow_nonneg hr _
        linarith
      calc
        (1 + r) ^ N ≤ (2 : ℝ) ^ N := hpow
        _ ≤ (2 : ℝ) ^ N * (1 + r ^ N) := by
          have hmul := mul_le_mul_of_nonneg_left hbracket
            (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) N)
          simpa only [mul_one] using hmul
    · have hr1' : 1 ≤ r := le_of_not_gt (fun hlt => hr1 hlt.le)
      have hbase : 1 + r ≤ 2 * r := by linarith
      have hpow : (1 + r) ^ N ≤ (2 * r) ^ N :=
        Real.rpow_le_rpow hbasePos.le hbase hNnonneg
      calc
        (1 + r) ^ N ≤ (2 * r) ^ N := hpow
        _ = (2 : ℝ) ^ N * r ^ N := Real.mul_rpow (by norm_num) hr
        _ ≤ (2 : ℝ) ^ N * (1 + r ^ N) :=
          mul_le_mul_of_nonneg_left
            (by have hnonneg : 0 ≤ r ^ N := Real.rpow_nonneg hr _; linarith)
            (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) N)
  exact ⟨hfirst, hsecond⟩

private theorem book_weight_quotient_comparisons
    {r N a : ℝ} (hr : 0 ≤ r) (hN : 0 < N) (ha : 0 ≤ a) :
    a / (1 + r) ^ N ≤ 2 * (a / (1 + r ^ N)) ∧
      a / (1 + r ^ N) ≤ 2 ^ N * (a / (1 + r) ^ N) := by
  have hden := book_weight_denominator_comparisons hr hN
  have hIntDen : 0 < (1 + r) ^ N := Real.rpow_pos_of_pos (by positivity) _
  have hBookDen : 0 < 1 + r ^ N := by
    have hnonneg : 0 ≤ r ^ N := Real.rpow_nonneg hr _
    linarith
  constructor
  · have hcross : a * (1 + r ^ N) ≤ (2 * a) * (1 + r) ^ N := by
      calc
        a * (1 + r ^ N) ≤ a * (2 * (1 + r) ^ N) :=
          mul_le_mul_of_nonneg_left hden.1 ha
        _ = (2 * a) * (1 + r) ^ N := by ring
    have hquot := (div_le_div_iff₀ hIntDen hBookDen).2 hcross
    have hfactor : (2 * a) / (1 + r ^ N) = 2 * (a / (1 + r ^ N)) := by
      field_simp [ne_of_gt hBookDen]
    exact hquot.trans_eq hfactor
  · have hcross : a * (1 + r) ^ N ≤ (2 ^ N * a) * (1 + r ^ N) := by
      calc
        a * (1 + r) ^ N ≤ a * (2 ^ N * (1 + r ^ N)) :=
          mul_le_mul_of_nonneg_left hden.2 ha
        _ = (2 ^ N * a) * (1 + r ^ N) := by ring
    have hquot := (div_le_div_iff₀ hBookDen hIntDen).2 hcross
    have hfactor : (2 ^ N * a) / (1 + r) ^ N =
        2 ^ N * (a / (1 + r) ^ N) := by
      field_simp [ne_of_gt hIntDen]
    exact hquot.trans_eq hfactor

/-- Two-sided comparison of `weightedTailNorm` with the extended integral using denominator `1 +
‖x‖^(d+2s)`. -/
theorem weighted_tail_book_weight_comparisons
    {d : ℕ} {s : ℝ} (hs0 : 0 < s) :
    ∀ u : Space d → ℝ,
      weightedTailNorm s u ≤ (2 : ℝ≥0∞) *
        (∫⁻ x : Space d,
          ENNReal.ofReal (|u x| / (1 + ‖x‖ ^ ((d : ℝ) + 2 * s))) ) ∧
      (∫⁻ x : Space d,
        ENNReal.ofReal (|u x| / (1 + ‖x‖ ^ ((d : ℝ) + 2 * s))) ) ≤
        ENNReal.ofReal ((2 : ℝ) ^ ((d : ℝ) + 2 * s)) * weightedTailNorm s u := by
  intro u
  let N : ℝ := (d : ℝ) + 2 * s
  let J : ℝ≥0∞ := ∫⁻ x : Space d,
    ENNReal.ofReal (|u x| / (1 + ‖x‖ ^ N))
  have hN : 0 < N := by
    dsimp [N]
    positivity
  have hpointFirst (x : Space d) :
      ENNReal.ofReal (|u x| / (1 + ‖x‖) ^ N) ≤
        (2 : ℝ≥0∞) * ENNReal.ofReal (|u x| / (1 + ‖x‖ ^ N)) := by
    have hquot := book_weight_quotient_comparisons
      (norm_nonneg x) hN (abs_nonneg (u x))
    calc
      _ ≤ ENNReal.ofReal (2 * (|u x| / (1 + ‖x‖ ^ N))) :=
        ENNReal.ofReal_le_ofReal hquot.1
      _ = _ := by
        rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
        norm_num
  have hpointSecond (x : Space d) :
      ENNReal.ofReal (|u x| / (1 + ‖x‖ ^ N)) ≤
        ENNReal.ofReal ((2 : ℝ) ^ N) *
          ENNReal.ofReal (|u x| / (1 + ‖x‖) ^ N) := by
    have hquot := book_weight_quotient_comparisons
      (norm_nonneg x) hN (abs_nonneg (u x))
    calc
      _ ≤ ENNReal.ofReal ((2 : ℝ) ^ N * (|u x| / (1 + ‖x‖) ^ N)) :=
        ENNReal.ofReal_le_ofReal hquot.2
      _ = _ := by
        rw [ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _)]
  have hfirst : weightedTailNorm s u ≤ (2 : ℝ≥0∞) * J := by
    unfold weightedTailNorm
    change (∫⁻ x : Space d,
      ENNReal.ofReal (|u x| / (1 + ‖x‖) ^ N)) ≤ (2 : ℝ≥0∞) * J
    calc
      _ ≤ ∫⁻ x : Space d,
          (2 : ℝ≥0∞) * ENNReal.ofReal (|u x| / (1 + ‖x‖ ^ N)) :=
        lintegral_mono hpointFirst
      _ = (2 : ℝ≥0∞) * J := by
        rw [lintegral_const_mul' _ _ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)]
  have hsecond : J ≤ ENNReal.ofReal ((2 : ℝ) ^ N) * weightedTailNorm s u := by
    change (∫⁻ x : Space d,
      ENNReal.ofReal (|u x| / (1 + ‖x‖ ^ N))) ≤
        ENNReal.ofReal ((2 : ℝ) ^ N) * weightedTailNorm s u
    calc
      _ ≤ ∫⁻ x : Space d,
          ENNReal.ofReal ((2 : ℝ) ^ N) *
            ENNReal.ofReal (|u x| / (1 + ‖x‖) ^ N) :=
        lintegral_mono hpointSecond
      _ = _ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        rfl
  change weightedTailNorm s u ≤ (2 : ℝ≥0∞) *
      (∫⁻ x : Space d,
        ENNReal.ofReal (|u x| / (1 + ‖x‖ ^ N))) ∧
      (∫⁻ x : Space d,
        ENNReal.ofReal (|u x| / (1 + ‖x‖ ^ N))) ≤
        ENNReal.ofReal ((2 : ℝ) ^ N) * weightedTailNorm s u
  exact ⟨hfirst, hsecond⟩

/-- Finiteness of `weightedTailNorm` gives absolute integrability and two-sided bounds for the
real integral with denominator `1 + ‖x‖^(d+2s)`. -/
theorem weighted_tail_book_real_integral_comparisons
    {d : ℕ} {s : ℝ} (hs0 : 0 < s)
    (u : Space d → ℝ) (hu : AEMeasurable u volume)
    (hfinite : weightedTailNorm s u < ⊤) :
    Integrable (fun x : Space d => |u x| / (1 + ‖x‖ ^ ((d : ℝ) + 2 * s))) volume ∧
      (1 / 2 : ℝ) * (weightedTailNorm s u).toReal ≤
        ∫ x : Space d, |u x| / (1 + ‖x‖ ^ ((d : ℝ) + 2 * s)) ∧
      (∫ x : Space d, |u x| / (1 + ‖x‖ ^ ((d : ℝ) + 2 * s))) ≤
        (2 : ℝ) ^ ((d : ℝ) + 2 * s) * (weightedTailNorm s u).toReal := by
  let N : ℝ := (d : ℝ) + 2 * s
  let J : ℝ≥0∞ := ∫⁻ x : Space d,
    ENNReal.ofReal (|u x| / (1 + ‖x‖ ^ N))
  have hN : 0 < N := by
    dsimp [N]
    positivity
  have hJle := (weighted_tail_book_weight_comparisons hs0 u).2
  have hJfinite : J < ⊤ := by
    have hright : ENNReal.ofReal ((2 : ℝ) ^ N) * weightedTailNorm s u < ⊤ :=
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfinite
    exact lt_of_le_of_lt (by simpa [J, N] using hJle) hright
  let g : Space d → ℝ := fun x => |u x| / (1 + ‖x‖ ^ N)
  have hgAEM : AEMeasurable g volume := by
    dsimp [g]
    exact (continuous_abs.measurable.comp_aemeasurable hu).div
      (by fun_prop : Measurable (fun x : Space d => 1 + ‖x‖ ^ N)).aemeasurable
  have hgNonneg : 0 ≤ᵐ[volume] g := by
    filter_upwards [] with x
    dsimp [g]
    exact div_nonneg (abs_nonneg _) (by positivity)
  have hgInt : Integrable g volume := by
    exact (lintegral_ofReal_ne_top_iff_integrable
      hgAEM.aestronglyMeasurable hgNonneg).mp hJfinite.ne
  have hJreal : J.toReal = ∫ x : Space d, g x := by
    dsimp [J]
    exact (integral_eq_lintegral_of_nonneg_ae hgNonneg hgInt.aestronglyMeasurable).symm
  have hinternalReal := weightedTailNorm_toReal_eq_integral s u hu hfinite
  have hcomparison := weighted_tail_book_weight_comparisons hs0 u
  have hfirstRHSneTop : (2 : ℝ≥0∞) * J ≠ ⊤ :=
    ENNReal.mul_ne_top (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) hJfinite.ne
  have hrealFirst : (weightedTailNorm s u).toReal ≤ 2 * J.toReal := by
    have h := ENNReal.toReal_mono hfirstRHSneTop hcomparison.1
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofNat] using h
  have hrealFirstIntegral :
      (∫ x : Space d, |u x| / (1 + ‖x‖) ^ N) ≤ 2 * J.toReal := by
    rw [← hinternalReal]
    exact hrealFirst
  have hsecondRHSneTop :
      ENNReal.ofReal ((2 : ℝ) ^ N) * weightedTailNorm s u ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfinite.ne
  have hrealSecond : J.toReal ≤ (2 : ℝ) ^ N * (weightedTailNorm s u).toReal := by
    have h := ENNReal.toReal_mono hsecondRHSneTop hcomparison.2
    simpa only [ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) N)] using h
  refine ⟨?_, ?_, ?_⟩
  · simpa only [g, N] using hgInt
  · calc
      (1 / 2 : ℝ) * (weightedTailNorm s u).toReal =
          (1 / 2 : ℝ) *
            (∫ x : Space d, |u x| / (1 + ‖x‖) ^ ((d : ℝ) + 2 * s)) := by
        rw [hinternalReal]
      _ ≤ (1 / 2 : ℝ) * (2 * J.toReal) :=
        mul_le_mul_of_nonneg_left hrealFirstIntegral (by norm_num)
      _ = J.toReal := by ring
      _ = ∫ x : Space d, |u x| / (1 + ‖x‖ ^ ((d : ℝ) + 2 * s)) := by
        simpa only [g, N] using hJreal
  · calc
      (∫ x : Space d, |u x| / (1 + ‖x‖ ^ ((d : ℝ) + 2 * s))) = J.toReal := by
        simpa only [g, N] using hJreal.symm
      _ ≤ (2 : ℝ) ^ N * (weightedTailNorm s u).toReal := hrealSecond

end MathLeanDirichletHeatKernelBounds.Internal
