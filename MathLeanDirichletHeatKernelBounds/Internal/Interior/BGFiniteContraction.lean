/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Interior.BGExponentChoice
public import MathLeanDirichletHeatKernelBounds.Internal.Interior.BGLogSplit
public import MathLeanDirichletHeatKernelBounds.Internal.Interior.BGExponentialOptimization
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
The actual-moment one-step finite-target contraction in the Clément--Zacher
Bombieri--Giusti proof. This is an analytic lemma, not a PDE estimate, radius
iteration, full BG theorem, or Harnack inequality.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

/-- An actual finite q-moment, its actual q-norm, and the logarithmic tail
produce the one-step finite-target BG contraction from a genuine reverse
moment family. The cutoff is chosen from `c0`, `q`, and `eta` before `C`, the
measure, the function, `N`, or `ψ`. -/
theorem bg_finite_contraction {α : Type*} [MeasurableSpace α]
    {c0 q eta : ℝ} (hc0 : 0 < c0) (hq : 0 < q) (heta : 0 < eta) :
    ∃ ψ0 : ℝ, 0 < ψ0 ∧ ∀ C : ℝ, 1 ≤ C → ∀ μ : Measure α,
      μ Set.univ ≤ 1 → ∀ f : α → ℝ, Measurable f →
      (∀ x, 0 < f x) → ∀ N ψ : ℝ, 0 < N → ψ0 ≤ ψ →
      MemLp f (ENNReal.ofReal q) μ →
      eLpNorm f (ENNReal.ofReal q) μ = ENNReal.ofReal (Real.exp ψ) →
      (∀ level : ℝ, 0 < level →
        μ {x | level < Real.log (f x)} ≤ ENNReal.ofReal (c0 / level)) →
      (∀ p : ℝ, 0 < p → p < 1 → p < eta * q →
        ENNReal.ofReal N ≤
          ENNReal.ofReal (C ^ (1 / p - 1 / q)) *
            eLpNorm f (ENNReal.ofReal p) μ) →
      Real.log N ≤ (3 / 4 : ℝ) * ψ + 4 * c0 * C ^ 2 + Real.log 2 / q := by
  obtain ⟨ψ0, hψ0, hchoose⟩ := bg_finite_exponent_choice hc0 hq heta
  refine ⟨ψ0, hψ0, ?_⟩
  intro C hC μ hμ f hf hfpos N ψ hN hψ0ψ hfq hnorm htail hreverse
  let : IsFiniteMeasure μ := ⟨hμ.trans_lt (by simp)⟩
  let L : ℝ := Real.log (ψ / (2 * c0))
  let t : ℝ := ψ / (2 * L)
  let p : ℝ := 1 / (t + 1 / q)
  rcases hchoose ψ hψ0ψ with
    ⟨hψ, hL, ht, hp, hp1, hpη, _hψeq, hbalance⟩
  have hden : 0 < t + 1 / q := add_pos ht (one_div_pos.mpr hq)
  have hpq : p < q := by
    change 1 / (t + 1 / q) < q
    rw [div_lt_iff₀ hden]
    nlinarith [mul_pos hq ht, one_div_mul_cancel hq.ne']
  have htailHalf :
      μ {x | ψ / 2 < Real.log (f x)} ≤ ENNReal.ofReal (2 * c0 / ψ) := by
    have hscalar : c0 / (ψ / 2) = 2 * c0 / ψ := by
      field_simp [hψ.ne']
    simpa only [hscalar] using htail (ψ / 2) (by positivity)
  have hsplit := normalized_log_tail_moment_split μ hμ hf hfpos
    (p := p) (q := q) (M := Real.exp ψ) (t := ψ / 2) (A := 2 * c0 / ψ)
    hp hpq (Real.exp_pos ψ) (by positivity) (by positivity)
    hfq (le_of_eq hnorm) htailHalf
  have hmomentBound :
      (∫ x, (f x) ^ p ∂μ) ≤ 2 * Real.exp (p * ψ / 2) := by
    calc
      (∫ x, (f x) ^ p ∂μ) ≤
          Real.exp (p * (ψ / 2)) +
            (Real.exp ψ) ^ p * (2 * c0 / ψ) ^ (1 - p / q) := hsplit.2
      _ = Real.exp (p * ψ / 2) + Real.exp (p * ψ / 2) := by
        rw [show p * (ψ / 2) = p * ψ / 2 by ring, hbalance]
      _ = 2 * Real.exp (p * ψ / 2) := by ring
  have hfp : MemLp f (ENNReal.ofReal p) μ :=
    hfq.mono_exponent (ENNReal.ofReal_le_ofReal hpq.le)
  have hLpFormula :
      lpNorm f (ENNReal.ofReal p) μ =
        (∫ x, (f x) ^ p ∂μ) ^ (1 / p) := by
    rw [lpNorm_eq_integral_norm_rpow_toReal
      (ENNReal.ofReal_ne_zero_iff.mpr hp) (by simp) hfp.aestronglyMeasurable,
      ENNReal.toReal_ofReal hp.le]
    congr 1
    · apply integral_congr_ae
      filter_upwards with x
      rw [Real.norm_eq_abs, abs_of_pos (hfpos x)]
    · change p⁻¹ = 1 / p
      simp only [one_div]
  have hI0 : 0 ≤ ∫ x, (f x) ^ p ∂μ :=
    integral_nonneg fun x => Real.rpow_nonneg (hfpos x).le p
  have hexpRoot : Real.exp (p * ψ / 2) ^ (1 / p) = Real.exp (ψ / 2) := by
    calc
      Real.exp (p * ψ / 2) ^ (1 / p) =
          Real.exp ((p * ψ / 2) * (1 / p)) := (Real.exp_mul _ _).symm
      _ = Real.exp (ψ / 2) := by
        congr 1
        calc
          _ = (ψ / 2) * (p * p⁻¹) := by ring
          _ = ψ / 2 := by rw [mul_inv_cancel₀ hp.ne', mul_one]
  have hroot :
      (2 * Real.exp (p * ψ / 2)) ^ (1 / p) =
        2 ^ (1 / p) * Real.exp (ψ / 2) := by
    rw [Real.mul_rpow (by norm_num) (Real.exp_pos _).le, hexpRoot]
  let B : ℝ := 2 ^ (1 / p) * Real.exp (ψ / 2)
  have hLpBound : lpNorm f (ENNReal.ofReal p) μ ≤ B := by
    rw [hLpFormula]
    exact (Real.rpow_le_rpow hI0 hmomentBound (one_div_pos.mpr hp).le).trans_eq hroot
  have hLpENN : eLpNorm f (ENNReal.ofReal p) μ ≤ ENNReal.ofReal B := by
    rw [← ofReal_lpNorm hfp]
    exact ENNReal.ofReal_le_ofReal hLpBound
  have hCpos : 0 < C := lt_of_lt_of_le zero_lt_one hC
  let F : ℝ := C ^ (1 / p - 1 / q)
  have hFpos : 0 < F := Real.rpow_pos_of_pos hCpos _
  have hBpos : 0 < B := by
    dsimp [B]
    exact mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (Real.exp_pos _)
  have hFBpos : 0 < F * B := mul_pos hFpos hBpos
  have hreverseReal : N ≤ F * B := by
    apply (ENNReal.ofReal_le_ofReal_iff hFBpos.le).1
    calc
      ENNReal.ofReal N ≤
          ENNReal.ofReal F * eLpNorm f (ENNReal.ofReal p) μ :=
        hreverse p hp hp1 hpη
      _ ≤ ENNReal.ofReal F * ENNReal.ofReal B :=
        mul_le_mul' le_rfl hLpENN
      _ = ENNReal.ofReal (F * B) := (ENNReal.ofReal_mul hFpos.le).symm
  let D : ℝ := Real.log (2 * C)
  have h2Cpos : 0 < 2 * C := mul_pos (by norm_num) hCpos
  have hD : 0 ≤ D := by
    dsimp [D]
    exact Real.log_nonneg (by nlinarith [hC])
  have hpt : 1 / p = t + 1 / q := by
    dsimp [p]
    field_simp [hden.ne']
  have hlogProduct :
      Real.log (F * B) = ψ / 2 + t * Real.log (2 * C) + Real.log 2 / q := by
    rw [Real.log_mul hFpos.ne' hBpos.ne', Real.log_mul
      (Real.rpow_pos_of_pos (by norm_num) _).ne' (Real.exp_pos (ψ / 2)).ne',
      Real.log_rpow hCpos, Real.log_rpow (by norm_num : 0 < (2 : ℝ)),
      Real.log_exp, Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hCpos.ne', hpt]
    ring
  have hlogN : Real.log N ≤ Real.log (F * B) := Real.log_le_log hN hreverseReal
  have hbound :
      Real.log N ≤ ψ / 2 + t * Real.log (2 * C) + Real.log 2 / q :=
    hlogN.trans_eq hlogProduct
  have hcontract := bg_exponential_optimization_contraction
    hc0 hψ hL rfl hD hq hbound
  have hexpD : Real.exp (2 * D) = 4 * C ^ 2 := by
    dsimp [D]
    rw [show 2 * Real.log (2 * C) =
        Real.log (2 * C) + Real.log (2 * C) by ring,
      ← Real.log_mul h2Cpos.ne' h2Cpos.ne',
      Real.exp_log (mul_pos h2Cpos h2Cpos)]
    ring
  calc
    Real.log N ≤ (3 / 4 : ℝ) * ψ + c0 * Real.exp (2 * D) + Real.log 2 / q :=
      hcontract
    _ = (3 / 4 : ℝ) * ψ + 4 * c0 * C ^ 2 + Real.log 2 / q := by
      rw [hexpD]
      ring

end MathLeanDirichletHeatKernelBounds.Internal.Interior
