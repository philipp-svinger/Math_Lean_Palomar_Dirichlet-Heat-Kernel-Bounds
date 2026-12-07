/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.MixedNorms
import MathLeanDirichletHeatKernelBounds.Internal.Interior.ActiveSetHolderAE
import MathLeanDirichletHeatKernelBounds.Internal.Interior.ActiveSetMeasure
import MathLeanDirichletHeatKernelBounds.Internal.Interior.ActiveSetPowers
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Young absorption for the actual mixed-norm forcing on a measurable set. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open MeasureTheory Set
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ENNReal

private theorem real_mul_le_epsilon_sq (x y epsilon : ℝ)
    (hepsilon : 0 < epsilon) :
    x * y ≤ epsilon * y ^ 2 + (1 / (4 * epsilon)) * x ^ 2 := by
  have hden : 0 < 4 * epsilon := by positivity
  have hsquare : 0 ≤ (x - 2 * epsilon * y) ^ 2 / (4 * epsilon) :=
    div_nonneg (sq_nonneg _) hden.le
  have hexpand :
      (x - 2 * epsilon * y) ^ 2 / (4 * epsilon) =
        x ^ 2 / (4 * epsilon) - x * y + epsilon * y ^ 2 := by
    field_simp [ne_of_gt hden]
    ring
  rw [hexpand] at hsquare
  have hcomm : x ^ 2 / (4 * epsilon) = (1 / (4 * epsilon)) * x ^ 2 := by
    ring
  rw [hcomm] at hsquare
  linarith

/-- Young absorption for an actual forcing integral on a finite cylinder. The
active-set factor retains the Byun finite-volume power gain. -/
theorem mixed_holder_active_set_absorb {d : ℕ}
    (q r q' r' Q P : ℝ≥0∞)
    [ENNReal.HolderConjugate q q'] [ENNReal.HolderConjugate r r']
    (κ : ℝ) (hκ : 0 < κ)
    [ENNReal.HolderTriple Q (Q / ENNReal.ofReal (1 + 2 * κ)) q']
    [ENNReal.HolderTriple P (P / ENNReal.ofReal (1 + 2 * κ)) r']
    (hQ0 : Q ≠ 0) (hQtop : Q ≠ ∞)
    (hP0 : P ≠ 0) (hPtop : P ≠ ∞)
    (I : Set ℝ) (D : Set (Space d))
    (hI : volume I < ∞) (hD : volume D < ∞)
    (S : Set (SpaceTime d)) (hS : MeasurableSet S)
    (f v : SpaceTime d → ℝ)
    (hf : AEStronglyMeasurable f
      ((volume : Measure (SpaceTime d)).restrict (I ×ˢ D)))
    (hv : AEStronglyMeasurable v
      ((volume : Measure (SpaceTime d)).restrict (I ×ˢ D)))
    (hfN : mixedLpNorm q r I D f < ∞)
    (hvN : mixedLpNorm Q P I D v < ∞)
    (epsilon : ℝ) (hepsilon : 0 < epsilon) :
    (∫⁻ z in I ×ˢ D, ‖f z * S.indicator v z‖ₑ) ≤
      ENNReal.ofReal epsilon * (mixedLpNorm Q P I D v) ^ 2 +
        ENNReal.ofReal (1 / (4 * epsilon)) *
          (mixedLpNorm q r I D f) ^ 2 *
            (volume D ^ (1 / P.toReal) * volume I ^ (1 / Q.toReal)) ^ (2 * κ) *
              (mixedLpNorm Q P I D
                (S.indicator (fun _ => (1 : ℝ)))) ^ (2 * (1 + κ)) := by
  let a : ℝ := 1 + 2 * κ
  let c : ℝ≥0∞ := ENNReal.ofReal a
  let χ : SpaceTime d → ℝ := S.indicator (fun _ => (1 : ℝ))
  let U : ℝ≥0∞ := Q / c
  let V : ℝ≥0∞ := P / c
  let F : ℝ≥0∞ := mixedLpNorm q r I D f
  let W : ℝ≥0∞ := mixedLpNorm Q P I D v
  let A : ℝ≥0∞ := mixedLpNorm U V I D χ
  let Bpow : ℝ≥0∞ :=
    (volume D ^ (1 / P.toReal) * volume I ^ (1 / Q.toReal)) ^ (2 * κ)
  let Hpow : ℝ≥0∞ :=
    (mixedLpNorm Q P I D χ) ^ (2 * (1 + κ))
  change (∫⁻ z in I ×ˢ D, ‖f z * S.indicator v z‖ₑ) ≤
    ENNReal.ofReal epsilon * W ^ 2 +
      ENNReal.ofReal (1 / (4 * epsilon)) * F ^ 2 * Bpow * Hpow
  have ha : 0 < a := by
    dsimp [a]
    linarith
  have hc0 : c ≠ 0 := by
    dsimp [c]
    exact ENNReal.ofReal_ne_zero_iff.mpr ha
  have hUtop : U ≠ ∞ := by
    dsimp [U]
    exact ENNReal.div_ne_top hQtop hc0
  have hVtop : V ≠ ∞ := by
    dsimp [V]
    exact ENNReal.div_ne_top hPtop hc0
  have hq'one : 1 ≤ q' := ENNReal.HolderConjugate.one_le q' q
  have hr'one : 1 ≤ r' := ENNReal.HolderConjugate.one_le r' r
  have hUone : 1 ≤ U :=
    hq'one.trans (ENNReal.HolderTriple.le U Q q')
  have hVone : 1 ≤ V :=
    hr'one.trans (ENNReal.HolderTriple.le V P r')
  have hU0 : U ≠ 0 := ne_of_gt (zero_lt_one.trans_le hUone)
  have hV0 : V ≠ 0 := ne_of_gt (zero_lt_one.trans_le hVone)
  have hAfinite : A < ∞ := by
    change mixedLpNorm U V I D χ < ∞
    exact (mixedLpNorm_indicator_const_one_bound U V hU0 hUtop hV0 hVtop
      I D hI hD S hS).2
  have hholder := mixed_holder_active_set_ae q r q' r' Q P U V
    I D hI hD hUtop hVtop S hS f v hf hv hfN hvN
  have hpower := mixedLpNorm_indicator_tilde_sq_bound Q P
    hQ0 hQtop hP0 hPtop κ hκ I D hI hD S hS
  have hApower : A ^ 2 ≤ Bpow * Hpow := by
    change (mixedLpNorm U V I D χ) ^ 2 ≤
      (volume D ^ (1 / P.toReal) * volume I ^ (1 / Q.toReal)) ^ (2 * κ) *
        (mixedLpNorm Q P I D χ) ^ (2 * (1 + κ))
    exact hpower
  have hFAfinite : F * A < ∞ := ENNReal.mul_lt_top hfN hAfinite
  have hYoung : (F * A) * W ≤ ENNReal.ofReal epsilon * W ^ 2 +
      ENNReal.ofReal (1 / (4 * epsilon)) * (F * A) ^ 2 := by
    have hreal := real_mul_le_epsilon_sq (F * A).toReal W.toReal epsilon hepsilon
    have hcoeff : 0 ≤ 1 / (4 * epsilon) := by positivity
    have hsum :
        ENNReal.ofReal ((F * A).toReal * W.toReal) ≤
          ENNReal.ofReal (epsilon * W.toReal ^ 2) +
            ENNReal.ofReal ((1 / (4 * epsilon)) * (F * A).toReal ^ 2) := by
      rw [← ENNReal.ofReal_add
        (mul_nonneg hepsilon.le (sq_nonneg W.toReal))
        (mul_nonneg hcoeff (sq_nonneg (F * A).toReal))]
      exact ENNReal.ofReal_le_ofReal hreal
    have hleft : ENNReal.ofReal ((F * A).toReal * W.toReal) = (F * A) * W := by
      rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal hFAfinite.ne, ENNReal.ofReal_toReal hvN.ne]
    have hwterm : ENNReal.ofReal (epsilon * W.toReal ^ 2) =
        ENNReal.ofReal epsilon * W ^ 2 := by
      rw [ENNReal.ofReal_mul hepsilon.le,
        ENNReal.ofReal_pow ENNReal.toReal_nonneg 2,
        ENNReal.ofReal_toReal hvN.ne]
    have hFAtterm : ENNReal.ofReal ((1 / (4 * epsilon)) * (F * A).toReal ^ 2) =
        ENNReal.ofReal (1 / (4 * epsilon)) * (F * A) ^ 2 := by
      rw [ENNReal.ofReal_mul hcoeff,
        ENNReal.ofReal_pow ENNReal.toReal_nonneg 2,
        ENNReal.ofReal_toReal hFAfinite.ne]
    rw [hleft, hwterm, hFAtterm] at hsum
    exact hsum
  have hsecond :
      ENNReal.ofReal (1 / (4 * epsilon)) * (F * A) ^ 2 ≤
        ENNReal.ofReal (1 / (4 * epsilon)) * F ^ 2 * Bpow * Hpow := by
    calc
      ENNReal.ofReal (1 / (4 * epsilon)) * (F * A) ^ 2 =
          ENNReal.ofReal (1 / (4 * epsilon)) * (F ^ 2 * A ^ 2) := by rw [mul_pow]
      _ ≤ ENNReal.ofReal (1 / (4 * epsilon)) * (F ^ 2 * (Bpow * Hpow)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hApower zero_le) zero_le
      _ = ENNReal.ofReal (1 / (4 * epsilon)) * F ^ 2 * Bpow * Hpow := by
        rw [mul_assoc, mul_assoc]
  calc
    (∫⁻ z in I ×ˢ D, ‖f z * S.indicator v z‖ₑ) ≤ F * (A * W) := hholder
    _ = (F * A) * W := (mul_assoc F A W).symm
    _ ≤ ENNReal.ofReal epsilon * W ^ 2 +
        ENNReal.ofReal (1 / (4 * epsilon)) * (F * A) ^ 2 := hYoung
    _ ≤ ENNReal.ofReal epsilon * W ^ 2 +
        ENNReal.ofReal (1 / (4 * epsilon)) * F ^ 2 * Bpow * Hpow :=
      add_le_add (le_refl _) hsecond

end MathLeanDirichletHeatKernelBounds.Internal.Interior
