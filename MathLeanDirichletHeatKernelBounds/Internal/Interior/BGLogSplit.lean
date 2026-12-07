/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The high/low moment split for the Bombieri–Giusti argument, with an arbitrary splitting
threshold and tail bound. See Clément–Zacher, Lemma 2.6, p. 6, before (6). -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

private theorem positive_moment_eq_norm_rpow_toReal
    {α : Type*} [MeasurableSpace α] {ν : Measure α} {f : α → ℝ}
    (hf : Measurable f) (hfpos : ∀ x, 0 < f x) {p : ℝ} (hp : 0 < p) :
    (∫ x, (f x) ^ p ∂ν) = (eLpNorm f (ENNReal.ofReal p) ν ^ p).toReal := by
  rw [eLpNorm_eq_eLpNorm' (ENNReal.ofReal_ne_zero_iff.mpr hp) (by simp)
    hf.aestronglyMeasurable, ENNReal.toReal_ofReal hp.le,
    ← lintegral_rpow_eNorm_eq_rpow_eLpNorm' hp]
  rw [integral_eq_lintegral_of_nonneg_ae
    (Filter.Eventually.of_forall fun x => Real.rpow_nonneg (hfpos x).le p)
    (hf.pow_const p).aestronglyMeasurable]
  congr 1
  apply lintegral_congr
  intro x
  rw [Real.eNorm_eq_ofReal (hfpos x).le,
    ENNReal.ofReal_rpow_of_pos (hfpos x)]

/-- On a measure of mass at most one, an actual finite q-moment and an actual
logarithmic tail bound imply the high/low p-moment estimate. No integrability,
Hölder estimate, or splitting estimate is supplied as a premise. The exponent
comparison used on the high-set restriction is Mathlib's Hölder consequence
`eLpNorm_le_eLpNorm_mul_rpow_measure_univ`; it permits every finite q > p > 0.
The estimate includes A = 0 and the zero measure. -/
theorem normalized_log_tail_moment_split
    {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (hμ : μ univ ≤ 1) {f : α → ℝ}
    (hf : Measurable f) (hfpos : ∀ x, 0 < f x)
    {p q M t A : ℝ} (hp : 0 < p) (hpq : p < q)
    (hM : 0 < M) (_ht : 0 < t) (hA : 0 ≤ A)
    (hfq : MemLp f (ENNReal.ofReal q) μ)
    (hnorm : eLpNorm f (ENNReal.ofReal q) μ ≤ ENNReal.ofReal M)
    (htail : μ {x | t < Real.log (f x)} ≤ ENNReal.ofReal A) :
    Integrable (fun x => (f x) ^ p) μ ∧
      (∫ x, (f x) ^ p ∂μ) ≤ Real.exp (p * t) + M ^ p * A ^ (1 - p / q) := by
  let : IsFiniteMeasure μ := ⟨hμ.trans_lt (by simp)⟩
  have hq : 0 < q := hp.trans hpq
  have hpqE : ENNReal.ofReal p ≤ ENNReal.ofReal q :=
    ENNReal.ofReal_le_ofReal hpq.le
  have hfp : MemLp f (ENNReal.ofReal p) μ := hfq.mono_exponent hpqE
  have habs : ∀ x, |f x| = f x := fun x => abs_of_pos (hfpos x)
  have hpowint : Integrable (fun x => (f x) ^ p) μ := by
    simpa only [ENNReal.toReal_ofReal hp.le, Real.norm_eq_abs,
      habs] using
      hfp.integrable_norm_rpow (ENNReal.ofReal_ne_zero_iff.mpr hp) (by simp)
  refine ⟨hpowint, ?_⟩
  let H : Set α := {x | Real.exp t < f x}
  have hH : MeasurableSet H := measurableSet_lt measurable_const hf
  -- Positivity identifies the actual high set with the logarithmic tail.
  have hHlog : H = {x | t < Real.log (f x)} := by
    ext x
    exact (Real.lt_log_iff_exp_lt (hfpos x)).symm
  have htailH : μ H ≤ ENNReal.ofReal A := by
    rw [hHlog]
    exact htail
  have hd : 0 ≤ 1 / p - 1 / q :=
    sub_nonneg.mpr (one_div_le_one_div_of_le hp hpq.le)
  have hr : 0 < 1 - p / q := sub_pos.mpr ((div_lt_one hq).2 hpq)
  have hexp : (1 / p - 1 / q) * p = 1 - p / q := by
    field_simp [hp.ne', hq.ne']
  -- Actual Hölder on μ restricted to H, followed by the actual q-norm bound.
  have hhighnorm : eLpNorm f (ENNReal.ofReal p) (μ.restrict H) ≤
      ENNReal.ofReal M * ENNReal.ofReal A ^ (1 / p - 1 / q) := by
    have hc := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hpqE
      (hfq.restrict H).aestronglyMeasurable
    simp only [ENNReal.toReal_ofReal hp.le, ENNReal.toReal_ofReal hq.le,
      Measure.restrict_apply_univ] at hc
    refine hc.trans (mul_le_mul' ?_ (ENNReal.rpow_le_rpow htailH hd))
    exact (eLpNorm_mono_measure f Measure.restrict_le_self).trans hnorm
  have hhighpower : eLpNorm f (ENNReal.ofReal p) (μ.restrict H) ^ p ≤
      ENNReal.ofReal (M ^ p * A ^ (1 - p / q)) := by
    have hb := ENNReal.rpow_le_rpow hhighnorm hp.le
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le, ← ENNReal.rpow_mul,
      hexp, ENNReal.ofReal_rpow_of_pos hM,
      ENNReal.ofReal_rpow_of_nonneg hA hr.le,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hM.le p)] at hb
    exact hb
  have hhigh : (∫ x in H, (f x) ^ p ∂μ) ≤ M ^ p * A ^ (1 - p / q) := by
    rw [positive_moment_eq_norm_rpow_toReal hf hfpos hp]
    have hb := ENNReal.toReal_mono (by simp) hhighpower
    rwa [ENNReal.toReal_ofReal (mul_nonneg (Real.rpow_nonneg hM.le p)
      (Real.rpow_nonneg hA (1 - p / q)))] at hb
  -- The low part is bounded pointwise; its measure is at most one.
  have hlowpoint : ∀ x ∈ Hᶜ, (f x) ^ p ≤ Real.exp (p * t) := by
    intro x hx
    have hxlog : Real.log (f x) ≤ t := le_of_not_gt (by
      simpa only [hHlog, Set.mem_compl_iff, Set.mem_ofPred_eq] using hx)
    rw [Real.rpow_def_of_pos (hfpos x) p]
    apply Real.exp_le_exp.mpr
    calc
      Real.log (f x) * p ≤ t * p := mul_le_mul_of_nonneg_right hxlog hp.le
      _ = p * t := mul_comm _ _
  have hlowmass : (μ Hᶜ).toReal ≤ 1 := by
    have hb : μ Hᶜ ≤ (1 : ℝ≥0∞) := (measure_mono (subset_univ _)).trans hμ
    simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono (by simp) hb
  have hlow : (∫ x in Hᶜ, (f x) ^ p ∂μ) ≤ Real.exp (p * t) := by
    calc
      (∫ x in Hᶜ, (f x) ^ p ∂μ) ≤ ∫ _x in Hᶜ, Real.exp (p * t) ∂μ :=
        setIntegral_mono_on hpowint.integrableOn (integrable_const _)
          hH.compl hlowpoint
      _ = (μ Hᶜ).toReal * Real.exp (p * t) := by
        rw [setIntegral_const, measureReal_def, smul_eq_mul]
      _ ≤ 1 * Real.exp (p * t) :=
        mul_le_mul_of_nonneg_right hlowmass (Real.exp_pos _).le
      _ = Real.exp (p * t) := one_mul _
  calc
    (∫ x, (f x) ^ p ∂μ) =
        (∫ x in H, (f x) ^ p ∂μ) + (∫ x in Hᶜ, (f x) ^ p ∂μ) :=
      (integral_add_compl hH hpowint).symm
    _ ≤ M ^ p * A ^ (1 - p / q) + Real.exp (p * t) := add_le_add hhigh hlow
    _ = Real.exp (p * t) + M ^ p * A ^ (1 - p / q) := add_comm _ _

end MathLeanDirichletHeatKernelBounds.Internal.Interior
