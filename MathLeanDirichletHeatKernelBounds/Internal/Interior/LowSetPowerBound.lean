/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.ChebyshevMarkov

/-! A Chebyshev threshold bound for actual cutoff low sets. -/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

/-- If `|w|` is at least `a` almost everywhere on `S`, the measure of `S`
is controlled by the real-exponent `L^q` norm of `w`. The statement allows
infinite norms and does not require `S` to be measurable: `measure_mono_ae`
and Mathlib's AEMeasurable Chebyshev inequality handle the exceptional sets. -/
theorem lowSet_threshold_measure_bound
    {α : Type*} [MeasurableSpace α] (μ : Measure α) (w : α → ℝ) (S : Set α)
    {a q : ℝ} (_ha : 0 < a) (hq : 0 < q)
    (hbound : ∀ᵐ x ∂μ, x ∈ S → a ≤ |w x|) :
    ENNReal.ofReal a ^ q * μ S ≤
      eLpNorm w (ENNReal.ofReal q) μ ^ q := by
  let p : ℝ≥0∞ := ENNReal.ofReal q
  have hp0 : p ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hq
  have hpTop : p ≠ ∞ := ENNReal.ofReal_ne_top
  have hpReal : p.toReal = q := by
    simp [p, ENNReal.toReal_ofReal hq.le]
  have hsubset : S ≤ᵐ[μ] {x | ENNReal.ofReal a ≤ ‖w x‖ₑ} := by
    filter_upwards [hbound] with x hx
    intro hxS
    have hxnorm : ENNReal.ofReal a ≤ ENNReal.ofReal |w x| :=
      ENNReal.ofReal_le_ofReal (hx hxS)
    simpa only [Real.eNorm_eq_ofReal_abs] using hxnorm
  have hcheb :=
    MeasureTheory.mul_meas_ge_le_pow_eLpNorm' μ hp0 hpTop
      (f := w) (ε := ENNReal.ofReal a)
  have hchebQ :
      ENNReal.ofReal a ^ q * μ {x | ENNReal.ofReal a ≤ ‖w x‖ₑ} ≤
        eLpNorm w p μ ^ q := by
    simpa only [hpReal] using hcheb
  calc
    ENNReal.ofReal a ^ q * μ S ≤
        ENNReal.ofReal a ^ q * μ {x | ENNReal.ofReal a ≤ ‖w x‖ₑ} := by
      exact mul_le_mul' le_rfl (measure_mono_ae hsubset)
    _ ≤ eLpNorm w (ENNReal.ofReal q) μ ^ q := by
      simpa only [p] using hchebQ

/-- On the set where the cutoff is one, the positive-part deficit above `k`
is at least `k-l` whenever `u < l < k`. The low set is null measurable from
the actual a.e.-strongly-measurable `u`; the estimate itself uses its literal
values and the general threshold lemma. -/
theorem measure_cutoff_deficit_lowSet_bound
    {α : Type*} [MeasurableSpace α] (μ : Measure α) (E : Set α)
    (hE : MeasurableSet E) (u η : α → ℝ) (k l q : ℝ)
    (hu : AEStronglyMeasurable u μ)
    (hη : ∀ x ∈ E, η x = 1) (hlk : l < k) (hq : 0 < q) :
    NullMeasurableSet (E ∩ {x | u x < l}) μ ∧
      ENNReal.ofReal (k - l) ^ q * μ (E ∩ {x | u x < l}) ≤
        eLpNorm (fun x => η x * max (k - u x) 0)
          (ENNReal.ofReal q) μ ^ q := by
  have hS : NullMeasurableSet (E ∩ {x | u x < l}) μ :=
    hE.nullMeasurableSet.inter
      (hu.aemeasurable.nullMeasurableSet_preimage measurableSet_Iio)
  have hgain : ∀ x ∈ E ∩ {x | u x < l},
      k - l ≤ |η x * max (k - u x) 0| := by
    intro x hx
    have hux : u x < l := hx.2
    have hkux : 0 ≤ k - u x := le_of_lt (sub_pos.mpr (hux.trans hlk))
    have hlevel : k - l ≤ k - u x := sub_le_sub_left hux.le k
    simpa [hη x hx.1, max_eq_left hkux, abs_of_nonneg hkux] using hlevel
  refine ⟨hS, ?_⟩
  apply lowSet_threshold_measure_bound μ
    (fun x => η x * max (k - u x) 0) (E ∩ {x | u x < l})
    (a := k - l) (q := q) (sub_pos.mpr hlk) hq
  exact Filter.Eventually.of_forall fun x hx => hgain x hx

end MathLeanDirichletHeatKernelBounds.Internal.Interior
