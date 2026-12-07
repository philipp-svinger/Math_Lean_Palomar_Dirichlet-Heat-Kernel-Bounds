/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Hilbert.Triple
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.PositivePartPotential
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.EnergyTruncation
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff

/-! Shifting an actual given-cutoff L² trace by
its fixed level increment. This is a trace transformation, not a construction
of a trace from an original public weak solution. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open MeasureTheory Set Filter
open MathLeanDirichletHeatKernelBounds.Internal
open MathLeanDirichletHeatKernelBounds.Internal.Variational
open scoped ENNReal Interval InnerProductSpace

private theorem givenCutoff_trace_positivePart_mul (c y : ℝ) (hc : 0 ≤ c) :
    positivePart (c * y) = c * positivePart y := by
  unfold positivePart
  by_cases hy : 0 ≤ y
  · rw [max_eq_left hy, max_eq_left (mul_nonneg hc hy)]
  · have hy' := le_of_not_ge hy
    rw [max_eq_right hy', max_eq_right (mul_nonpos_of_nonneg_of_nonpos hc hy')]
    simp only [mul_zero]

private theorem constant_shift_pivot_tensor_integral
    {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : HilbertTriple V H) {a b : ℝ} (hab : a < b)
    (h : ℝ → H) (hh : ContinuousOn h (Icc a b)) (cH : H)
    (η : ℝ → ℝ) (hη : ContDiff ℝ (↑(⊤ : ℕ∞)) η)
    (hηI : tsupport η ⊆ Ioo a b) (v : V) :
    -(∫ t in Ioo a b, deriv η t * T.pivot (h t - cH) v) =
      -(∫ t in Ioo a b, deriv η t * T.pivot (h t) v) := by
  have hηderiv : Continuous (deriv η) :=
    (contDiff_infty_iff_deriv.mp hη).2.continuous
  have hpair : ContinuousOn (fun t => T.pivot (h t) v) (Icc a b) :=
    (ContinuousLinearMap.apply ℝ ℝ v).continuous.comp_continuousOn
      (T.pivotCLM.continuous.comp_continuousOn hh)
  have hconst : ContinuousOn (fun _ : ℝ => T.pivot cH v) (Icc a b) :=
    continuousOn_const
  have hi : Integrable (fun t => deriv η t * T.pivot (h t) v)
      (volume.restrict (Ioo a b)) :=
    (hηderiv.continuousOn.mul hpair).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hc : Integrable (fun t => deriv η t * T.pivot cH v)
      (volume.restrict (Ioo a b)) :=
    (hηderiv.continuousOn.mul hconst).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have haη : η a = 0 := by
    by_contra hne
    exact (lt_irrefl a) (hηI (subset_tsupport η hne)).1
  have hbη : η b = 0 := by
    by_contra hne
    exact (lt_irrefl b) (hηI (subset_tsupport η hne)).2
  have hderivIoc : (∫ t in Ioc a b, deriv η t) = 0 := by
    rw [← intervalIntegral.integral_of_le hab.le,
      intervalIntegral.integral_deriv_of_contDiffOn_Icc
        (hη.of_le (m := 1) (by simp)).contDiffOn hab.le, hbη, haη]
    exact sub_self 0
  have hderivIoo : (∫ t in Ioo a b, deriv η t) = 0 := by
    rw [← integral_Ioc_eq_integral_Ioo]
    exact hderivIoc
  have hp (t : ℝ) : T.pivot (h t - cH) v = T.pivot (h t) v - T.pivot cH v :=
    congrArg (fun L : V →L[ℝ] ℝ => L v) (T.pivotCLM.map_sub (h t) cH)
  have he : (∫ t in Ioo a b, deriv η t * T.pivot (h t - cH) v) =
      ∫ t in Ioo a b, deriv η t * T.pivot (h t) v := by
    calc
      _ = ∫ t in Ioo a b,
          (deriv η t * T.pivot (h t) v - deriv η t * T.pivot cH v) :=
        integral_congr_ae (Filter.Eventually.of_forall fun t =>
          (congrArg (fun x : ℝ => deriv η t * x) (hp t)).trans (mul_sub _ _ _))
      _ = (∫ t in Ioo a b, deriv η t * T.pivot (h t) v) -
          (∫ t in Ioo a b, deriv η t * T.pivot cH v) := integral_sub hi hc
      _ = (∫ t in Ioo a b, deriv η t * T.pivot (h t) v) -
          (∫ t in Ioo a b, deriv η t) * T.pivot cH v :=
        congrArg (fun x : ℝ => (∫ t in Ioo a b, deriv η t * T.pivot (h t) v) - x)
          (integral_mul_const (T.pivot cH v) (deriv η))
      _ = _ := by rw [hderivIoo, zero_mul, sub_zero]
  exact congrArg Neg.neg he

/-- A supplied measurable cutoff and actual continuous trace of `eta * u`
give a fixed L² increment and the literal trace of `eta * (u - k)`. Its
positive part is the same-cutoff level, and its compact-time pivot derivative
agrees with that of the original trace. The real level need not be nonnegative. -/
theorem givenCutoff_level_trace
    {d : ℕ} (hd : 0 < d) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (a b : ℝ) (hab : a < b) (E : Set (Space d))
    (hE : IsOpen E) (hbE : Bornology.IsBounded E)
    (eta : Space d → ℝ) (hη : Measurable eta)
    (hηrange : ∀ x, eta x ∈ Icc (0 : ℝ) 1)
    (k : ℝ) (u : SpaceTime d → ℝ)
    (h : ℝ → Lp ℝ 2 (volume.restrict E))
    (hcont : ContinuousOn h (Icc a b))
    (htrace : ∀ᵐ t ∂volume.restrict (Ioo a b),
      (h t : Space d → ℝ) =ᵐ[volume.restrict E] (fun x => eta x * u (t, x))) :
    ∃ (cE : Lp ℝ 2 (volume.restrict E))
      (hlevel : ℝ → Lp ℝ 2 (volume.restrict E)),
      (cE : Space d → ℝ) =ᵐ[volume.restrict E] (fun x => k * eta x) ∧
      hlevel = (fun t => h t - cE) ∧
      ContinuousOn hlevel (Icc a b) ∧
      (∀ᵐ t ∂volume.restrict (Ioo a b),
        (hlevel t : Space d → ℝ) =ᵐ[volume.restrict E]
          (fun x => eta x * (u (t, x) - k))) ∧
      (∀ᵐ t ∂volume.restrict (Ioo a b),
        (positivePartL2 (hlevel t) : Space d → ℝ) =ᵐ[volume.restrict E]
          (fun x => eta x * levelPositivePart k (u (t, x)))) ∧
      (∀ (η : ℝ → ℝ) (_hηt : ContDiff ℝ (↑(⊤ : ℕ∞)) η),
        tsupport η ⊆ Ioo a b → ∀ v : HsZero d s E,
        -(∫ t in Ioo a b, deriv η t *
          (energyTriple hd s hs0 hs1 E hE).pivot (hlevel t) v) =
        -(∫ t in Ioo a b, deriv η t *
          (energyTriple hd s hs0 hs1 E hE).pivot (h t) v)) := by
  have : IsFiniteMeasure (volume.restrict E) :=
    isFiniteMeasure_restrict.mpr hbE.measure_lt_top.ne
  have hconstant : MemLp (fun _ : Space d => k) 2 (volume.restrict E) := memLp_const k
  have hmul : MemLp (fun x => k * eta x) 2 (volume.restrict E) := by
    apply hconstant.of_le (measurable_const.mul hη).aestronglyMeasurable
    filter_upwards [] with x
    change ‖k * eta x‖ ≤ ‖k‖
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hηrange x).1]
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left (hηrange x).2 (abs_nonneg k)
  let cE : Lp ℝ 2 (volume.restrict E) := hmul.toLp (fun x => k * eta x)
  have hcE : (cE : Space d → ℝ) =ᵐ[volume.restrict E] (fun x => k * eta x) :=
    hmul.coeFn_toLp
  let hlevel : ℝ → Lp ℝ 2 (volume.restrict E) := fun t => h t - cE
  have hshiftCont : ContinuousOn hlevel (Icc a b) := hcont.sub continuousOn_const
  have hshift : ∀ᵐ t ∂volume.restrict (Ioo a b),
      (hlevel t : Space d → ℝ) =ᵐ[volume.restrict E]
        (fun x => eta x * (u (t, x) - k)) := by
    filter_upwards [htrace] with t ht
    filter_upwards [Lp.coeFn_sub (h t) cE, hcE, ht] with x hsub hc hu
    rw [hsub, Pi.sub_apply, hc, hu]
    ring
  have hpositive : ∀ᵐ t ∂volume.restrict (Ioo a b),
      (positivePartL2 (hlevel t) : Space d → ℝ) =ᵐ[volume.restrict E]
        (fun x => eta x * levelPositivePart k (u (t, x))) := by
    filter_upwards [hshift] with t ht
    filter_upwards [positivePartL2_ae (hlevel t), ht] with x hp hx
    rw [hp, hx]
    simpa only [positivePart, levelPositivePart] using
      givenCutoff_trace_positivePart_mul (eta x) (u (t, x) - k) (hηrange x).1
  refine ⟨cE, hlevel, hcE, rfl, hshiftCont, hshift, hpositive, ?_⟩
  intro η hηt hηI v
  exact constant_shift_pivot_tensor_integral (energyTriple hd s hs0 hs1 E hE)
    hab h hcont cE η hηt hηI v

end MathLeanDirichletHeatKernelBounds.Internal.Interior
