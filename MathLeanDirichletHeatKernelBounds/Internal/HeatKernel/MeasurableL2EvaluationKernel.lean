/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.PositiveL2EvaluationDensity
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.Probability.Kernel.RadonNikodym

/-! A common measurable density for the positive point-evaluation measures. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

open Filter MeasureTheory Set
open scoped ENNReal

/-- The evaluations of Borel indicators give a measurable family of measures.
Normalize their finite masses when applying the jointly measurable
Radon–Nikodym theorem, then recover the original evaluations on every L²
datum. This uses one density for all data and parameters. -/
theorem measurable_positive_l2_evaluation_density_exists
    {Z X : Type*} [MeasurableSpace Z] [MeasurableSpace X]
    [MeasurableSpace.CountableOrCountablyGenerated Z X]
    (μ : Measure X) [IsFiniteMeasure μ]
    (ev : Z → (Lp ℝ 2 μ →L[ℝ] ℝ))
    (hMeas : ∀ f : Lp ℝ 2 μ, Measurable fun z => ev z f)
    (hPos : ∀ z (f : Lp ℝ 2 μ), (∀ᵐ x ∂μ, 0 ≤ f x) → 0 ≤ ev z f) :
    ∃ k : Z → X → ℝ, Measurable (Function.uncurry k) ∧
      (∀ z x, 0 ≤ k z x) ∧
      ∀ z, MemLp (k z) 2 μ ∧ ∀ f : Lp ℝ 2 μ,
        Integrable (fun x => k z x * f x) μ ∧
        ev z f = ∫ x, k z x * f x ∂μ := by
  let one : X → ℝ := fun _ => 1
  have hOne : MemLp one 2 μ := memLp_const 1
  let e₁ := hOne.toLp one
  have he₁ : ∀ᵐ x ∂μ, 0 ≤ e₁ x := by
    filter_upwards [hOne.coeFn_toLp] with x hx
    simpa only [e₁, hx, one] using (zero_le_one : (0 : ℝ) ≤ 1)
  let mass (z : Z) := ev z e₁
  have hMass (z : Z) : 0 ≤ mass z := hPos z e₁ he₁
  let C (z : Z) := 1 + mass z
  have hC (z : Z) : 0 < C z := add_pos_of_pos_of_nonneg one_pos (hMass z)
  have hCMeas : Measurable C := measurable_const.add (hMeas e₁)
  let E (z : Z) : Lp ℝ 2 μ →L[ℝ] ℝ := (C z)⁻¹ • ev z
  have hEMeas (f : Lp ℝ 2 μ) : Measurable fun z => E z f :=
    hCMeas.inv.mul (hMeas f)
  have hEPos (z : Z) (f : Lp ℝ 2 μ) (hf : ∀ᵐ x ∂μ, 0 ≤ f x) : 0 ≤ E z f :=
    mul_nonneg (inv_nonneg.mpr (hC z).le) (hPos z f hf)
  have hRows (z : Z) := positive_l2_evaluation_density_exists μ (E z) (hEPos z)
  choose p hpMeas hpPos hpLp hpNorm hpEval using hRows
  let ν (z : Z) := μ.withDensity (fun x => ENNReal.ofReal (p z x))
  have hν (z : Z) (S : Set X) (hS : MeasurableSet S) :
      ν z S = ENNReal.ofReal (E z
        ((memLp_indicator_const 2 hS.nullMeasurableSet (1 : ℝ) (Or.inr (measure_ne_top μ S))).toLp
          (S.indicator one))) := by
    let g := S.indicator one
    let hg : MemLp g 2 μ :=
      memLp_indicator_const 2 hS.nullMeasurableSet (1 : ℝ) (Or.inr (measure_ne_top μ S))
    have hRep : E z (hg.toLp g) = ∫ x in S, p z x ∂μ := by
      rw [(hpEval z (hg.toLp g)).2, ← integral_indicator hS]
      apply integral_congr_ae
      filter_upwards [hg.coeFn_toLp] with x hx
      rw [hx]
      by_cases hxS : x ∈ S
      · simp only [g, indicator_of_mem hxS, one, mul_one]
      · simp only [g, indicator_of_notMem hxS, mul_zero]
    change ν z S = ENNReal.ofReal (E z (hg.toLp g))
    rw [hRep, show ν z = μ.withDensity (fun x => ENNReal.ofReal (p z x)) from rfl,
      withDensity_apply _ hS, ofReal_integral_eq_lintegral_ofReal
        ((hpLp z).integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)).integrableOn
        (ae_of_all _ (hpPos z))]
  have hνMeas : Measurable ν := by
    apply Measure.measurable_of_measurable_coe
    intro S hS
    simp_rw [hν _ S hS]
    exact (hEMeas _).ennreal_ofReal
  let κ : ProbabilityTheory.Kernel Z X := ⟨ν, hνMeas⟩
  have hνone (z : Z) : ν z univ = ENNReal.ofReal (E z e₁) := by
    simpa only [indicator_univ, e₁] using hν z univ MeasurableSet.univ
  let _ : ProbabilityTheory.IsFiniteKernel κ := ⟨⟨1, ENNReal.one_lt_top, fun z => by
    change ν z univ ≤ 1
    rw [hνone]
    apply ENNReal.ofReal_le_one.mpr
    change (C z)⁻¹ * mass z ≤ 1
    rw [mul_comm, ← div_eq_mul_inv]
    exact (div_le_one (hC z)).mpr (le_add_of_nonneg_left zero_le_one)⟩⟩
  let eta := ProbabilityTheory.Kernel.const Z μ
  let d := ProbabilityTheory.Kernel.rnDeriv κ eta
  have hdMeas : Measurable (Function.uncurry d) :=
    ProbabilityTheory.Kernel.measurable_rnDeriv κ eta
  have hD (z : Z) : (fun x => (d z x).toReal) =ᵐ[μ] p z := by
    have hJoint : d z =ᵐ[μ] (ν z).rnDeriv μ :=
      ProbabilityTheory.Kernel.rnDeriv_eq_rnDeriv_measure (κ := κ) (η := eta) (a := z)
    have hSection := Measure.rnDeriv_withDensity μ (hpMeas z).ennreal_ofReal
    filter_upwards [hJoint, hSection] with x hx hy
    change d z x = (ν z).rnDeriv μ x at hx
    rw [hx, hy, ENNReal.toReal_ofReal (hpPos z x)]
  let k (z : Z) (x : X) := C z * (d z x).toReal
  have hk (z : Z) : k z =ᵐ[μ] fun x => C z * p z x := (hD z).mono fun x hx => by
    simp only [k, hx]
  refine ⟨k, (hCMeas.comp measurable_fst).mul hdMeas.ennreal_toReal,
    fun z _ => mul_nonneg (hC z).le ENNReal.toReal_nonneg, ?_⟩
  intro z
  refine ⟨MemLp.ae_eq (hk z).symm ((hpLp z).const_smul (C z)), ?_⟩
  intro f
  have hProd : (fun x => C z * (p z x * f x)) =ᵐ[μ] fun x => k z x * f x := by
    filter_upwards [hk z] with x hx
    rw [hx, mul_assoc]
  refine ⟨((hpEval z f).1.const_mul (C z)).congr hProd, ?_⟩
  calc
    ev z f = C z * E z f := by
      change _ = C z * ((C z)⁻¹ * ev z f)
      rw [← mul_assoc, mul_inv_cancel₀ (hC z).ne', one_mul]
    _ = ∫ x, C z * (p z x * f x) ∂μ := by rw [(hpEval z f).2, integral_const_mul]
    _ = _ := integral_congr_ae hProd

end MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

end
