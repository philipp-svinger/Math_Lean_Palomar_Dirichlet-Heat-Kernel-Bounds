/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Real.Sqrt
import Mathlib.MeasureTheory.Group.Arithmetic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import MathLeanDirichletHeatKernelBounds.Internal.Interior.ReciprocalMomentProduct

/-! Generic analytic reciprocal-moment and tail-clearing lemmas.  These do not
produce the PDE estimates used as their hypotheses in the cited argument. -/

public section

open MeasureTheory

namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

/-- For finite spatial measure and actual `L²` data that is nonnegative only
almost everywhere, epsilon regularization makes both half moments integrable.
The product of the negative and positive half moments dominates the square of
the spatial mass.  The mass may be zero; no division occurs here. -/
theorem regularized_half_moments_product
    {α : Type*} [MeasurableSpace α] {ν : Measure α} [IsFiniteMeasure ν]
    (v : α → ℝ) (hv : MemLp v 2 ν)
    (hv_nonneg : 0 ≤ᵐ[ν] v) (ε : ℝ) (hε : 0 < ε) :
    Integrable (fun x => (v x + ε) ^ (-(1 / 2 : ℝ))) ν ∧
      Integrable (fun x => (v x + ε) ^ (1 / 2 : ℝ)) ν ∧
      (ν.real Set.univ) ^ 2 ≤
        (∫ x, (v x + ε) ^ (-(1 / 2 : ℝ)) ∂ν) *
          (∫ x, (v x + ε) ^ (1 / 2 : ℝ) ∂ν) := by
  let w : α → ℝ := fun x => v x + ε
  let f : α → ℝ := fun x => Real.sqrt (w x)
  let g : α → ℝ := fun x => (f x)⁻¹
  let C : ℝ := 1 + (Real.sqrt ε)⁻¹
  have hwLp : MemLp w 2 ν := by
    dsimp [w]
    exact hv.add (memLp_const ε)
  have hwInt : Integrable w ν :=
    memLp_one_iff_integrable.mp (hwLp.mono_exponent (by norm_num))
  have hw_nonneg : 0 ≤ᵐ[ν] w := by
    filter_upwards [hv_nonneg] with x hx
    dsimp [w]
    exact add_nonneg hx hε.le
  have hfAEMeasurable : AEStronglyMeasurable f ν := by
    exact Real.continuous_sqrt.comp_aestronglyMeasurable hwLp.aestronglyMeasurable
  have hf_sq_ae : (fun x => f x ^ 2) =ᵐ[ν] w := by
    filter_upwards [hw_nonneg] with x hx
    dsimp [f]
    exact Real.sq_sqrt hx
  have hf_sq_integrable : Integrable (fun x => f x ^ 2) ν :=
    hwInt.congr hf_sq_ae.symm
  have hfLp : MemLp f 2 ν :=
    (memLp_two_iff_integrable_sq hfAEMeasurable).2 hf_sq_integrable
  have hfInt : Integrable f ν :=
    memLp_one_iff_integrable.mp (hfLp.mono_exponent (by norm_num))
  have hgAEMeasurable : AEStronglyMeasurable g ν := by
    dsimp [g]
    exact (hfAEMeasurable.aemeasurable.inv).aestronglyMeasurable
  have hgInt : Integrable g ν := by
    refine (integrable_const C).mono' hgAEMeasurable ?_
    filter_upwards [hv_nonneg] with x hx
    have hbase : 0 < v x + ε := add_pos_of_nonneg_of_pos hx hε
    have hε_le : ε ≤ v x + ε := by
      simpa using add_le_add_right hx ε
    have hsqrt_le : Real.sqrt ε ≤ Real.sqrt (v x + ε) :=
      Real.sqrt_le_sqrt hε_le
    have hinv_le : (Real.sqrt (v x + ε))⁻¹ ≤ (Real.sqrt ε)⁻¹ :=
      (inv_le_inv₀ (Real.sqrt_pos.2 hbase) (Real.sqrt_pos.2 hε)).2 hsqrt_le
    change ‖(Real.sqrt (v x + ε))⁻¹‖ ≤ C
    rw [Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
    dsimp [C]
    exact hinv_le.trans
      (le_add_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1))
  have hf_pos : ∀ᵐ x ∂ν, 0 < f x := by
    filter_upwards [hv_nonneg] with x hx
    dsimp [f, w]
    exact Real.sqrt_pos.2 (add_pos_of_nonneg_of_pos hx hε)
  have hpos_eq :
      (fun x => (v x + ε) ^ (1 / 2 : ℝ)) =ᵐ[ν] f := by
    filter_upwards with x
    dsimp [f, w]
    exact (Real.sqrt_eq_rpow (v x + ε)).symm
  have hneg_eq :
      (fun x => (v x + ε) ^ (-(1 / 2 : ℝ))) =ᵐ[ν] g := by
    filter_upwards [hv_nonneg] with x hx
    have hbase : 0 ≤ v x + ε := add_nonneg hx hε.le
    dsimp [g, f, w]
    rw [Real.rpow_neg hbase (1 / 2 : ℝ), ← Real.sqrt_eq_rpow]
  have hpos_int : Integrable (fun x => (v x + ε) ^ (1 / 2 : ℝ)) ν :=
    hfInt.congr hpos_eq.symm
  have hneg_int : Integrable (fun x => (v x + ε) ^ (-(1 / 2 : ℝ))) ν :=
    hgInt.congr hneg_eq.symm
  have hproduct :=
    measure_real_sq_le_integral_mul_integral_inv f hfInt hgInt hf_pos
  have hpos_integral :
      (∫ x, (v x + ε) ^ (1 / 2 : ℝ) ∂ν) = ∫ x, f x ∂ν :=
    integral_congr_ae hpos_eq
  have hneg_integral :
      (∫ x, (v x + ε) ^ (-(1 / 2 : ℝ)) ∂ν) = ∫ x, g x ∂ν :=
    integral_congr_ae hneg_eq
  refine ⟨hneg_int, hpos_int, ?_⟩
  calc
    (ν.real Set.univ) ^ 2 ≤ (∫ x, f x ∂ν) * (∫ x, g x ∂ν) := hproduct
    _ = (∫ x, g x ∂ν) * (∫ x, f x ∂ν) := mul_comm _ _
    _ = (∫ x, (v x + ε) ^ (-(1 / 2 : ℝ)) ∂ν) *
        (∫ x, (v x + ε) ^ (1 / 2 : ℝ) ∂ν) := by
      rw [← hneg_integral, ← hpos_integral]

/-- A positive lower bound on the product of two nonnegative moments, together
with an upper bound on the positive moment, gives the pointwise tail-clearing
factor.  The proof includes the zero-tail case and assumes no positive-tail
premise. -/
theorem tail_pointwise_le_of_product_lower_bound
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (T A B : α → ℝ) (m S : ℝ)
    (hm : 0 < m) (hS : 0 ≤ S)
    (hT_nonneg : 0 ≤ᵐ[μ] T) (hA_nonneg : 0 ≤ᵐ[μ] A)
    (hB_nonneg : 0 ≤ᵐ[μ] B)
    (hproduct : ∀ᵐ t ∂μ, m ≤ A t * B t)
    (hB_le : B ≤ᵐ[μ] fun _ => S) :
    T ≤ᵐ[μ] fun t => (S / m) * (T t * A t) := by
  filter_upwards [hT_nonneg, hA_nonneg, hB_nonneg, hproduct, hB_le]
    with t hTt hAt hBt hprod hBbound
  have hBne : B t ≠ 0 := by
    intro hzero
    have hzeroProduct : m ≤ 0 := by
      simpa [hzero] using hprod
    exact (not_le_of_gt hm) hzeroProduct
  have hBpos : 0 < B t := lt_of_le_of_ne hBt (Ne.symm hBne)
  have hSpos : 0 < S := lt_of_lt_of_le hBpos hBbound
  have hAS : m ≤ A t * S := by
    calc
      m ≤ A t * B t := hprod
      _ ≤ A t * S := mul_le_mul_of_nonneg_left hBbound hAt
  have hA_lower : m / S ≤ A t := (div_le_iff₀ hSpos).2 hAS
  have hcancel : (S / m) * (m / S) = 1 := by
    rw [div_eq_mul_inv, div_eq_mul_inv]
    calc
      S * m⁻¹ * (m * S⁻¹) = (S * S⁻¹) * (m⁻¹ * m) := by ring
      _ = 1 := by
        rw [mul_inv_cancel₀ (ne_of_gt hSpos), inv_mul_cancel₀ (ne_of_gt hm), one_mul]
  have hcoefficient : 1 ≤ (S / m) * A t := by
    calc
      1 = (S / m) * (m / S) := hcancel.symm
      _ ≤ (S / m) * A t :=
        mul_le_mul_of_nonneg_left hA_lower (div_nonneg hS hm.le)
  calc
    T t = 1 * T t := by ring
    _ ≤ ((S / m) * A t) * T t := mul_le_mul_of_nonneg_right hcoefficient hTt
    _ = (S / m) * (T t * A t) := by ring

/-- Integrate the generic tail-clearing inequality.  The weighted tail is a
genuine integrable input; the pointwise factor bound also derives integrability
of `T`. -/
theorem integrable_and_integral_le_of_product_bounds
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (T A B : α → ℝ) (m S L : ℝ)
    (hm : 0 < m) (hS : 0 ≤ S)
    (hT_nonneg : 0 ≤ᵐ[μ] T) (hA_nonneg : 0 ≤ᵐ[μ] A)
    (hB_nonneg : 0 ≤ᵐ[μ] B)
    (hproduct : ∀ᵐ t ∂μ, m ≤ A t * B t)
    (hB_le : B ≤ᵐ[μ] fun _ => S)
    (hT_meas : AEStronglyMeasurable T μ)
    (hTA : Integrable (fun t => T t * A t) μ)
    (hL : (∫ t, T t * A t ∂μ) ≤ L) :
    Integrable T μ ∧ (∫ t, T t ∂μ) ≤ (S / m) * L := by
  have hpointwise := tail_pointwise_le_of_product_lower_bound
    T A B m S hm hS hT_nonneg hA_nonneg hB_nonneg hproduct hB_le
  let G : α → ℝ := fun t => (S / m) * (T t * A t)
  have hG : Integrable G μ := by
    dsimp [G]
    exact hTA.const_mul (S / m)
  have hTint : Integrable T μ := by
    refine hG.mono' hT_meas ?_
    filter_upwards [hT_nonneg, hpointwise] with t hTt hbound
    rw [Real.norm_of_nonneg hTt]
    simpa [G] using hbound
  refine ⟨hTint, ?_⟩
  calc
    (∫ t, T t ∂μ) ≤ ∫ t, G t ∂μ := integral_mono_ae hTint hG hpointwise
    _ = (S / m) * (∫ t, T t * A t ∂μ) := by
      dsimp [G]
      exact integral_const_mul (S / m) (fun t => T t * A t)
    _ ≤ (S / m) * L := mul_le_mul_of_nonneg_left hL (div_nonneg hS hm.le)

end MathLeanDirichletHeatKernelBounds.Internal.Interior
