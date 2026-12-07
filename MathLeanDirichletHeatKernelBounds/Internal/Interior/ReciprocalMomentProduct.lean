/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! A general finite-measure Cauchy estimate for a positive function and its
reciprocal.  It gives a division-free form of the Jensen reciprocal-average
step used in the cited weak Harnack proof; the general-carrier statement here
is an auxiliary inequality, not a verbatim theorem from that source. -/

public section

open MeasureTheory

namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

/-- For an almost-everywhere positive integrable function with integrable
reciprocal, the product of the two moments dominates the square of the total
mass.  The proof derives the two `L²` square-root bounds from the stated
integrability hypotheses and applies Cauchy--Schwarz. -/
theorem measure_real_sq_le_integral_mul_integral_inv
    {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    (f : α → ℝ) (hf : Integrable f μ)
    (hinvf : Integrable (fun x => (f x)⁻¹) μ)
    (hf_pos : ∀ᵐ x ∂μ, 0 < f x) :
    (μ.real Set.univ) ^ 2 ≤ (∫ x, f x ∂μ) * (∫ x, (f x)⁻¹ ∂μ) := by
  let sqrtF : α → ℝ := fun x => Real.sqrt (f x)
  let sqrtInvF : α → ℝ := fun x => Real.sqrt ((f x)⁻¹)
  have hSqrtFSq : (fun x => sqrtF x ^ 2) =ᵐ[μ] f := by
    filter_upwards [hf_pos] with x hx
    dsimp [sqrtF]
    exact Real.sq_sqrt hx.le
  have hSqrtInvFSq :
      (fun x => sqrtInvF x ^ 2) =ᵐ[μ] fun x => (f x)⁻¹ := by
    filter_upwards [hf_pos] with x hx
    dsimp [sqrtInvF]
    exact Real.sq_sqrt (inv_nonneg.mpr hx.le)
  have hSqrtFSqInt : Integrable (fun x => sqrtF x ^ 2) μ :=
    hf.congr hSqrtFSq.symm
  have hSqrtInvFSqInt : Integrable (fun x => sqrtInvF x ^ 2) μ :=
    hinvf.congr hSqrtInvFSq.symm
  have hSqrtFMem : MemLp sqrtF 2 μ :=
    (memLp_two_iff_integrable_sq
      (Real.continuous_sqrt.comp_aestronglyMeasurable hf.aestronglyMeasurable)).2
      hSqrtFSqInt
  have hSqrtInvFMem : MemLp sqrtInvF 2 μ :=
    (memLp_two_iff_integrable_sq
      (Real.continuous_sqrt.comp_aestronglyMeasurable hinvf.aestronglyMeasurable)).2
      hSqrtInvFSqInt
  have hSqrtFNonneg : 0 ≤ᵐ[μ] sqrtF :=
    Filter.Eventually.of_forall fun x => by
      dsimp [sqrtF]
      exact Real.sqrt_nonneg _
  have hSqrtInvFNonneg : 0 ≤ᵐ[μ] sqrtInvF :=
    Filter.Eventually.of_forall fun x => by
      dsimp [sqrtInvF]
      exact Real.sqrt_nonneg _
  have hHolder := integral_mul_le_Lp_mul_Lq_of_nonneg
      (μ := μ) (f := sqrtF) (g := sqrtInvF)
      (p := (2 : ℝ)) (q := (2 : ℝ)) Real.HolderConjugate.two_two
      hSqrtFNonneg hSqrtInvFNonneg
      (by simpa using hSqrtFMem) (by simpa using hSqrtInvFMem)
  have hHolderSquares :
      (∫ x, sqrtF x * sqrtInvF x ∂μ) ≤
        (∫ x, sqrtF x ^ 2 ∂μ) ^ (1 / (2 : ℝ)) *
          (∫ x, sqrtInvF x ^ 2 ∂μ) ^ (1 / (2 : ℝ)) := by
    simpa only [Real.rpow_two] using hHolder
  have hSqrtFIntegral :
      (∫ x, sqrtF x ^ 2 ∂μ) = ∫ x, f x ∂μ :=
    integral_congr_ae hSqrtFSq
  have hSqrtInvFIntegral :
      (∫ x, sqrtInvF x ^ 2 ∂μ) = ∫ x, (f x)⁻¹ ∂μ :=
    integral_congr_ae hSqrtInvFSq
  have hProductOne : (fun x => sqrtF x * sqrtInvF x) =ᵐ[μ] fun _ => (1 : ℝ) := by
    filter_upwards [hf_pos] with x hx
    dsimp [sqrtF, sqrtInvF]
    rw [Real.sqrt_inv]
    exact mul_inv_cancel₀ (ne_of_gt (Real.sqrt_pos.2 hx))
  have hMassIntegral :
      (∫ x, sqrtF x * sqrtInvF x ∂μ) = μ.real Set.univ := by
    calc
      (∫ x, sqrtF x * sqrtInvF x ∂μ) = ∫ x, (1 : ℝ) ∂μ :=
        integral_congr_ae hProductOne
      _ = μ.real Set.univ := by
        simp only [integral_const, smul_eq_mul, mul_one]
  have hHolderRoot :
      μ.real Set.univ ≤
        (∫ x, f x ∂μ) ^ (1 / (2 : ℝ)) *
          (∫ x, (f x)⁻¹ ∂μ) ^ (1 / (2 : ℝ)) := by
    rw [hMassIntegral, hSqrtFIntegral, hSqrtInvFIntegral] at hHolderSquares
    exact hHolderSquares
  have hHolderSqrt :
      μ.real Set.univ ≤
        Real.sqrt (∫ x, f x ∂μ) * Real.sqrt (∫ x, (f x)⁻¹ ∂μ) := by
    simpa only [← Real.sqrt_eq_rpow] using hHolderRoot
  have hfNonneg : 0 ≤ᵐ[μ] f := hf_pos.mono fun _ hx => hx.le
  have hinvfNonneg : 0 ≤ᵐ[μ] fun x => (f x)⁻¹ :=
    hf_pos.mono fun _ hx => (inv_pos.mpr hx).le
  have hIntegralNonneg : 0 ≤ ∫ x, f x ∂μ := integral_nonneg_of_ae hfNonneg
  have hIntegralInvNonneg : 0 ≤ ∫ x, (f x)⁻¹ ∂μ :=
    integral_nonneg_of_ae hinvfNonneg
  have hMassNonneg : 0 ≤ μ.real Set.univ := measureReal_nonneg
  have hRootsProductNonneg :
      0 ≤ Real.sqrt (∫ x, f x ∂μ) * Real.sqrt (∫ x, (f x)⁻¹ ∂μ) :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hSquared :=
    (sq_le_sq₀ hMassNonneg hRootsProductNonneg).2 hHolderSqrt
  rw [mul_pow, Real.sq_sqrt hIntegralNonneg, Real.sq_sqrt hIntegralInvNonneg] at hSquared
  exact hSquared

end MathLeanDirichletHeatKernelBounds.Internal.Interior
