/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Ring

/-!
# Pairing convergence from weighted L¹ convergence

For real-valued data, strong convergence in a weighted L¹ quantity controls the
error from varying tests that are dominated by the same weight. Pointwise
convergence of the tests supplies the bound for the limiting test, and the
fixed-data part passes through the Bochner dominated convergence theorem.
-/

@[expose] public section

open MeasureTheory Filter
open scoped Topology

namespace MathLeanDirichletHeatKernelBounds.Internal

/-- Pairings converge when the data converge in weighted L¹ and the tests
converge pointwise under a common weighted bound. The limit-test bound and all
pairing integrability conclusions are derived from the displayed hypotheses. -/
theorem integrable_pairings_and_tendsto_of_weightedL1
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {u : α → ℝ} {uSeq : ℕ → α → ℝ}
    {F : α → ℝ} {FSeq : ℕ → α → ℝ}
    {w : α → ℝ} {C : ℝ}
    (hC : 0 ≤ C) (hw : 0 ≤ᵐ[μ] w)
    (hU : AEStronglyMeasurable u μ)
    (hUSeq : ∀ n, AEStronglyMeasurable (uSeq n) μ)
    (hF : AEStronglyMeasurable F μ)
    (hFSeq : ∀ n, AEStronglyMeasurable (FSeq n) μ)
    (hWeightedU : Integrable (fun x => |u x| * w x) μ)
    (hWeightedDiff : ∀ n, Integrable (fun x => |uSeq n x - u x| * w x) μ)
    (hWeightedDiffTendsto :
      Tendsto (fun n => ∫ x, |uSeq n x - u x| * w x ∂μ) atTop (𝓝 0))
    (hFBounds : ∀ n, ∀ᵐ x ∂μ, |FSeq n x| ≤ C * w x)
    (hFLimit : ∀ᵐ x ∂μ,
      Tendsto (fun n => FSeq n x) atTop (𝓝 (F x))) :
    (∀ n, Integrable (fun x => uSeq n x * FSeq n x) μ) ∧
      Integrable (fun x => u x * F x) μ ∧
      Tendsto (fun n => ∫ x, uSeq n x * FSeq n x ∂μ) atTop
        (𝓝 (∫ x, u x * F x ∂μ)) := by
  have hFBoundsAll : ∀ᵐ x ∂μ, ∀ n, |FSeq n x| ≤ C * w x :=
    ae_all_iff.2 hFBounds
  have hFLimitBound : ∀ᵐ x ∂μ, |F x| ≤ C * w x := by
    filter_upwards [hFBoundsAll, hFLimit] with x hxBounds hxLimit
    have hxNormTendsto :
        Tendsto (fun n => ‖FSeq n x‖) atTop (𝓝 ‖F x‖) :=
      continuous_norm.continuousAt.tendsto.comp hxLimit
    have hxNormBound : ∀ n, ‖FSeq n x‖ ≤ C * w x := by
      intro n
      simpa only [Real.norm_eq_abs] using hxBounds n
    have hxLimitNormBound : ‖F x‖ ≤ C * w x :=
      le_of_tendsto' hxNormTendsto hxNormBound
    simpa only [Real.norm_eq_abs] using hxLimitNormBound
  have pairBound (v g : α → ℝ)
      (hbound : ∀ᵐ x ∂μ, |g x| ≤ C * w x) :
      ∀ᵐ x ∂μ, ‖v x * g x‖ ≤ C * (|v x| * w x) := by
    filter_upwards [hbound] with x hx
    rw [Real.norm_eq_abs, abs_mul]
    calc
      |v x| * |g x| ≤ |v x| * (C * w x) :=
        mul_le_mul_of_nonneg_left hx (abs_nonneg _)
      _ = C * (|v x| * w x) := by ring
  have pairIntegrable (v g : α → ℝ)
      (hv : AEStronglyMeasurable v μ)
      (hg : AEStronglyMeasurable g μ)
      (hvw : Integrable (fun x => |v x| * w x) μ)
      (hbound : ∀ᵐ x ∂μ, |g x| ≤ C * w x) :
      Integrable (fun x => v x * g x) μ := by
    exact (hvw.const_mul C).mono' (hv.mul hg) (pairBound v g hbound)
  have hUFixedPair (n : ℕ) : Integrable (fun x => u x * FSeq n x) μ :=
    pairIntegrable u (FSeq n) hU (hFSeq n) hWeightedU (hFBounds n)
  have hDiffPair (n : ℕ) :
      Integrable (fun x => (uSeq n x - u x) * FSeq n x) μ :=
    pairIntegrable (fun x => uSeq n x - u x) (FSeq n)
      ((hUSeq n).sub hU) (hFSeq n) (hWeightedDiff n) (hFBounds n)
  have hLimitPair : Integrable (fun x => u x * F x) μ :=
    pairIntegrable u F hU hF hWeightedU hFLimitBound
  have hFixedPairTendsto :
      Tendsto (fun n => ∫ x, u x * FSeq n x ∂μ) atTop
        (𝓝 (∫ x, u x * F x ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence
      (fun x => C * (|u x| * w x))
      (fun n => (hUFixedPair n).aestronglyMeasurable)
      (hWeightedU.const_mul C)
      (fun n => pairBound u (FSeq n) (hFBounds n))
    filter_upwards [hFLimit] with x hx
    exact (tendsto_const_nhds (x := u x)).mul hx
  have hDiffWeightNonneg (n : ℕ) :
      0 ≤ᵐ[μ] fun x => |uSeq n x - u x| * w x := by
    filter_upwards [hw] with x hx
    exact mul_nonneg (abs_nonneg _) hx
  have hScaledDiffNonneg (n : ℕ) :
      0 ≤ C * (∫ x, |uSeq n x - u x| * w x ∂μ) :=
    mul_nonneg hC (integral_nonneg_of_ae (hDiffWeightNonneg n))
  have scaledIntegral (g : α → ℝ) :
      (∫ x, C * g x ∂μ) = C * ∫ x, g x ∂μ := by
    simpa only [smul_eq_mul] using (integral_smul (μ := μ) C g)
  have hDiffPairBound (n : ℕ) :
      ‖∫ x, (uSeq n x - u x) * FSeq n x ∂μ‖ ≤
        |C * (∫ x, |uSeq n x - u x| * w x ∂μ)| := by
    calc
      ‖∫ x, (uSeq n x - u x) * FSeq n x ∂μ‖ ≤
          ∫ x, ‖(uSeq n x - u x) * FSeq n x‖ ∂μ :=
        norm_integral_le_integral_norm _
      _ ≤ ∫ x, C * (|uSeq n x - u x| * w x) ∂μ :=
        integral_mono_ae (hDiffPair n).norm
          ((hWeightedDiff n).const_mul C)
          (pairBound (fun x => uSeq n x - u x) (FSeq n) (hFBounds n))
      _ = C * (∫ x, |uSeq n x - u x| * w x ∂μ) := scaledIntegral _
      _ = |C * (∫ x, |uSeq n x - u x| * w x ∂μ)| :=
        (abs_of_nonneg (hScaledDiffNonneg n)).symm
  have hScaledDiffTendsto :
      Tendsto (fun n => C * (∫ x, |uSeq n x - u x| * w x ∂μ)) atTop
        (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_const_nhds (x := C)).mul hWeightedDiffTendsto
  have hDiffPairTendsto :
      Tendsto (fun n => ∫ x, (uSeq n x - u x) * FSeq n x ∂μ) atTop
        (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards
      [hScaledDiffTendsto.eventually (Iio_mem_nhds hε)] with n hn
    calc
      dist (∫ x, (uSeq n x - u x) * FSeq n x ∂μ) 0 =
          ‖∫ x, (uSeq n x - u x) * FSeq n x ∂μ‖ := by
        rw [dist_eq_norm]
        simp
      _ ≤ |C * (∫ x, |uSeq n x - u x| * w x ∂μ)| := hDiffPairBound n
      _ = C * (∫ x, |uSeq n x - u x| * w x ∂μ) :=
        abs_of_nonneg (hScaledDiffNonneg n)
      _ < ε := hn
  have hPairIntegrable (n : ℕ) :
      Integrable (fun x => uSeq n x * FSeq n x) μ :=
    ((hDiffPair n).add (hUFixedPair n)).congr
      (Filter.Eventually.of_forall fun x => by simp only [Pi.add_apply]; ring)
  have hPairIntegral (n : ℕ) :
      (∫ x, uSeq n x * FSeq n x ∂μ) =
        (∫ x, (uSeq n x - u x) * FSeq n x ∂μ) +
          (∫ x, u x * FSeq n x ∂μ) := by
    rw [← integral_add (hDiffPair n) (hUFixedPair n)]
    apply integral_congr_ae
    filter_upwards [] with x
    ring
  have hSumTendsto :
      Tendsto
        (fun n => (∫ x, (uSeq n x - u x) * FSeq n x ∂μ) +
          (∫ x, u x * FSeq n x ∂μ))
        atTop (𝓝 (∫ x, u x * F x ∂μ)) := by
    simpa only [zero_add] using hDiffPairTendsto.add hFixedPairTendsto
  have hPairIntegralFunction :
      (fun n => ∫ x, uSeq n x * FSeq n x ∂μ) =
        (fun n => (∫ x, (uSeq n x - u x) * FSeq n x ∂μ) +
          (∫ x, u x * FSeq n x ∂μ)) := by
    funext n
    exact hPairIntegral n
  refine ⟨hPairIntegrable, hLimitPair, ?_⟩
  rw [hPairIntegralFunction]
  exact hSumTendsto

end MathLeanDirichletHeatKernelBounds.Internal
