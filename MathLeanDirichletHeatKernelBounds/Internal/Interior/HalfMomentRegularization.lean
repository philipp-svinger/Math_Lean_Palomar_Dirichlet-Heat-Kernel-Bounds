/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic

/-! Generic finite-measure half-moment identity and epsilon removal.  These are
analytic facts from actual `L²` data and almost-everywhere nonnegativity.  They
do not assert any PDE estimate or Harnack conclusion.
-/

public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open MeasureTheory Filter
open scoped ENNReal Topology

/-- The actual half exponent norm is the square of the actual positive
half-moment.  The theorem also returns integrability of that half-power, so
the real integral is finite.  Finite measure and actual `L²` membership derive
the half-exponent membership used in the norm formula. -/
theorem actual_half_power_eLpNorm_eq_square_integral
    {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {v : α → ℝ} (hv : MemLp v 2 μ)
    (hv_nonneg : ∀ᵐ x ∂μ, 0 ≤ v x) :
    Integrable (fun x => (v x) ^ (1 / 2 : ℝ)) μ ∧
      eLpNorm v (ENNReal.ofReal (1 / 2 : ℝ)) μ =
        ENNReal.ofReal ((∫ x, (v x) ^ (1 / 2 : ℝ) ∂μ) ^ 2) := by
  let q : ℝ≥0∞ := ENNReal.ofReal (1 / 2 : ℝ)
  have hq_zero : q ≠ 0 := by norm_num [q]
  have hq_top : q ≠ ∞ := by norm_num [q]
  have hq_real : q.toReal = (1 / 2 : ℝ) := by norm_num [q]
  have hq_le_two : q ≤ (2 : ℝ≥0∞) := by norm_num [q]
  have hvq : MemLp v q μ := hv.mono_exponent hq_le_two
  have hnorm_power_integrable :
      Integrable (fun x => ‖v x‖ ^ q.toReal) μ :=
    hvq.integrable_norm_rpow hq_zero hq_top
  have hpower_ae :
      (fun x => ‖v x‖ ^ q.toReal) =ᵐ[μ]
        (fun x => (v x) ^ (1 / 2 : ℝ)) := by
    filter_upwards [hv_nonneg] with x hx
    rw [hq_real, Real.norm_eq_abs, abs_of_nonneg hx]
  have hpower_integrable :
      Integrable (fun x => (v x) ^ (1 / 2 : ℝ)) μ :=
    hnorm_power_integrable.congr hpower_ae
  have hhalf_inv : (1 / 2 : ℝ)⁻¹ = 2 := by norm_num
  refine ⟨hpower_integrable, ?_⟩
  calc
    eLpNorm v q μ =
        ENNReal.ofReal
          ((∫ x, ‖v x‖ ^ q.toReal ∂μ) ^ q.toReal⁻¹) :=
      MemLp.eLpNorm_eq_integral_rpow_norm hq_zero hq_top hvq
    _ = ENNReal.ofReal
          ((∫ x, (v x) ^ (1 / 2 : ℝ) ∂μ) ^ 2) := by
      rw [integral_congr_ae hpower_ae, hq_real, hhalf_inv, Real.rpow_two]

/-- Epsilon-regularized actual half-moment masses converge to the actual
half-moment mass.  The proof derives the finite `L¹` majorant `1 + |v|`, all
measurability and integrability facts, and applies dominated convergence.
The first conjunct records the finiteness of the limiting half-moment. -/
theorem actual_half_power_regularization_tendsto
    {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {v : α → ℝ} (hv : MemLp v 2 μ)
    (hv_nonneg : ∀ᵐ x ∂μ, 0 ≤ v x) :
    Integrable (fun x => (v x) ^ (1 / 2 : ℝ)) μ ∧
      Tendsto
        (fun n : ℕ => ∫ x, (v x + (1 / 2 : ℝ) ^ n) ^ (1 / 2 : ℝ) ∂μ)
        atTop
        (𝓝 (∫ x, (v x) ^ (1 / 2 : ℝ) ∂μ)) := by
  let ε : ℕ → ℝ := fun n => (1 / 2 : ℝ) ^ n
  let G : ℕ → α → ℝ := fun n x => Real.sqrt (v x + ε n)
  let root : α → ℝ := fun x => Real.sqrt (v x)
  let bound : α → ℝ := fun x => 1 + |v x|
  have hv_one : Integrable v μ :=
    memLp_one_iff_integrable.mp
      (hv.mono_exponent (by norm_num : (1 : ℝ≥0∞) ≤ (2 : ℝ≥0∞)))
  have hbound_integrable : Integrable bound μ := by
    dsimp only [bound]
    simpa only [Real.norm_eq_abs, Pi.add_def] using
      (integrable_const (1 : ℝ)).add hv_one.norm
  have hε_nonneg (n : ℕ) : 0 ≤ ε n := by
    dsimp only [ε]
    exact pow_nonneg (by norm_num) n
  have hε_le_one (n : ℕ) : ε n ≤ 1 := by
    dsimp only [ε]
    exact pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) ≤ 1)
  have hε_tendsto : Tendsto ε atTop (𝓝 0) := by
    dsimp only [ε]
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hG_meas (n : ℕ) : AEStronglyMeasurable (G n) μ := by
    apply Real.continuous_sqrt.comp_aestronglyMeasurable
    exact hv.aestronglyMeasurable.add aestronglyMeasurable_const
  have hroot_meas : AEStronglyMeasurable root μ := by
    apply Real.continuous_sqrt.comp_aestronglyMeasurable
    exact hv.aestronglyMeasurable
  have hG_bound (n : ℕ) : ∀ᵐ x ∂μ, ‖G n x‖ ≤ bound x := by
    filter_upwards [hv_nonneg] with x hx
    have hsum_nonneg : 0 ≤ v x + ε n := add_nonneg hx (hε_nonneg n)
    have hsq : (Real.sqrt (v x + ε n)) ^ 2 = v x + ε n :=
      Real.sq_sqrt hsum_nonneg
    have hs_nonneg : 0 ≤ Real.sqrt (v x + ε n) := Real.sqrt_nonneg _
    have hroot_le : Real.sqrt (v x + ε n) ≤ 1 + v x := by
      nlinarith [hsq, sq_nonneg (v x), hε_le_one n]
    calc
      ‖G n x‖ = Real.sqrt (v x + ε n) := by simp [G]
      _ ≤ 1 + v x := hroot_le
      _ = 1 + |v x| := by rw [abs_of_nonneg hx]
      _ = bound x := rfl
  have hroot_bound : ∀ᵐ x ∂μ, ‖root x‖ ≤ bound x := by
    filter_upwards [hv_nonneg] with x hx
    have hsq : (Real.sqrt (v x)) ^ 2 = v x := Real.sq_sqrt hx
    have hs_nonneg : 0 ≤ Real.sqrt (v x) := Real.sqrt_nonneg _
    have hroot_le : Real.sqrt (v x) ≤ 1 + v x := by
      nlinarith [hsq, sq_nonneg (v x)]
    calc
      ‖root x‖ = Real.sqrt (v x) := by simp [root]
      _ ≤ 1 + v x := hroot_le
      _ = 1 + |v x| := by rw [abs_of_nonneg hx]
      _ = bound x := rfl
  have hG_integrable (n : ℕ) : Integrable (G n) μ :=
    hbound_integrable.mono' (hG_meas n) (hG_bound n)
  have hroot_integrable : Integrable root μ :=
    hbound_integrable.mono' hroot_meas hroot_bound
  have hroot_rpow_integrable :
      Integrable (fun x => (v x) ^ (1 / 2 : ℝ)) μ :=
    hroot_integrable.congr <| Filter.Eventually.of_forall fun x =>
      Real.sqrt_eq_rpow (v x)
  have hpointwise :
      ∀ᵐ x ∂μ, Tendsto (fun n => G n x) atTop (𝓝 (root x)) := by
    filter_upwards [] with x
    have harg : Tendsto (fun n => v x + ε n) atTop (𝓝 (v x)) :=
      by simpa only [add_zero] using (tendsto_const_nhds (x := v x)).add hε_tendsto
    exact Real.continuous_sqrt.continuousAt.tendsto.comp harg
  have hlimit := tendsto_integral_of_dominated_convergence bound
    (fun n => (hG_integrable n).aestronglyMeasurable) hbound_integrable
    hG_bound hpointwise
  have hlimit_rpow :
      Tendsto
        (fun n : ℕ => ∫ x, (v x + ε n) ^ (1 / 2 : ℝ) ∂μ)
        atTop
        (𝓝 (∫ x, (v x) ^ (1 / 2 : ℝ) ∂μ)) := by
    simpa only [G, root, ε, Real.sqrt_eq_rpow] using hlimit
  exact ⟨hroot_rpow_integrable, hlimit_rpow⟩

end MathLeanDirichletHeatKernelBounds.Internal.Interior
