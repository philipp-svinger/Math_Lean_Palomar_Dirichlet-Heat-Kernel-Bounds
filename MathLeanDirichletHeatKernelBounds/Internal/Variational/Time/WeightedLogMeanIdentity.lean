/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.WeightedLogIntegrability
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.ClippedLogPotentialL2
import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The actual logarithmic mean identity for an arbitrary finite base measure.
The density is the literal cutoff square, including its zero set. -/

public section

open MeasureTheory
open scoped ENNReal

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

theorem weighted_log_mean_identity
    {α : Type*} [MeasurableSpace α] {ν : Measure α} [IsFiniteMeasure ν]
    {τ : α → ℝ} (hτ_meas : Measurable τ)
    (hτ_nonneg : ∀ x, 0 ≤ τ x) (hτ_le_one : ∀ x, τ x ≤ 1)
    (u : Lp ℝ 2 ν) (hu_nonneg : ∀ᵐ x ∂ν, 0 ≤ u x)
    {ε : ℝ} (hε : 0 < ε) :
    let μ : Measure α := ν.withDensity fun x => ENNReal.ofReal ((τ x) ^ 2)
    let m : ℝ := μ.real Set.univ
    ∃ _hμ_finite : IsFiniteMeasure μ,
      MemLp (fun x => Real.log ((u x + ε) / τ x)) 2 μ ∧
      Integrable (fun x => Real.log (τ x)) μ ∧
      (⨍ x, -Real.log ((u x + ε) / τ x) ∂μ) =
        (-weightedClippedLogPotential ε (fun x => (τ x) ^ 2) u +
          ∫ x, Real.log (τ x) ∂μ - m * Real.log ε) / m := by
  classical
  let d : α → ℝ≥0∞ := fun x => ENNReal.ofReal ((τ x) ^ 2)
  let μ : Measure α := ν.withDensity d
  let m : ℝ := μ.real Set.univ
  let w : α → ℝ := fun x => (τ x) ^ 2
  have hw_meas : Measurable w := hτ_meas.pow_const 2
  have hw01 : ∀ x, 0 ≤ w x ∧ w x ≤ 1 := by
    intro x
    dsimp [w]
    constructor
    · exact sq_nonneg _
    · calc
        (τ x) ^ 2 = τ x * τ x := by ring
        _ ≤ 1 * τ x := mul_le_mul_of_nonneg_right (hτ_le_one x) (hτ_nonneg x)
        _ = τ x := by ring
        _ ≤ 1 := hτ_le_one x
  have hd_meas : Measurable d := by
    dsimp [d]
    exact ENNReal.measurable_ofReal.comp (hτ_meas.pow_const 2)
  have hd_finite : ∀ᵐ x ∂ν, d x < ∞ := by
    filter_upwards [] with x
    exact ENNReal.ofReal_lt_top
  have hd_le : d ≤ᵐ[ν] fun _ => (1 : ℝ≥0∞) := by
    filter_upwards [] with x
    dsimp [d]
    calc
      ENNReal.ofReal ((τ x) ^ 2) ≤ ENNReal.ofReal 1 :=
        ENNReal.ofReal_le_ofReal (hw01 x).2
      _ = 1 := ENNReal.ofReal_one
  have hμ_le : μ ≤ ν := by
    change ν.withDensity d ≤ ν
    calc
      ν.withDensity d ≤ ν.withDensity (fun _ => (1 : ℝ≥0∞)) :=
        withDensity_mono hd_le
      _ = ν := withDensity_one
  have hμ_finite : IsFiniteMeasure μ := isFiniteMeasure_of_le ν hμ_le
  let : IsFiniteMeasure μ := hμ_finite
  have hu_nonneg_μ : ∀ᵐ x ∂μ, 0 ≤ u x :=
    hu_nonneg.filter_mono (ae_mono hμ_le)
  have hτ_ne_μ : ∀ᵐ x ∂μ, τ x ≠ 0 := by
    rw [ae_withDensity_iff hd_meas]
    filter_upwards [] with x
    intro hd_nonzero hτx
    apply hd_nonzero
    simp [d, hτx]
  let humeas : AEMeasurable (u : α → ℝ) ν := (Lp.aestronglyMeasurable u).aemeasurable
  let uModel : α → ℝ := max (humeas.mk u) (fun _ => 0)
  have huModel_meas : Measurable uModel := humeas.measurable_mk.max measurable_const
  have huModel_nonneg : ∀ x, 0 ≤ uModel x := fun x => le_max_right _ _
  have huModel_eq : uModel =ᵐ[ν] (u : α → ℝ) := by
    filter_upwards [humeas.ae_eq_mk, hu_nonneg] with x hx hux
    dsimp [uModel]
    rw [← hx]
    exact max_eq_left hux
  have huModel_mem : MemLp uModel 2 ν :=
    (memLp_congr_ae huModel_eq).2 (Lp.memLp u)
  have huModel_eq_μ : uModel =ᵐ[μ] (u : α → ℝ) :=
    huModel_eq.filter_mono (ae_mono hμ_le)
  have hlogModel : MemLp (fun x => Real.log ((uModel x + ε) / τ x)) 2 μ :=
    MathLeanDirichletHeatKernelBounds.Internal.memLp_log_div_weightedDensity
      huModel_meas huModel_nonneg huModel_mem hτ_meas hτ_nonneg hτ_le_one hε
  have hlogModel_eq :
      (fun x => Real.log ((uModel x + ε) / τ x)) =ᵐ[μ]
        (fun x => Real.log ((u x + ε) / τ x)) := by
    filter_upwards [huModel_eq_μ] with x hx
    simp only [hx]
  have hlog : MemLp (fun x => Real.log ((u x + ε) / τ x)) 2 μ :=
    (memLp_congr_ae hlogModel_eq).mp hlogModel
  have hzero_mem : MemLp (fun _ : α => (0 : ℝ)) 2 ν := memLp_const 0
  have hlogInvModel :
      MemLp (fun x => Real.log (((0 : ℝ) + 1) / τ x)) 2 μ :=
    MathLeanDirichletHeatKernelBounds.Internal.memLp_log_div_weightedDensity
      measurable_const (fun _ => le_rfl) hzero_mem hτ_meas hτ_nonneg hτ_le_one
      (by norm_num : (0 : ℝ) < 1)
  have hlogInv : MemLp (fun x => Real.log ((1 : ℝ) / τ x)) 2 μ := by
    simpa only [zero_add] using hlogInvModel
  have hlogInv_eq :
      (fun x => Real.log ((1 : ℝ) / τ x)) =ᵐ[μ]
        (fun x => -Real.log (τ x)) := by
    filter_upwards [] with x
    rw [one_div, Real.log_inv]
  have hlogτ_neg : MemLp (fun x => -Real.log (τ x)) 2 μ :=
    (memLp_congr_ae hlogInv_eq).mp hlogInv
  have hlogτ_mem : MemLp (fun x => Real.log (τ x)) 2 μ := by
    simpa only [Pi.neg_def, neg_neg] using hlogτ_neg.neg
  have hlogτ_integrable : Integrable (fun x => Real.log (τ x)) μ :=
    hlogτ_mem.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  let φ : α → ℝ := fun x => clippedLogPotential ε (u x)
  have hφ_weighted : Integrable (fun x => w x * φ x) ν := by
    exact weightedClippedLogPotential_integrable
      (w := w) (hw := hw_meas) (hw01 := hw01) (hε := hε) u
  have hφ_μ : Integrable φ μ := by
    change Integrable φ (ν.withDensity d)
    rw [integrable_withDensity_iff_integrable_smul' hd_meas hd_finite]
    have hcoeff :
        (fun x => (d x).toReal • φ x) = fun x => w x * φ x := by
      funext x
      simp only [d, w, φ, ENNReal.toReal_ofReal (sq_nonneg (τ x)), smul_eq_mul]
    rw [hcoeff]
    exact hφ_weighted
  have hφ_integral : (∫ x, φ x ∂μ) = weightedClippedLogPotential ε w u := by
    calc
      (∫ x, φ x ∂μ) = ∫ x, (d x).toReal • φ x ∂ν :=
        integral_withDensity_eq_integral_toReal_smul hd_meas hd_finite φ
      _ = ∫ x, w x * φ x ∂ν := by
        apply integral_congr_ae
        filter_upwards [] with x
        simp only [d, w, φ, ENNReal.toReal_ofReal (sq_nonneg (τ x)), smul_eq_mul]
      _ = weightedClippedLogPotential ε w u := rfl
  have hpoint :
      (fun x => -Real.log ((u x + ε) / τ x)) =ᵐ[μ]
        (fun x => -φ x + (Real.log (τ x) - Real.log ε)) := by
    filter_upwards [hu_nonneg_μ, hτ_ne_μ] with x hux hτx
    have hclip := clippedLogPotential_eq_log hε hux
    change -Real.log ((u x + ε) / τ x) =
      -clippedLogPotential ε (u x) + (Real.log (τ x) - Real.log ε)
    calc
      -Real.log ((u x + ε) / τ x) =
          -(Real.log (u x + ε) - Real.log (τ x)) := by
            rw [Real.log_div (ne_of_gt (add_pos_of_nonneg_of_pos hux hε)) hτx]
      _ = -Real.log (ε + u x) + Real.log (τ x) := by
            rw [add_comm (u x) ε]
            ring
      _ = -(Real.log (ε + u x) - Real.log ε) +
          (Real.log (τ x) - Real.log ε) := by ring
      _ = -clippedLogPotential ε (u x) +
          (Real.log (τ x) - Real.log ε) := by
            rw [← hclip]
  have hconst : Integrable (fun _ : α => Real.log ε) μ := integrable_const _
  have hnumerator :
      (∫ x, -Real.log ((u x + ε) / τ x) ∂μ) =
        -weightedClippedLogPotential ε w u +
          ∫ x, Real.log (τ x) ∂μ - m * Real.log ε := by
    calc
      _ = ∫ x, -φ x + (Real.log (τ x) - Real.log ε) ∂μ :=
        integral_congr_ae hpoint
      _ = _ := by
        have hsum := integral_add hφ_μ.neg (hlogτ_integrable.sub hconst)
        have hdiff := integral_sub hlogτ_integrable hconst
        simp only [Pi.neg_apply, Pi.sub_apply] at hsum hdiff
        rw [hsum, hdiff, integral_neg, hφ_integral, integral_const]
        simp only [smul_eq_mul]
        ring
  have hmean :
      (⨍ x, -Real.log ((u x + ε) / τ x) ∂μ) =
        (-weightedClippedLogPotential ε w u +
          ∫ x, Real.log (τ x) ∂μ - m * Real.log ε) / m := by
    rw [average_eq, smul_eq_mul, hnumerator, div_eq_mul_inv]
    dsimp [m]
    ring
  exact ⟨hμ_finite, hlog, hlogτ_integrable, hmean⟩

end MathLeanDirichletHeatKernelBounds.Internal.Variational
