/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.FractionalPoincare
public import Mathlib.MeasureTheory.Measure.WithDensity

/-! A weighted finite-measure variance is controlled by a pair energy whose
kernel has an almost-everywhere lower bound away from the diagonal. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open MeasureTheory Filter
open scoped ENNReal

theorem weighted_variance_kernel_energy
    {α : Type*} [MeasurableSpace α] (nu : Measure α) [IsFiniteMeasure nu]
    (w : α → ℝ) (hw : Measurable w) (hw_nonneg : ∀ x, 0 ≤ w x)
    (hw_le_one : ∀ x, w x ≤ 1)
    (v : α → ℝ) (hv_meas : Measurable v)
    (hv : MemLp v 2 (nu.withDensity fun x => ENNReal.ofReal (w x)))
    (kappa : ℝ) (hkappa : 0 ≤ kappa) (k : α → α → ℝ≥0∞)
    (hk : ∀ᵐ z ∂(nu.prod nu),
      z.1 ≠ z.2 → ENNReal.ofReal kappa ≤ k z.1 z.2) :
    ENNReal.ofReal
        (2 * kappa * (nu.withDensity fun x => ENNReal.ofReal (w x)).real Set.univ *
          (∫ x, (v x - ⨍ y, v y ∂(nu.withDensity fun y => ENNReal.ofReal (w y))) ^ 2
            ∂(nu.withDensity fun y => ENNReal.ofReal (w y)))) ≤
      ∫⁻ z : α × α,
        ENNReal.ofReal (min (w z.1) (w z.2) * (v z.1 - v z.2) ^ 2) * k z.1 z.2
        ∂(nu.prod nu) := by
  let ρ : α → ℝ≥0∞ := fun x => ENNReal.ofReal (w x)
  let μ : Measure α := nu.withDensity ρ
  let pairSq : α × α → ℝ := fun z => (v z.1 - v z.2) ^ 2
  have hρ_meas : Measurable ρ := by
    dsimp [ρ]
    exact ENNReal.measurable_ofReal.comp hw
  have hρ_le_one : ∀ x, ρ x ≤ 1 := by
    intro x
    dsimp [ρ]
    simpa using ENNReal.ofReal_le_ofReal (hw_le_one x)
  have hμ_le : μ ≤ nu := by
    change nu.withDensity ρ ≤ nu
    calc
      nu.withDensity ρ ≤ nu.withDensity 1 :=
        withDensity_mono (Eventually.of_forall hρ_le_one)
      _ = nu := withDensity_one
  have : IsFiniteMeasure μ := isFiniteMeasure_of_le nu hμ_le
  have hvμ : MemLp v 2 μ := by
    simpa [μ, ρ] using hv
  have hdiff_meas : Measurable (fun z : α × α => v z.1 - v z.2) :=
    (hv_meas.comp measurable_fst).sub (hv_meas.comp measurable_snd)
  have hpairSq_meas : Measurable pairSq := by
    dsimp [pairSq]
    exact hdiff_meas.pow_const 2
  have hpairSq_ennreal_meas :
      Measurable (fun z : α × α => ENNReal.ofReal (pairSq z)) :=
    hpairSq_meas.ennreal_ofReal
  have hpairLp : MemLp (fun z : α × α => v z.1 - v z.2) 2 (μ.prod μ) :=
    (hvμ.comp_fst μ).sub (hvμ.comp_snd μ)
  have hpairSq_integrable : Integrable pairSq (μ.prod μ) := by
    simpa only [pairSq] using hpairLp.integrable_sq
  have hpairSq_nonneg : 0 ≤ᵐ[μ.prod μ] pairSq :=
    Eventually.of_forall fun z => sq_nonneg (v z.1 - v z.2)
  have hvariance :
      (∫ z : α × α, pairSq z ∂μ.prod μ) =
        2 * μ.real Set.univ *
          (∫ x, (v x - ⨍ y, v y ∂μ) ^ 2 ∂μ) := by
    simpa only [pairSq] using finite_measure_variance_identity μ v hvμ
  have hvariance_ennreal :
      ENNReal.ofReal
          (2 * μ.real Set.univ *
            (∫ x, (v x - ⨍ y, v y ∂μ) ^ 2 ∂μ)) =
        ∫⁻ z : α × α, ENNReal.ofReal (pairSq z) ∂μ.prod μ := by
    calc
      _ = ENNReal.ofReal (∫ z : α × α, pairSq z ∂μ.prod μ) :=
        congrArg ENNReal.ofReal hvariance.symm
      _ = _ := ofReal_integral_eq_lintegral_ofReal hpairSq_integrable hpairSq_nonneg
  have hρ_pair_meas :
      Measurable (fun z : α × α => ρ z.1 * ρ z.2) :=
    (hρ_meas.comp measurable_fst).mul (hρ_meas.comp measurable_snd)
  have hproduct_density :
      μ.prod μ = (nu.prod nu).withDensity (fun z : α × α => ρ z.1 * ρ z.2) := by
    dsimp [μ]
    exact prod_withDensity hρ_meas hρ_meas
  have hscaled_meas :
      Measurable (fun z : α × α => ENNReal.ofReal kappa * ENNReal.ofReal (pairSq z)) :=
    measurable_const.mul hpairSq_ennreal_meas
  have hchange_density :
      (∫⁻ z : α × α,
        ENNReal.ofReal kappa * ENNReal.ofReal (pairSq z) ∂μ.prod μ) =
      ∫⁻ z : α × α,
        ρ z.1 * ρ z.2 *
          (ENNReal.ofReal kappa * ENNReal.ofReal (pairSq z)) ∂(nu.prod nu) := by
    rw [hproduct_density]
    exact lintegral_withDensity_eq_lintegral_mul (nu.prod nu) hρ_pair_meas hscaled_meas
  have hρ_pair (x y : α) :
      ρ x * ρ y = ENNReal.ofReal (w x * w y) := by
    dsimp [ρ]
    rw [← ENNReal.ofReal_mul (hw_nonneg x)]
  have hρ_pair_sq (x y : α) :
      ρ x * ρ y * ENNReal.ofReal (pairSq (x, y)) =
        ENNReal.ofReal (w x * w y * pairSq (x, y)) := by
    calc
      ρ x * ρ y * ENNReal.ofReal (pairSq (x, y)) =
          ENNReal.ofReal (w x * w y) * ENNReal.ofReal (pairSq (x, y)) := by
            rw [hρ_pair]
      _ = ENNReal.ofReal (w x * w y * pairSq (x, y)) :=
        (ENNReal.ofReal_mul (mul_nonneg (hw_nonneg x) (hw_nonneg y))).symm
  have hmin_weight (x y : α) :
      ENNReal.ofReal (w x * w y * pairSq (x, y)) ≤
        ENNReal.ofReal (min (w x) (w y) * pairSq (x, y)) := by
    apply ENNReal.ofReal_le_ofReal
    have hxy : w x * w y ≤ min (w x) (w y) := by
      refine le_min ?_ ?_
      · calc
          w x * w y ≤ w x * 1 := mul_le_mul_of_nonneg_left (hw_le_one y) (hw_nonneg x)
          _ = w x := mul_one _
      · calc
          w x * w y ≤ 1 * w y := mul_le_mul_of_nonneg_right (hw_le_one x) (hw_nonneg y)
          _ = w y := one_mul _
    exact mul_le_mul_of_nonneg_right hxy (sq_nonneg (v x - v y))
  have hkernel_pointwise : ∀ᵐ z ∂(nu.prod nu),
      ρ z.1 * ρ z.2 *
          (ENNReal.ofReal kappa * ENNReal.ofReal (pairSq z)) ≤
        ENNReal.ofReal (min (w z.1) (w z.2) * pairSq z) * k z.1 z.2 := by
    filter_upwards [hk] with z hkz
    rcases z with ⟨x, y⟩
    by_cases hxy : x = y
    · subst y
      simp [pairSq]
    · calc
        ρ x * ρ y * (ENNReal.ofReal kappa * ENNReal.ofReal (pairSq (x, y))) =
            (ρ x * ρ y * ENNReal.ofReal (pairSq (x, y))) * ENNReal.ofReal kappa := by
              ac_rfl
        _ = ENNReal.ofReal (w x * w y * pairSq (x, y)) * ENNReal.ofReal kappa := by
              rw [hρ_pair_sq]
        _ ≤ ENNReal.ofReal (min (w x) (w y) * pairSq (x, y)) * k x y :=
              mul_le_mul' (hmin_weight x y) (hkz hxy)
  have hcoefficient :
      ENNReal.ofReal
          (2 * kappa * μ.real Set.univ *
            (∫ x, (v x - ⨍ y, v y ∂μ) ^ 2 ∂μ)) =
        ∫⁻ z : α × α,
          ENNReal.ofReal kappa * ENNReal.ofReal (pairSq z) ∂μ.prod μ := by
    calc
      _ = ENNReal.ofReal kappa *
          ENNReal.ofReal
            (2 * μ.real Set.univ * (∫ x, (v x - ⨍ y, v y ∂μ) ^ 2 ∂μ)) := by
              rw [show 2 * kappa * μ.real Set.univ *
                    (∫ x, (v x - ⨍ y, v y ∂μ) ^ 2 ∂μ) =
                  kappa * (2 * μ.real Set.univ *
                    (∫ x, (v x - ⨍ y, v y ∂μ) ^ 2 ∂μ)) by ring,
                ENNReal.ofReal_mul hkappa]
      _ = ENNReal.ofReal kappa *
          (∫⁻ z : α × α, ENNReal.ofReal (pairSq z) ∂μ.prod μ) := by
              rw [hvariance_ennreal]
      _ = _ := by
              rw [← lintegral_const_mul (ENNReal.ofReal kappa) hpairSq_ennreal_meas]
  change ENNReal.ofReal
      (2 * kappa * μ.real Set.univ *
        (∫ x, (v x - ⨍ y, v y ∂μ) ^ 2 ∂μ)) ≤
      ∫⁻ z : α × α,
        ENNReal.ofReal (min (w z.1) (w z.2) * pairSq z) * k z.1 z.2 ∂(nu.prod nu)
  rw [hcoefficient, hchange_density]
  exact lintegral_mono_ae hkernel_pointwise

end MathLeanDirichletHeatKernelBounds.Internal
