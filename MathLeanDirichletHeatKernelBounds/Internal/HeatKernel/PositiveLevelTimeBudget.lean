/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.LevelBalanceAveragedStart
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.PositivePartPotential
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.EnergyTruncation

/-! Time integration of the positive-level cutoff estimate. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

open Filter MeasureTheory Metric Set Variational
open scoped ENNReal

/-- The exact level potential is controlled on the later interval by the
spatially localized quadratic and linear masses on the larger interval.
The coercivity estimate and the closed energy identity use the same form. -/
theorem positive_level_time_budget
    {d : ℕ} {s a c b : ℝ} (hac : a < c) (hcb : c ≤ b)
    (x₀ : Space d) (R : ℝ) (E : Set (Space d)) (hEN : E ⊆ ball x₀ R)
    (u : SpaceTime d → ℝ) (k : ℝ) (hk : 0 ≤ k)
    (hU : MemLp u 2 (volume.restrict (Ioo a b ×ˢ ball x₀ R)))
    (ξ : Space d → ℝ) (hξ : ∀ x, ξ x ∈ Icc (0 : ℝ) 1)
    (H : ℝ → Lp ℝ 2 (volume.restrict E)) (hH : ContinuousOn H (Icc a b))
    (hHRep : ∀ᵐ t ∂volume.restrict (Ioo a b),
      (positivePartL2 (H t) : Space d → ℝ) =ᵐ[volume.restrict E]
        fun x => ξ x * levelPositivePart k (u (t, x)))
    (F : ℝ → ℝ) (hF : Integrable F (volume.restrict (Ioo a b)))
    {lower : ℝ} (hlower : 0 < lower) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) :
    let I := Ioo a b
    let N := ball x₀ R
    let w : SpaceTime d → ℝ := fun z => levelPositivePart k (u z)
    let energy (t : ℝ) := (fractionalEnergy s univ univ (fun x => ξ x * w (t, x))).toReal
    AEMeasurable energy (volume.restrict I) →
    (∀ᵐ t ∂volume.restrict I, lower * energy t ≤
      F t + A * (∫ x in N, w (t, x) ^ 2) + B * ∫ x in N, w (t, x)) →
    (∀ r t, a ≤ r → r ≤ t → t ≤ b →
      positivePartPotential (H t) - positivePartPotential (H r) + (∫ z in r..t, F z) = 0) →
    Integrable energy (volume.restrict I) ∧
    ∀ t ∈ Icc c b, positivePartPotential (H t) + lower * (∫ z in Ioo c t, energy z) ≤
      (1 / (2 * (c - a)) + A) * (∫ z in I ×ˢ N, w z ^ 2) +
        B * ∫ z in I ×ˢ N, w z := by
  intro I N w energy hEM hPoint hBalance
  let μ := (volume : Measure ℝ).restrict I
  let ν := (volume : Measure (Space d)).restrict N
  let mass (t : ℝ) := ∫ x, w (t, x) ^ 2 ∂ν
  let lin (t : ℝ) := ∫ x, w (t, x) ∂ν
  let err (t : ℝ) := A * mass t + B * lin t
  let W (t : ℝ) := positivePartPotential (H t)
  have hwLp : MemLp w 2 (μ.prod ν) := by
    dsimp only [μ, ν]
    rw [← spacetime_restrict_eq_prod]
    apply MemLp.of_le_mul (c := 1) hU
      ((levelPositivePart_lipschitz k).continuous.comp_aestronglyMeasurable hU.aestronglyMeasurable)
    exact ae_of_all _ fun z => by
      rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul]
      change |max (u z - k) 0| ≤ |u z|
      rw [abs_of_nonneg (le_max_right _ _)]
      exact max_le ((sub_le_self _ hk).trans (le_abs_self _)) (abs_nonneg _)
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have hW2 : Integrable (fun z => w z ^ 2) (μ.prod ν) := by
    simpa only [Real.norm_eq_abs, sq_abs] using hwLp.integrable_sq
  have hW1 : Integrable w (μ.prod ν) := hwLp.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hMass : Integrable mass μ := hW2.integral_prod_left
  have hLin : Integrable lin μ := hW1.integral_prod_left
  have hErr : Integrable err μ := (hMass.const_mul A).add (hLin.const_mul B)
  have hw0 (z : SpaceTime d) : 0 ≤ w z := le_max_right _ _
  have hMass0 (t : ℝ) : 0 ≤ mass t := integral_nonneg fun _ => sq_nonneg _
  have hLin0 (t : ℝ) : 0 ≤ lin t := integral_nonneg fun x => hw0 (t, x)
  have hErr0 (t : ℝ) : 0 ≤ err t :=
    add_nonneg (mul_nonneg hA (hMass0 t)) (mul_nonneg hB (hLin0 t))
  have hE0 (t : ℝ) : 0 ≤ energy t := ENNReal.toReal_nonneg
  have hIneq : ∀ᵐ t ∂μ, lower * energy t ≤ F t + err t := by
    filter_upwards [hPoint] with t ht
    change _ ≤ F t + A * mass t + B * lin t at ht
    simpa only [err, add_assoc] using ht
  have hE : Integrable energy μ := by
    apply ((hF.abs.add hErr).div_const lower).mono' hEM.aestronglyMeasurable
    filter_upwards [hIneq] with t ht
    rw [Real.norm_of_nonneg (hE0 t)]
    apply (le_div_iff₀ hlower).mpr
    exact ((mul_comm (energy t) lower).le.trans ht).trans
      (add_le_add (le_abs_self (F t)) le_rfl)
  have hWCont : ContinuousOn W (Icc a b) := by
    change ContinuousOn (fun t => (1 / 2 : ℝ) * ‖positivePartL2 (H t)‖ ^ 2) _
    exact continuousOn_const.mul
      ((positivePartL2_continuous.comp_continuousOn hH).norm.pow 2)
  have hPotMass : ∀ᵐ t ∂μ, W t ≤ (1 / 2 : ℝ) * mass t := by
    filter_upwards [hHRep, hW2.prod_right_ae] with t ht hwt
    have hrep :
        ‖positivePartL2 (H t)‖ ^ 2 =
          ∫ x in E, (ξ x * w (t, x)) ^ 2 := by
      rw [l2_norm_sq_eq_integral_sq]
      apply integral_congr_ae
      filter_upwards [ht] with x hx
      exact congrArg (fun z : ℝ => z ^ 2) hx
    have hSub : Integrable (fun x => w (t, x) ^ 2) (volume.restrict E) :=
      hwt.mono_measure (Measure.restrict_mono_set _ hEN)
    have hTest : Integrable (fun x => (ξ x * w (t, x)) ^ 2) (volume.restrict E) := by
      have hi := (Lp.memLp (positivePartL2 (H t))).integrable_sq
      apply hi.congr
      filter_upwards [ht] with x hx
      simpa only [Real.norm_eq_abs, sq_abs] using congrArg (fun z : ℝ => z ^ 2) hx
    have hI : (∫ x in E, (ξ x * w (t, x)) ^ 2) ≤ ∫ x in E, w (t, x) ^ 2 :=
      integral_mono hTest hSub fun x =>
        pow_le_pow_left₀ (mul_nonneg (hξ x).1 (hw0 (t, x)))
          (mul_le_of_le_one_left (hw0 (t, x)) (hξ x).2) 2
    have hJ : (∫ x in E, w (t, x) ^ 2) ≤ mass t :=
      integral_mono_measure (Measure.restrict_mono_set _ hEN)
        (ae_of_all _ fun _ => sq_nonneg _) hwt
    change (1 / 2 : ℝ) * ‖positivePartL2 (H t)‖ ^ 2 ≤ _
    rw [hrep]
    exact mul_le_mul_of_nonneg_left (hI.trans hJ) (by norm_num)
  have hPre : Ioo a c ⊆ I := Ioo_subset_Ioo le_rfl hcb
  have hAverage : (∫ t in Ioo a c, W t) ≤ (1 / 2 : ℝ) * ∫ t in I, mass t := by
    calc
      _ ≤ ∫ t in Ioo a c, (1 / 2 : ℝ) * mass t :=
        integral_mono_ae
          ((hWCont.integrableOn_compact isCompact_Icc).mono_set
            (hPre.trans Ioo_subset_Icc_self))
          ((hMass.const_mul (1 / 2)).mono_measure (Measure.restrict_mono_set _ hPre))
          (ae_restrict_of_ae_restrict_of_subset hPre hPotMass)
      _ = (1 / 2 : ℝ) * ∫ t in Ioo a c, mass t := integral_const_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (setIntegral_mono_set hMass (ae_of_all _ hMass0) hPre.eventuallySubset) (by norm_num)
  have hMassEq : (∫ t in I, mass t) = ∫ z in I ×ˢ N, w z ^ 2 := by
    rw [spacetime_restrict_eq_prod, integral_prod _ hW2]
  have hLinEq : (∫ t in I, lin t) = ∫ z in I ×ˢ N, w z := by
    rw [spacetime_restrict_eq_prod, integral_prod _ hW1]
  have hErrEq : (∫ t in I, err t) =
      A * (∫ z in I ×ˢ N, w z ^ 2) + B * ∫ z in I ×ˢ N, w z := by
    dsimp only [err]
    rw [integral_add (hMass.const_mul A) (hLin.const_mul B),
      integral_const_mul, integral_const_mul, hMassEq, hLinEq]
  refine ⟨hE, ?_⟩
  intro t ht
  have hEnergy := level_balance_late_interval_le hac hcb W F (fun z => lower * energy z) err
    hWCont hF (hE.const_mul lower) hErr
    (ae_of_all _ fun z => mul_nonneg hlower.le (hE0 z)) (ae_of_all _ hErr0)
    hIneq hBalance t ht
  rw [integral_const_mul, hErrEq] at hEnergy
  refine hEnergy.trans ?_
  rw [hMassEq] at hAverage
  calc
    _ ≤ ((1 / 2 : ℝ) * (∫ z in I ×ˢ N, w z ^ 2)) / (c - a) + _ :=
      add_le_add (div_le_div_of_nonneg_right hAverage (sub_pos.mpr hac).le) le_rfl
    _ = _ := by
      rw [show 1 / (2 * (c - a)) = (1 / 2 : ℝ) / (c - a) by
        field_simp [(sub_pos.mpr hac).ne']]
      ring

end MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

end
