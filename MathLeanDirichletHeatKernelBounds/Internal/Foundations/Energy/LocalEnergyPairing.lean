/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.EnergyForm
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.Tails
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! Pairing a local fractional energy with a supported test. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open MeasureTheory Set
open scoped ENNReal

variable {d : ℕ}

/-- Positive separation and boundedness compare the exterior kernel denominator with
the weight defining `L¹_{2s}`. The constant is fixed by the geometry. -/
theorem separated_exterior_weight_comparison (hd : 0 < d) (s : ℝ) (hs : 0 < s)
    (D U : Set (Space d)) (hD : Bornology.IsBounded D)
    (δ : ℝ) (hδ : 0 < δ)
    (hsep : ∀ x ∈ D, ∀ y ∈ Uᶜ, δ ≤ ‖x - y‖) :
    ∃ C : ℝ, 0 < C ∧
      ∀ x ∈ D, ∀ y ∈ Uᶜ,
        (1 + ‖y‖) ^ ((d : ℝ) + 2 * s) ≤
          C * ‖x - y‖ ^ ((d : ℝ) + 2 * s) := by
  obtain ⟨R, hR⟩ := hD.subset_ball (0 : Space d)
  let A : ℝ := 1 + max R 0
  let B : ℝ := 1 + A / δ
  refine ⟨B ^ ((d : ℝ) + 2 * s), ?_, ?_⟩
  · have hB : 0 < B := by dsimp [B, A]; positivity
    exact Real.rpow_pos_of_pos hB _
  intro x hx y hy
  have hxR : ‖x‖ ≤ max R 0 := by
    have hball := Metric.mem_ball.mp (hR hx)
    simpa only [dist_zero_right] using le_trans hball.le (le_max_left R 0)
  have htri : ‖y‖ ≤ ‖x - y‖ + ‖x‖ := by
    have h := norm_add_le (y - x) x
    simpa only [sub_add_cancel, norm_sub_rev y x] using h
  have hxy : δ ≤ ‖x - y‖ := hsep x hx y hy
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hdiv : A ≤ (A / δ) * ‖x - y‖ := by
    have h := mul_le_mul_of_nonneg_left hxy (div_nonneg hA hδ.le)
    nlinarith [div_mul_cancel₀ A hδ.ne']
  have hlin : 1 + ‖y‖ ≤ B * ‖x - y‖ := by
    dsimp [B, A] at *
    nlinarith
  have hp : 0 ≤ (d : ℝ) + 2 * s := by
    have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
    positivity
  have hr := Real.rpow_le_rpow (by positivity : 0 ≤ 1 + ‖y‖) hlin hp
  rw [Real.mul_rpow (by dsimp [B, A]; positivity) (norm_nonneg _)] at hr
  exact hr

/-- Uniform exterior tail bound at every point of a bounded, positively separated
test domain. This is the tail factor used by the far part of the pairing. -/
theorem separated_exterior_tail_le (hd : 0 < d) (s : ℝ) (hs : 0 < s)
    (D U : Set (Space d)) (hD : Bornology.IsBounded D)
    (hU : MeasurableSet U) (δ : ℝ) (hδ : 0 < δ)
    (hsep : ∀ x ∈ D, ∀ y ∈ Uᶜ, δ ≤ ‖x - y‖)
    : ∃ C : ℝ, 0 < C ∧ ∀ (v : Space d → ℝ), ∀ x ∈ D,
      (∫⁻ y in Uᶜ,
        ENNReal.ofReal (|v y| / ‖x - y‖ ^ ((d : ℝ) + 2 * s))) ≤
        ENNReal.ofReal C * weightedTailNorm s v := by
  obtain ⟨C, hC, hcomp⟩ :=
    separated_exterior_weight_comparison hd s hs D U hD δ hδ hsep
  refine ⟨C, hC, ?_⟩
  intro v x hx
  have hp : ∀ y ∈ Uᶜ,
      ENNReal.ofReal (|v y| / ‖x - y‖ ^ ((d : ℝ) + 2 * s)) ≤
        ENNReal.ofReal C *
          ENNReal.ofReal (|v y| / (1 + ‖y‖) ^ ((d : ℝ) + 2 * s)) := by
    intro y hy
    have hA : 0 < ‖x - y‖ ^ ((d : ℝ) + 2 * s) :=
      Real.rpow_pos_of_pos (lt_of_lt_of_le hδ (hsep x hx y hy)) _
    have hW : 0 < (1 + ‖y‖) ^ ((d : ℝ) + 2 * s) :=
      Real.rpow_pos_of_pos (by positivity) _
    have hpow := hcomp x hx y hy
    have hreal : |v y| / ‖x - y‖ ^ ((d : ℝ) + 2 * s) ≤
        C * (|v y| / (1 + ‖y‖) ^ ((d : ℝ) + 2 * s)) := by
      calc
        _ ≤ (C * |v y|) / (1 + ‖y‖) ^ ((d : ℝ) + 2 * s) := by
          apply (div_le_div_iff₀ hA hW).2
          nlinarith [mul_le_mul_of_nonneg_left hpow (abs_nonneg (v y))]
        _ = _ := by ring
    calc
      _ ≤ ENNReal.ofReal (C *
          (|v y| / (1 + ‖y‖) ^ ((d : ℝ) + 2 * s))) :=
        ENNReal.ofReal_le_ofReal hreal
      _ = _ := ENNReal.ofReal_mul hC.le
  calc
    _ ≤ ∫⁻ y in Uᶜ,
        ENNReal.ofReal C *
          ENNReal.ofReal (|v y| / (1 + ‖y‖) ^ ((d : ℝ) + 2 * s)) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem hU.compl] with y hy
      exact hp y hy
    _ = ENNReal.ofReal C *
        (∫⁻ y in Uᶜ,
          ENNReal.ofReal (|v y| / (1 + ‖y‖) ^ ((d : ℝ) + 2 * s))) := by
      rw [lintegral_const_mul' _ _ (ENNReal.ofReal_ne_top)]
    _ ≤ _ := by
      unfold weightedTailNorm
      apply mul_le_mul_of_nonneg_left _ bot_le
      simpa only [Measure.restrict_univ] using
        (lintegral_mono_set (Set.subset_univ Uᶜ) :
          (∫⁻ y in Uᶜ,
            ENNReal.ofReal (|v y| / (1 + ‖y‖) ^ ((d : ℝ) + 2 * s))) ≤
            ∫⁻ y in Set.univ,
              ENNReal.ofReal (|v y| / (1 + ‖y‖) ^ ((d : ℝ) + 2 * s)))

/-- Finite weighted tail supplies the exterior factor uniformly over the test domain. -/
theorem separated_exterior_tail_finite (hd : 0 < d) (s : ℝ) (hs : 0 < s)
    (D U : Set (Space d)) (hD : Bornology.IsBounded D)
    (hU : MeasurableSet U) (δ : ℝ) (hδ : 0 < δ)
    (hsep : ∀ x ∈ D, ∀ y ∈ Uᶜ, δ ≤ ‖x - y‖)
    (v : Space d → ℝ) (hfin : weightedTailNorm s v < ∞) :
    ∀ x ∈ D,
      (∫⁻ y in Uᶜ,
        ENNReal.ofReal (|v y| / ‖x - y‖ ^ ((d : ℝ) + 2 * s))) < ∞ := by
  obtain ⟨C, _, hbound⟩ := separated_exterior_tail_le hd s hs D U hD hU δ hδ hsep
  intro x hx
  exact lt_of_le_of_lt (hbound v x hx)
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin)

/-- Positive separation gives an integrable exterior kernel at each test point.
This controls the term involving the local value of the first input. -/
theorem separated_exterior_kernel_integrable (hd : 0 < d) (s : ℝ) (hs : 0 < s)
    (U : Set (Space d)) (δ : ℝ) (hδ : 0 < δ) (x : Space d)
    (hsep : ∀ y ∈ Uᶜ, δ ≤ ‖x - y‖) :
    IntegrableOn (fun y : Space d => 1 / ‖x - y‖ ^ ((d : ℝ) + 2 * s))
      Uᶜ volume := by
  have ha : -((d : ℝ) + 2 * s) < -(d : ℝ) := by linarith
  have hrad := integrableOn_norm_rpow_compl_ball hd ha x hδ
  have hsub : Uᶜ ⊆ (Metric.ball x δ)ᶜ := by
    intro y hy
    simp only [mem_compl_iff, Metric.mem_ball, not_lt, dist_eq_norm]
    simpa only [norm_sub_rev] using hsep y hy
  have h := hrad.mono_set hsub
  convert h using 1
  ext y
  rw [Real.rpow_neg (norm_nonneg _)]
  simp only [one_div, norm_sub_rev]

/-- The exterior kernel has a mass bound independent of the test point. -/
theorem separated_exterior_kernel_mass_le (hd : 0 < d) (s : ℝ) (hs : 0 < s)
    (D U : Set (Space d)) (δ : ℝ) (hδ : 0 < δ)
    (hsep : ∀ x ∈ D, ∀ y ∈ Uᶜ, δ ≤ ‖x - y‖) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ D,
      (∫ y in Uᶜ, ‖y - x‖ ^ (-((d : ℝ) + 2 * s))) ≤
        C * δ ^ (-2 * s) := by
  have ha : -((d : ℝ) + 2 * s) < -(d : ℝ) := by linarith
  obtain ⟨C, hC, hbound⟩ :=
    integral_norm_rpow_compl_ball_bound hd (a := -((d : ℝ) + 2 * s)) ha
  refine ⟨C, hC, ?_⟩
  intro x hx
  have hsub : Uᶜ ⊆ (Metric.ball x δ)ᶜ := by
    intro y hy
    simp only [mem_compl_iff, Metric.mem_ball, not_lt, dist_eq_norm]
    simpa only [norm_sub_rev] using hsep x hx y hy
  have hrad := (hbound x δ hδ).1
  have hmono := setIntegral_mono_set hrad
    (Filter.Eventually.of_forall (fun y => Real.rpow_nonneg (norm_nonneg _) _))
    (Filter.Eventually.of_forall hsub)
  have hexponent : (d : ℝ) + -((d : ℝ) + 2 * s) = -2 * s := by ring
  exact hmono.trans (by simpa only [hexponent] using (hbound x δ hδ).2)

/-- An a.e.-measurable exterior representative with finite weighted tail is
integrable against the separated singular kernel at every test point. -/
theorem separated_exterior_tail_integrable (hd : 0 < d) (s : ℝ) (hs : 0 < s)
    (D U : Set (Space d)) (hD : Bornology.IsBounded D)
    (hU : MeasurableSet U) (δ : ℝ) (hδ : 0 < δ)
    (hsep : ∀ x ∈ D, ∀ y ∈ Uᶜ, δ ≤ ‖x - y‖)
    (u : Space d → ℝ)
    (hu : AEMeasurable u ((volume : Measure (Space d)).restrict Uᶜ))
    (hutail : weightedTailNorm s u < ∞) :
    ∀ x ∈ D, IntegrableOn
      (fun y : Space d => |u y| / ‖x - y‖ ^ ((d : ℝ) + 2 * s)) Uᶜ volume := by
  intro x hx
  have hfin := separated_exterior_tail_finite hd s hs D U hD hU δ hδ hsep
    u hutail x hx
  have hmeas : AEStronglyMeasurable
      (fun y : Space d => |u y| / ‖x - y‖ ^ ((d : ℝ) + 2 * s))
      ((volume : Measure (Space d)).restrict Uᶜ) := by
    apply AEMeasurable.aestronglyMeasurable
    exact (continuous_abs.measurable.comp_aemeasurable hu).div
      ((by fun_prop : Measurable (fun y : Space d =>
        ‖x - y‖ ^ ((d : ℝ) + 2 * s))).aemeasurable)
  exact (lintegral_ofReal_ne_top_iff_integrable hmeas
    (Filter.Eventually.of_forall fun y =>
      div_nonneg (abs_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _))).mp hfin.ne

/-- The exterior tail estimate in ordinary real integral form. The constant
depends only on the bounded test region and its separation from the exterior. -/
theorem separated_exterior_tail_integral_le (hd : 0 < d) (s : ℝ) (hs : 0 < s)
    (D U : Set (Space d)) (hD : Bornology.IsBounded D)
    (hU : MeasurableSet U) (δ : ℝ) (hδ : 0 < δ)
    (hsep : ∀ x ∈ D, ∀ y ∈ Uᶜ, δ ≤ ‖x - y‖) :
    ∃ C : ℝ, 0 < C ∧ ∀ (u : Space d → ℝ)
      (_hu : AEMeasurable u ((volume : Measure (Space d)).restrict Uᶜ))
      (_hutail : weightedTailNorm s u < ∞), ∀ x ∈ D,
      (∫ y in Uᶜ, |u y| / ‖x - y‖ ^ ((d : ℝ) + 2 * s)) ≤
        C * (weightedTailNorm s u).toReal := by
  obtain ⟨C, hC, hlin⟩ := separated_exterior_tail_le
    hd s hs D U hD hU δ hδ hsep
  refine ⟨C, hC, ?_⟩
  intro u hu hutail x hx
  have hint := separated_exterior_tail_integrable hd s hs D U hD hU δ hδ
    hsep u hu hutail x hx
  have hnonneg : 0 ≤ᵐ[(volume : Measure (Space d)).restrict Uᶜ]
      (fun y : Space d => |u y| / ‖x - y‖ ^ ((d : ℝ) + 2 * s)) :=
    Filter.Eventually.of_forall fun y =>
      div_nonneg (abs_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _)
  have heq := ofReal_integral_eq_lintegral_ofReal hint hnonneg
  have hreal := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hutail.ne) (hlin u x hx)
  rw [← heq] at hreal
  simpa only [ENNReal.toReal_ofReal (integral_nonneg_of_ae hnonneg),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal hC.le] using hreal

/-- The local `L²` data supply both `L¹` factors used in the exterior pairing. -/
theorem localEnergy_test_localProducts_integrable (s : ℝ)
    (D U : Set (Space d)) (hD : Bornology.IsBounded D)
    (u w : Space d → ℝ) (hu : MemLocalEnergy s D U u) (hw : MemHs s w) :
    IntegrableOn w D volume ∧ IntegrableOn (fun x => u x * w x) D volume := by
  let : IsFiniteMeasure ((volume : Measure (Space d)).restrict D) :=
    (isFiniteMeasure_restrict).2 hD.measure_lt_top.ne
  have hwD : MemLp w 2 ((volume : Measure (Space d)).restrict D) :=
    hw.1.mono_measure Measure.restrict_le_self
  exact ⟨memLp_one_iff_integrable.mp
      (hwD.mono_exponent (by norm_num : (1 : ℝ≥0∞) ≤ 2)),
    hu.2.1.integrable_mul hwD⟩

/-- Local and exterior a.e. measurability give a global measurable representative,
without requiring global `Hˢ` membership. -/
theorem localEnergy_aemeasurable_global (s : ℝ) (D U : Set (Space d))
    (u : Space d → ℝ) (hu : MemLocalEnergy s D U u)
    (hext : AEMeasurable u ((volume : Measure (Space d)).restrict Uᶜ)) :
    AEMeasurable u (volume : Measure (Space d)) := by
  have h := (aemeasurable_union_iff).2 ⟨hu.1, hext⟩
  simpa only [Set.union_compl_self, Measure.restrict_univ] using h

/-- The exterior tail contribution is absolutely integrable on the ordered
cross region `D × Uᶜ`. -/
theorem separated_exterior_tail_product_integrable (hd : 0 < d) (s : ℝ) (hs : 0 < s)
    (D U : Set (Space d)) (hD : Bornology.IsBounded D)
    (hDmeas : MeasurableSet D) (hU : MeasurableSet U)
    (δ : ℝ) (hδ : 0 < δ)
    (hsep : ∀ x ∈ D, ∀ y ∈ Uᶜ, δ ≤ ‖x - y‖)
    (u w : Space d → ℝ)
    (hu : AEMeasurable u ((volume : Measure (Space d)).restrict Uᶜ))
    (hutail : weightedTailNorm s u < ∞)
    (hw : IntegrableOn w D volume) :
    IntegrableOn (fun z : Space d × Space d =>
      |w z.1| * (|u z.2| / ‖z.1 - z.2‖ ^ ((d : ℝ) + 2 * s)))
      (D ×ˢ Uᶜ) volume := by
  let μ : Measure (Space d) := (volume : Measure (Space d)).restrict D
  let ν : Measure (Space d) := (volume : Measure (Space d)).restrict Uᶜ
  let f : Space d × Space d → ℝ := fun z =>
    |w z.1| * (|u z.2| / ‖z.1 - z.2‖ ^ ((d : ℝ) + 2 * s))
  have hfmeas : AEStronglyMeasurable f (μ.prod ν) := by
    apply AEMeasurable.aestronglyMeasurable
    have hw' : AEMeasurable w μ := hw.aestronglyMeasurable.aemeasurable
    exact ((continuous_abs.measurable.comp_aemeasurable hw').comp_fst.mul
      ((continuous_abs.measurable.comp_aemeasurable hu).comp_snd.div
        ((by fun_prop : Measurable (fun z : Space d × Space d =>
          ‖z.1 - z.2‖ ^ ((d : ℝ) + 2 * s))).aemeasurable)))
  change Integrable f ((volume : Measure (Space d × Space d)).restrict (D ×ˢ Uᶜ))
  rw [space_pair_restrict_eq_prod]
  apply (integrable_prod_iff hfmeas).2
  constructor
  · filter_upwards [ae_restrict_mem hDmeas] with x hx
    have hint := separated_exterior_tail_integrable hd s hs D U hD hU δ hδ
      hsep u hu hutail x hx
    have h := hint.const_mul |w x|
    convert h using 1
  · obtain ⟨C, hC, hbound⟩ := separated_exterior_tail_integral_le
      hd s hs D U hD hU δ hδ hsep
    have hmajor : Integrable (fun x =>
        (C * (weightedTailNorm s u).toReal) * |w x|) μ :=
      hw.abs.const_mul _
    apply Integrable.mono hmajor hfmeas.norm.integral_prod_right'
    filter_upwards [ae_restrict_mem hDmeas] with x hx
    have hint := separated_exterior_tail_integrable hd s hs D U hD hU δ hδ
      hsep u hu hutail x hx
    have hnonneg : 0 ≤ᵐ[ν] (fun y : Space d =>
        |u y| / ‖x - y‖ ^ ((d : ℝ) + 2 * s)) :=
      Filter.Eventually.of_forall fun y =>
        div_nonneg (abs_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _)
    have hinner : 0 ≤ ∫ y, |u y| / ‖x - y‖ ^ ((d : ℝ) + 2 * s) ∂ν :=
      integral_nonneg_of_ae hnonneg
    change ‖∫ y, ‖f (x, y)‖ ∂ν‖ ≤ _
    have hfnonneg (y : Space d) : 0 ≤ f (x, y) := by
      exact mul_nonneg (abs_nonneg _) (div_nonneg (abs_nonneg _)
        (Real.rpow_nonneg (norm_nonneg _) _))
    simp only [Real.norm_eq_abs, abs_of_nonneg (hfnonneg _), f,
      integral_const_mul, abs_of_nonneg
        (mul_nonneg (abs_nonneg (w x)) hinner)]
    rw [abs_of_nonneg (mul_nonneg
      (mul_nonneg hC.le ENNReal.toReal_nonneg) (abs_nonneg (w x)))]
    have h := mul_le_mul_of_nonneg_left (hbound u hu hutail x hx) (abs_nonneg (w x))
    simpa only [mul_assoc, mul_left_comm, mul_comm] using h

/-- Fubini and the weighted-tail comparison bound the exterior value term
by the tail norm times the supported test's local `L¹` norm. -/
theorem separated_exterior_tail_product_integral_le (hd : 0 < d)
    (s : ℝ) (hs : 0 < s)
    (D U : Set (Space d)) (hD : Bornology.IsBounded D)
    (hDmeas : MeasurableSet D) (hU : MeasurableSet U)
    (δ : ℝ) (hδ : 0 < δ)
    (hsep : ∀ x ∈ D, ∀ y ∈ Uᶜ, δ ≤ ‖x - y‖) :
    ∃ C : ℝ, 0 < C ∧ ∀ (u w : Space d → ℝ)
      (_hu : AEMeasurable u ((volume : Measure (Space d)).restrict Uᶜ))
      (_hutail : weightedTailNorm s u < ∞)
      (_hw : IntegrableOn w D volume),
      (∫ z in D ×ˢ Uᶜ,
        |w z.1| * (|u z.2| / ‖z.1 - z.2‖ ^ ((d : ℝ) + 2 * s))) ≤
      C * (weightedTailNorm s u).toReal * (∫ x in D, |w x|) := by
  obtain ⟨C, hC, hbound⟩ := separated_exterior_tail_integral_le hd s hs
    D U hD hU δ hδ hsep
  refine ⟨C, hC, ?_⟩
  intro u w hu hutail hw
  let μ : Measure (Space d) := (volume : Measure (Space d)).restrict D
  let ν : Measure (Space d) := (volume : Measure (Space d)).restrict Uᶜ
  let f : Space d × Space d → ℝ := fun z =>
    |w z.1| * (|u z.2| / ‖z.1 - z.2‖ ^ ((d : ℝ) + 2 * s))
  have hprod := separated_exterior_tail_product_integrable hd s hs D U
    hD hDmeas hU δ hδ hsep u w hu hutail hw
  change Integrable f ((volume : Measure (Space d × Space d)).restrict (D ×ˢ Uᶜ)) at hprod
  rw [space_pair_restrict_eq_prod] at hprod
  have houter : Integrable (fun x => ∫ y, f (x, y) ∂ν) μ :=
    hprod.integral_prod_left
  have hmajor : Integrable (fun x =>
      (C * (weightedTailNorm s u).toReal) * |w x|) μ :=
    hw.abs.const_mul _
  have hmono : (∫ x, (∫ y, f (x, y) ∂ν) ∂μ) ≤
      ∫ x, (C * (weightedTailNorm s u).toReal) * |w x| ∂μ := by
    apply integral_mono_ae houter hmajor
    filter_upwards [ae_restrict_mem hDmeas] with x hx
    change (∫ y, |w x| * (|u y| / ‖x - y‖ ^ ((d : ℝ) + 2 * s)) ∂ν) ≤ _
    rw [integral_const_mul]
    have h := mul_le_mul_of_nonneg_left (hbound u hu hutail x hx) (abs_nonneg (w x))
    simpa only [mul_assoc, mul_left_comm, mul_comm] using h
  calc
    (∫ z in D ×ˢ Uᶜ, f z) = ∫ z, f z ∂μ.prod ν := by
      rw [space_pair_restrict_eq_prod]
    _ = ∫ x, ∫ y, f (x, y) ∂ν ∂μ := integral_prod f hprod
    _ ≤ ∫ x, (C * (weightedTailNorm s u).toReal) * |w x| ∂μ := hmono
    _ = C * (weightedTailNorm s u).toReal * (∫ x in D, |w x|) := by
      simp only [integral_const_mul]
      rfl

/-- A local `L¹` factor times the separated exterior kernel is integrable
on the ordered cross region. -/
theorem separated_exterior_local_product_integrable (hd : 0 < d) (s : ℝ) (hs : 0 < s)
    (D U : Set (Space d)) (hDmeas : MeasurableSet D)
    (δ : ℝ) (hδ : 0 < δ)
    (hsep : ∀ x ∈ D, ∀ y ∈ Uᶜ, δ ≤ ‖x - y‖)
    (q : Space d → ℝ) (hq : IntegrableOn q D volume) :
    IntegrableOn (fun z : Space d × Space d =>
      |q z.1| * ‖z.2 - z.1‖ ^ (-((d : ℝ) + 2 * s)))
      (D ×ˢ Uᶜ) volume := by
  let μ : Measure (Space d) := (volume : Measure (Space d)).restrict D
  let ν : Measure (Space d) := (volume : Measure (Space d)).restrict Uᶜ
  let f : Space d × Space d → ℝ := fun z =>
    |q z.1| * ‖z.2 - z.1‖ ^ (-((d : ℝ) + 2 * s))
  have hfmeas : AEStronglyMeasurable f (μ.prod ν) := by
    apply AEMeasurable.aestronglyMeasurable
    exact ((continuous_abs.measurable.comp_aemeasurable
      hq.aestronglyMeasurable.aemeasurable).comp_fst).mul
      ((by fun_prop : Measurable (fun z : Space d × Space d =>
        ‖z.2 - z.1‖ ^ (-((d : ℝ) + 2 * s)))).aemeasurable)
  change Integrable f ((volume : Measure (Space d × Space d)).restrict (D ×ˢ Uᶜ))
  rw [space_pair_restrict_eq_prod]
  apply (integrable_prod_iff hfmeas).2
  constructor
  · filter_upwards [ae_restrict_mem hDmeas] with x hx
    exact (integrableOn_norm_rpow_compl_ball hd
      (by linarith : -((d : ℝ) + 2 * s) < -(d : ℝ)) x hδ).mono_set
      (by
        intro y hy
        simp only [mem_compl_iff, Metric.mem_ball, not_lt, dist_eq_norm]
        simpa only [norm_sub_rev] using hsep x hx y hy) |>.const_mul |q x|
  · obtain ⟨C, hC, hbound⟩ :=
      separated_exterior_kernel_mass_le hd s hs D U δ hδ hsep
    have hmajor : Integrable (fun x => (C * δ ^ (-2 * s)) * |q x|) μ :=
      hq.abs.const_mul _
    apply Integrable.mono hmajor hfmeas.norm.integral_prod_right'
    filter_upwards [ae_restrict_mem hDmeas] with x hx
    have hinner : 0 ≤ ∫ y, ‖y - x‖ ^ (-((d : ℝ) + 2 * s)) ∂ν :=
      integral_nonneg fun y => Real.rpow_nonneg (norm_nonneg _) _
    have hfnonneg (y : Space d) : 0 ≤ f (x, y) :=
      mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _)
    change ‖∫ y, ‖f (x, y)‖ ∂ν‖ ≤ _
    simp only [Real.norm_eq_abs, abs_of_nonneg (hfnonneg _), f,
      integral_const_mul, abs_of_nonneg
        (mul_nonneg (abs_nonneg (q x)) hinner)]
    rw [abs_of_nonneg (mul_nonneg
      (mul_nonneg hC.le (Real.rpow_nonneg hδ.le _)) (abs_nonneg (q x)))]
    have h := mul_le_mul_of_nonneg_left (hbound x hx) (abs_nonneg (q x))
    simpa only [mul_assoc, mul_left_comm, mul_comm] using h

/-- Fubini and the uniform exterior kernel mass turn the cross integral
into a local `L¹` norm. -/
theorem separated_exterior_local_product_integral_le (hd : 0 < d)
    (s : ℝ) (hs : 0 < s)
    (D U : Set (Space d)) (hDmeas : MeasurableSet D)
    (δ : ℝ) (hδ : 0 < δ)
    (hsep : ∀ x ∈ D, ∀ y ∈ Uᶜ, δ ≤ ‖x - y‖) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : Space d → ℝ)
      (_hq : IntegrableOn q D volume),
      (∫ z in D ×ˢ Uᶜ,
        |q z.1| * ‖z.2 - z.1‖ ^ (-((d : ℝ) + 2 * s))) ≤
      C * δ ^ (-2 * s) * (∫ x in D, |q x|) := by
  obtain ⟨C, hC, hbound⟩ :=
    separated_exterior_kernel_mass_le hd s hs D U δ hδ hsep
  refine ⟨C, hC, ?_⟩
  intro q hq
  let μ : Measure (Space d) := (volume : Measure (Space d)).restrict D
  let ν : Measure (Space d) := (volume : Measure (Space d)).restrict Uᶜ
  let f : Space d × Space d → ℝ := fun z =>
    |q z.1| * ‖z.2 - z.1‖ ^ (-((d : ℝ) + 2 * s))
  have hprod := separated_exterior_local_product_integrable hd s hs D U
    hDmeas δ hδ hsep q hq
  change Integrable f ((volume : Measure (Space d × Space d)).restrict (D ×ˢ Uᶜ)) at hprod
  rw [space_pair_restrict_eq_prod] at hprod
  have houter : Integrable (fun x => ∫ y, f (x, y) ∂ν) μ :=
    hprod.integral_prod_left
  have hmajor : Integrable (fun x => (C * δ ^ (-2 * s)) * |q x|) μ :=
    hq.abs.const_mul _
  have hmono : (∫ x, (∫ y, f (x, y) ∂ν) ∂μ) ≤
      ∫ x, (C * δ ^ (-2 * s)) * |q x| ∂μ := by
    apply integral_mono_ae houter hmajor
    filter_upwards [ae_restrict_mem hDmeas] with x hx
    change (∫ y, |q x| * ‖y - x‖ ^ (-((d : ℝ) + 2 * s)) ∂ν) ≤ _
    rw [integral_const_mul]
    have h := mul_le_mul_of_nonneg_left (hbound x hx) (abs_nonneg (q x))
    simpa only [mul_assoc, mul_left_comm, mul_comm] using h
  calc
    (∫ z in D ×ˢ Uᶜ, f z) = ∫ z, f z ∂μ.prod ν := by
      rw [space_pair_restrict_eq_prod]
    _ = ∫ x, ∫ y, f (x, y) ∂ν ∂μ := integral_prod f hprod
    _ ≤ ∫ x, (C * δ ^ (-2 * s)) * |q x| ∂μ := hmono
    _ = C * δ ^ (-2 * s) * (∫ x in D, |q x|) := by
      simp only [integral_const_mul]
      rfl

/-- Pointwise exterior control for the actual kernel integrand on a supported-test
cross pair. The two terms match the proved local-product and tail bounds. -/
theorem energyIntegrand_exterior_abs_le {s «λ» Λ : ℝ} {K : Kernel d}
    (hK : IsEllipticKernel s «λ» Λ K)
    (hlambda : 0 < «λ») (hLambda : «λ» ≤ Λ)
    (t : ℝ) (u w : Space d → ℝ) (x y : Space d)
    (hxy : x ≠ y) (hwy : w y = 0)
    (hreal : (K t x y).toReal = realKernel K t x y) :
    |energyIntegrand K t u w (x, y)| ≤
      Λ * (|u x * w x| * ‖y - x‖ ^ (-((d : ℝ) + 2 * s)) +
        |w x| * (|u y| / ‖x - y‖ ^ ((d : ℝ) + 2 * s))) := by
  have hk : 0 ≤ realKernel K t x y := realKernel_nonneg t x y
  have hupper : realKernel K t x y ≤
      Λ * ‖y - x‖ ^ (-((d : ℝ) + 2 * s)) := by
    simpa only [Real.rpow_neg (norm_nonneg _), norm_sub_rev, div_eq_mul_inv]
      using (realKernel_bounds hK hlambda hLambda t hxy).2
  have hdiff : |u x - u y| ≤ |u x| + |u y| := by
    simpa only [sub_zero, zero_sub, abs_neg] using abs_sub_le (u x) 0 (u y)
  have hpow : 0 ≤ ‖y - x‖ ^ (-((d : ℝ) + 2 * s)) :=
    Real.rpow_nonneg (norm_nonneg _) _
  calc
    |energyIntegrand K t u w (x, y)| =
        |u x - u y| * |w x| * realKernel K t x y := by
      simp [energyIntegrand, hwy, hreal, abs_mul, abs_of_nonneg hk]
    _ ≤ (|u x| + |u y|) * |w x| * realKernel K t x y :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hdiff (abs_nonneg _)) hk
    _ ≤ (|u x| + |u y|) * |w x| *
        (Λ * ‖y - x‖ ^ (-((d : ℝ) + 2 * s))) :=
      mul_le_mul_of_nonneg_left hupper
        (mul_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) (abs_nonneg _))
    _ = _ := by
      rw [abs_mul, Real.rpow_neg (norm_nonneg _)]
      simp only [norm_sub_rev, div_eq_mul_inv]
      ring

/-- The actual elliptic pair integrand is absolutely integrable on one ordered
exterior cross region for a local-energy input and an `Hˢ` supported test. -/
theorem localEnergy_exterior_cross_integrable {s «λ» Λ : ℝ} {K : Kernel d}
    (hd : 0 < d) (hs : 0 < s)
    (hK : IsEllipticKernel s «λ» Λ K)
    (hlambda : 0 < «λ») (hLambda : «λ» ≤ Λ)
    (t : ℝ) (D U : Set (Space d))
    (hD : Bornology.IsBounded D) (hDmeas : MeasurableSet D)
    (hU : MeasurableSet U) (hDU : closure D ⊆ U)
    (δ : ℝ) (hδ : 0 < δ)
    (hsep : ∀ x ∈ D, ∀ y ∈ Uᶜ, δ ≤ ‖x - y‖)
    (u w : Space d → ℝ)
    (hu : MemLocalEnergy s D U u)
    (hext : AEMeasurable u ((volume : Measure (Space d)).restrict Uᶜ))
    (hutail : weightedTailNorm s u < ∞)
    (hw : MemHs s w)
    (hwzero : ∀ᵐ x ∂(volume : Measure (Space d)).restrict Dᶜ, w x = 0) :
    IntegrableOn (energyIntegrand K t u w) (D ×ˢ Uᶜ) volume := by
  let μ : Measure (Space d × Space d) :=
    (volume : Measure (Space d × Space d)).restrict (D ×ˢ Uᶜ)
  obtain ⟨hwD, huwD⟩ := localEnergy_test_localProducts_integrable s D U hD u w hu hw
  have hlocal := separated_exterior_local_product_integrable hd s hs D U
    hDmeas δ hδ hsep (fun x => u x * w x) huwD
  have htail := separated_exterior_tail_product_integrable hd s hs D U
    hD hDmeas hU δ hδ hsep u w hext hutail hwD
  have htail' : Integrable (fun z : Space d × Space d =>
      |w z.1| * (|u z.2| / ‖z.1 - z.2‖ ^ ((d : ℝ) + 2 * s))) μ := htail
  have hmajor : Integrable (fun z : Space d × Space d =>
      Λ * (|u z.1 * w z.1| * ‖z.2 - z.1‖ ^ (-((d : ℝ) + 2 * s)) +
        |w z.1| * (|u z.2| / ‖z.1 - z.2‖ ^ ((d : ℝ) + 2 * s)))) μ :=
    (hlocal.add htail').const_mul Λ
  have huF : AEMeasurable (fun z : Space d × Space d => u z.1) μ := by
    rw [show μ = ((volume : Measure (Space d)).restrict D).prod
      ((volume : Measure (Space d)).restrict Uᶜ) from space_pair_restrict_eq_prod D Uᶜ]
    exact hu.2.1.aestronglyMeasurable.aemeasurable.comp_fst
  have huS : AEMeasurable (fun z : Space d × Space d => u z.2) μ := by
    rw [show μ = ((volume : Measure (Space d)).restrict D).prod
      ((volume : Measure (Space d)).restrict Uᶜ) from space_pair_restrict_eq_prod D Uᶜ]
    exact hext.comp_snd
  have hwF : AEMeasurable (fun z : Space d × Space d => w z.1) μ := by
    rw [show μ = ((volume : Measure (Space d)).restrict D).prod
      ((volume : Measure (Space d)).restrict Uᶜ) from space_pair_restrict_eq_prod D Uᶜ]
    exact hw.1.aestronglyMeasurable.aemeasurable.restrict.comp_fst
  have hwS : AEMeasurable (fun z : Space d × Space d => w z.2) μ := by
    rw [show μ = ((volume : Measure (Space d)).restrict D).prod
      ((volume : Measure (Space d)).restrict Uᶜ) from space_pair_restrict_eq_prod D Uᶜ]
    exact hw.1.aestronglyMeasurable.aemeasurable.restrict.comp_snd
  have hmeas : AEStronglyMeasurable (energyIntegrand K t u w) μ := by
    apply AEMeasurable.aestronglyMeasurable
    exact ((huF.sub huS).mul (hwF.sub hwS)).mul
      ((kernel_toReal_measurable_fixedTime hK t).aemeasurable.restrict)
  have hUcomp : Uᶜ ⊆ Dᶜ := by
    intro y hy hDy
    exact hy ((subset_closure.trans hDU) hDy)
  have hzeroU : ∀ᵐ y ∂(volume : Measure (Space d)).restrict Uᶜ, w y = 0 :=
    ae_restrict_of_ae_restrict_of_subset hUcomp hwzero
  have hwPair := ae_pair_of_ae_restrict
    (D := D) (U := Uᶜ)
    (Filter.Eventually.of_forall (fun x => (rfl : w x = w x))) hzeroU
  apply Integrable.mono hmajor hmeas
  filter_upwards [hwPair, ae_restrict_mem (hDmeas.prod hU.compl)] with z hwz hz
  have hxy : z.1 ≠ z.2 := by
    intro heq
    have h := hsep z.1 hz.1 z.2 hz.2
    simp [heq] at h
    linarith
  have hpt := energyIntegrand_exterior_abs_le hK hlambda hLambda t u w
    z.1 z.2 hxy hwz.2 (realKernel_eq_offDiagonal t hxy).symm
  have hmajnonneg : 0 ≤ Λ *
      (|u z.1 * w z.1| * ‖z.2 - z.1‖ ^ (-((d : ℝ) + 2 * s)) +
        |w z.1| * (|u z.2| / ‖z.1 - z.2‖ ^ ((d : ℝ) + 2 * s))) := by
    apply mul_nonneg (le_trans hlambda.le hLambda)
    apply add_nonneg
    · exact mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _)
    · exact mul_nonneg (abs_nonneg _) (div_nonneg (abs_nonneg _)
        (Real.rpow_nonneg (norm_nonneg _) _))
  simpa only [Real.norm_eq_abs, abs_of_nonneg hmajnonneg] using hpt

/-- The ordered exterior integral is controlled by the local `L²` product
and the weighted tail times the supported test's `L¹` norm. -/
theorem localEnergy_exterior_cross_bound {s «λ» Λ : ℝ}
    (hd : 0 < d) (hs : 0 < s)
    (hlambda : 0 < «λ») (hLambda : «λ» ≤ Λ)
    (D U : Set (Space d))
    (hD : Bornology.IsBounded D) (hDmeas : MeasurableSet D)
    (hU : MeasurableSet U) (hDU : closure D ⊆ U)
    (δ : ℝ) (hδ : 0 < δ)
    (hsep : ∀ x ∈ D, ∀ y ∈ Uᶜ, δ ≤ ‖x - y‖) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
      ∀ (K : Kernel d) (_hK : IsEllipticKernel s «λ» Λ K)
      (t : ℝ) (u w : Space d → ℝ)
      (_hu : MemLocalEnergy s D U u)
      (_hext : AEMeasurable u ((volume : Measure (Space d)).restrict Uᶜ))
      (_hutail : weightedTailNorm s u < ∞)
      (_hw : MemHs s w)
      (_hwzero : ∀ᵐ x ∂(volume : Measure (Space d)).restrict Dᶜ, w x = 0),
      |∫ z in D ×ˢ Uᶜ, energyIntegrand K t u w z| ≤
        Λ * (C₁ * δ ^ (-2 * s) * (∫ x in D, |u x * w x|) +
          C₂ * (weightedTailNorm s u).toReal * (∫ x in D, |w x|)) := by
  obtain ⟨C₁, hC₁, hlocal⟩ := separated_exterior_local_product_integral_le
    hd s hs D U hDmeas δ hδ hsep
  obtain ⟨C₂, hC₂, htail⟩ := separated_exterior_tail_product_integral_le
    hd s hs D U hD hDmeas hU δ hδ hsep
  refine ⟨C₁, C₂, hC₁, hC₂, ?_⟩
  intro K hK t u w hu hext hutail hw hwzero
  obtain ⟨hwD, huwD⟩ := localEnergy_test_localProducts_integrable s D U hD u w hu hw
  have hlocal := hlocal (fun x => u x * w x) huwD
  have htail := htail u w hext hutail hwD
  let μ : Measure (Space d × Space d) :=
    (volume : Measure (Space d × Space d)).restrict (D ×ˢ Uᶜ)
  let A : Space d × Space d → ℝ := fun z =>
    |u z.1 * w z.1| * ‖z.2 - z.1‖ ^ (-((d : ℝ) + 2 * s))
  let B : Space d × Space d → ℝ := fun z =>
    |w z.1| * (|u z.2| / ‖z.1 - z.2‖ ^ ((d : ℝ) + 2 * s))
  have hA := separated_exterior_local_product_integrable hd s hs D U
    hDmeas δ hδ hsep (fun x => u x * w x) huwD
  have hB := separated_exterior_tail_product_integrable hd s hs D U
    hD hDmeas hU δ hδ hsep u w hext hutail hwD
  have hmajor : Integrable (fun z => Λ * (A z + B z)) μ :=
    (hA.add hB).const_mul Λ
  have hraw := localEnergy_exterior_cross_integrable hd hs hK hlambda hLambda
    t D U hD hDmeas hU hDU δ hδ hsep u w hu hext hutail hw hwzero
  have hUcomp : Uᶜ ⊆ Dᶜ := by
    intro y hy hDy
    exact hy ((subset_closure.trans hDU) hDy)
  have hzeroU : ∀ᵐ y ∂(volume : Measure (Space d)).restrict Uᶜ, w y = 0 :=
    ae_restrict_of_ae_restrict_of_subset hUcomp hwzero
  have hwPair := ae_pair_of_ae_restrict
    (D := D) (U := Uᶜ)
    (Filter.Eventually.of_forall (fun x => (rfl : w x = w x))) hzeroU
  have hpoint : ∀ᵐ z ∂μ,
      |energyIntegrand K t u w z| ≤ Λ * (A z + B z) := by
    filter_upwards [hwPair, ae_restrict_mem (hDmeas.prod hU.compl)] with z hwz hz
    have hxy : z.1 ≠ z.2 := by
      intro heq
      have h := hsep z.1 hz.1 z.2 hz.2
      simp [heq] at h
      linarith
    exact energyIntegrand_exterior_abs_le hK hlambda hLambda t u w
      z.1 z.2 hxy hwz.2 (realKernel_eq_offDiagonal t hxy).symm
  have hΛ : 0 ≤ Λ := le_trans hlambda.le hLambda
  calc
    |∫ z in D ×ˢ Uᶜ, energyIntegrand K t u w z| ≤
        ∫ z in D ×ˢ Uᶜ, |energyIntegrand K t u w z| :=
      abs_integral_le_integral_abs
    _ ≤ ∫ z in D ×ˢ Uᶜ, Λ * (A z + B z) :=
      integral_mono_ae hraw.abs hmajor hpoint
    _ = Λ * ((∫ z in D ×ˢ Uᶜ, A z) +
        (∫ z in D ×ˢ Uᶜ, B z)) := by
      rw [integral_const_mul, integral_add hA hB]
    _ ≤ Λ * (C₁ * δ ^ (-2 * s) * (∫ x in D, |u x * w x|) +
          C₂ * (weightedTailNorm s u).toReal * (∫ x in D, |w x|)) := by
      apply mul_le_mul_of_nonneg_left _ hΛ
      exact add_le_add hlocal htail

private theorem energyIntegrand_zero_on_double_exterior (K : Kernel d) (t : ℝ)
    (D : Set (Space d)) (u w : Space d → ℝ)
    (hwzero : ∀ᵐ x ∂(volume : Measure (Space d)).restrict Dᶜ, w x = 0) :
    energyIntegrand K t u w =ᵐ[
      (volume : Measure (Space d × Space d)).restrict (Dᶜ ×ˢ Dᶜ)] 0 := by
  have hpair := ae_pair_of_ae_restrict hwzero hwzero
  filter_upwards [hpair] with z hz
  simp [energyIntegrand, hz.1, hz.2]

private theorem energyIntegrand_swap (hK : IsEllipticKernel s «λ» Λ K)
    (t : ℝ) (u w : Space d → ℝ) :
    energyIntegrand K t u w ∘ Prod.swap = energyIntegrand K t u w := by
  funext z
  simp only [Function.comp_apply, Prod.swap, energyIntegrand]
  rw [kernel_toReal_symm hK t z.2 z.1]
  ring

/-- Supported tests extend ordered cross-region integrability to all of
`U × Uᶜ`; the additional pairs have both endpoints outside `D`. -/
theorem localEnergy_exterior_ambient_integrable {s «λ» Λ : ℝ} {K : Kernel d}
    (hd : 0 < d) (hs : 0 < s)
    (hK : IsEllipticKernel s «λ» Λ K)
    (hlambda : 0 < «λ») (hLambda : «λ» ≤ Λ)
    (t : ℝ) (D U : Set (Space d))
    (hD : Bornology.IsBounded D) (hDmeas : MeasurableSet D)
    (hU : MeasurableSet U) (hDU : closure D ⊆ U)
    (δ : ℝ) (hδ : 0 < δ)
    (hsep : ∀ x ∈ D, ∀ y ∈ Uᶜ, δ ≤ ‖x - y‖)
    (u w : Space d → ℝ)
    (hu : MemLocalEnergy s D U u)
    (hext : AEMeasurable u ((volume : Measure (Space d)).restrict Uᶜ))
    (hutail : weightedTailNorm s u < ∞)
    (hw : MemHs s w)
    (hwzero : ∀ᵐ x ∂(volume : Measure (Space d)).restrict Dᶜ, w x = 0) :
    IntegrableOn (energyIntegrand K t u w) (U ×ˢ Uᶜ) volume := by
  have hcross := localEnergy_exterior_cross_integrable hd hs hK hlambda hLambda
    t D U hD hDmeas hU hDU δ hδ hsep u w hu hext hutail hw hwzero
  have hsub : (U \ D) ×ˢ Uᶜ ⊆ Dᶜ ×ˢ Dᶜ := by
    intro z hz
    exact ⟨hz.1.2, fun hy => hz.2 ((subset_closure.trans hDU) hy)⟩
  have hzero : energyIntegrand K t u w =ᵐ[
      (volume : Measure (Space d × Space d)).restrict ((U \ D) ×ˢ Uᶜ)] 0 :=
    ae_restrict_of_ae_restrict_of_subset hsub
      (energyIntegrand_zero_on_double_exterior K t D u w hwzero)
  have hrest : IntegrableOn (energyIntegrand K t u w)
      ((U \ D) ×ˢ Uᶜ) volume := by
    exact (integrable_zero _ _ _).congr hzero.symm
  have hset : (D ×ˢ Uᶜ) ∪ ((U \ D) ×ˢ Uᶜ) = U ×ˢ Uᶜ := by
    ext z
    constructor
    · rintro (hz | hz)
      · exact ⟨(subset_closure.trans hDU) hz.1, hz.2⟩
      · exact ⟨hz.1.1, hz.2⟩
    · intro hz
      by_cases h : z.1 ∈ D
      · exact Or.inl ⟨h, hz.2⟩
      · exact Or.inr ⟨⟨hz.1, h⟩, hz.2⟩
  rw [← hset]
  exact IntegrableOn.union hcross hrest

/-- Finite local interaction energy is exactly the required square integrability of the
difference quotient on the interaction region. Only measurability inside `U` is needed. -/
theorem memLp_gagliardo_localInteraction (s : ℝ) (D U : Set (Space d))
    {v : Space d → ℝ}
    (hv : AEMeasurable v ((volume : Measure (Space d)).restrict U))
    (hE : fractionalEnergy s D U v < ∞) :
    MemLp (gagliardoDifference s v) 2
      ((volume : Measure (Space d × Space d)).restrict (energyInteraction D U)) := by
  let μ : Measure (Space d × Space d) :=
    (volume : Measure (Space d × Space d)).restrict (energyInteraction D U)
  let v' := hv.mk v
  have hp : ∀ᵐ z ∂μ, v z.1 = v' z.1 ∧ v z.2 = v' z.2 := by
    have h := ae_pair_of_ae_restrict hv.ae_eq_mk hv.ae_eq_mk
    exact ae_restrict_of_ae_restrict_of_subset
      (show energyInteraction D U ⊆ U ×ˢ U from fun _ hz => hz.1) h
  have hG : gagliardoDifference s v =ᵐ[μ] gagliardoDifference s v' := by
    filter_upwards [hp] with z hz
    simp only [gagliardoDifference, hz.1, hz.2]
  have hmeas : AEStronglyMeasurable (gagliardoDifference s v) μ :=
    (measurable_gagliardoDifference s hv.measurable_mk).aestronglyMeasurable.congr
      hG.symm
  have hnorm := eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top
    (p := (2 : ℝ≥0∞)) (μ := μ) (by norm_num) (by norm_num) hmeas
  apply (memLp_iff_eLpNorm_of_ne_zero (p := 2) (by norm_num)).2
  apply hnorm.mpr
  have heq : (∫⁻ z, ‖gagliardoDifference s v z‖ₑ ^ (2 : ℕ) ∂μ) =
      fractionalEnergy s D U v := by
    unfold μ fractionalEnergy
    apply lintegral_congr
    intro z
    exact (fractionalEnergyIntegrand_eq_gagliardo s v z).symm
  simpa [heq] using hE

/-- Real L² energy identity on the local interaction region. -/
theorem integral_gagliardo_localInteraction_sq (s : ℝ) (D U : Set (Space d))
    (v : Space d → ℝ)
    (hv : MemLp (gagliardoDifference s v) 2
      ((volume : Measure (Space d × Space d)).restrict (energyInteraction D U))) :
    (∫ z in energyInteraction D U, (gagliardoDifference s v z) ^ 2) =
      (fractionalEnergy s D U v).toReal := by
  rw [integral_eq_lintegral_of_nonneg_ae]
  rotate_left
  · exact Filter.Eventually.of_forall (fun z => sq_nonneg _)
  · exact hv.integrable_sq.aestronglyMeasurable
  congr 1
  unfold fractionalEnergy
  apply lintegral_congr
  intro z
  rw [gagliardoDifference_sq]

/-- The local pair product is integrable on `U × U` whenever a test has global Hˢ energy.
This applies even when the first input has infinite global Hˢ energy. -/
theorem localEnergy_nearDifference_integrable (s : ℝ) (D U : Set (Space d))
    (v w : Space d → ℝ)
    (hv : MemLocalEnergy s D U v) (hw : MemHs s w) :
    Integrable (fun z : Space d × Space d =>
      gagliardoDifference s v z * gagliardoDifference s w z)
      ((volume : Measure (Space d × Space d)).restrict (energyInteraction D U)) := by
  have hvG := memLp_gagliardo_localInteraction s D U hv.1 hv.2.2
  have hwG := ((memHs_iff_memLp_gagliardo s w).1 hw).2
  exact hvG.integrable_mul (hwG.mono_measure Measure.restrict_le_self)

/-- Pointwise ellipticity estimate for the real-valued pair integrand. -/
theorem energyIntegrand_abs_le_gagliardo {s «λ» Λ : ℝ} {K : Kernel d}
    (hK : IsEllipticKernel s «λ» Λ K) (hlambda : 0 < «λ»)
    (hLambda : «λ» ≤ Λ) (t : ℝ) (v w : Space d → ℝ)
    (z : Space d × Space d) :
    |(v z.1 - v z.2) * (w z.1 - w z.2) * realKernel K t z.1 z.2| ≤
      Λ * |gagliardoDifference s v z| * |gagliardoDifference s w z| := by
  have hidentity :
      (v z.1 - v z.2) * (w z.1 - w z.2) =
        gagliardoDifference s v z * gagliardoDifference s w z *
          ‖z.1 - z.2‖ ^ ((d : ℝ) + 2 * s) := by
    by_cases h : z.1 = z.2
    · simp [h, gagliardoDifference]
    · have hn : 0 < ‖z.1 - z.2‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h)
      have hp : 0 < ‖z.1 - z.2‖ ^ (((d : ℝ) / 2) + s) :=
        Real.rpow_pos_of_pos hn _
      rw [show ‖z.1 - z.2‖ ^ ((d : ℝ) + 2 * s) =
          (‖z.1 - z.2‖ ^ (((d : ℝ) / 2) + s)) ^ 2 by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hn)]; congr 1; ring]
      simp only [gagliardoDifference]
      field_simp
  have hweight : realKernel K t z.1 z.2 *
      ‖z.1 - z.2‖ ^ ((d : ℝ) + 2 * s) ≤ Λ := by
    by_cases h : z.1 = z.2
    · simpa [h, realKernel] using (le_trans hlambda.le hLambda)
    · have hp : 0 < ‖z.1 - z.2‖ ^ ((d : ℝ) + 2 * s) :=
        Real.rpow_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr h)) _
      have hu := (realKernel_bounds hK hlambda hLambda t h).2
      exact (mul_le_mul_of_nonneg_right hu hp.le).trans_eq (div_mul_cancel₀ Λ hp.ne')
  rw [hidentity]
  have hn := realKernel_nonneg (K := K) t z.1 z.2
  have hp : 0 ≤ ‖z.1 - z.2‖ ^ ((d : ℝ) + 2 * s) :=
    Real.rpow_nonneg (norm_nonneg _) _
  calc
    _ = (|gagliardoDifference s v z| * |gagliardoDifference s w z|) *
        (realKernel K t z.1 z.2 * ‖z.1 - z.2‖ ^ ((d : ℝ) + 2 * s)) := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hn, abs_of_nonneg hp]
      ring
    _ ≤ (|gagliardoDifference s v z| * |gagliardoDifference s w z|) * Λ :=
      mul_le_mul_of_nonneg_left hweight
        (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    _ = _ := by ring

/-- The actual elliptic-kernel pair integrand is absolutely integrable on the near
interaction region for a local-energy input and a global Hˢ test. -/
theorem localEnergy_near_testPair_integrable {s «λ» Λ : ℝ} {K : Kernel d}
    (hd : 0 < d) (hK : IsEllipticKernel s «λ» Λ K)
    (hlambda : 0 < «λ») (hLambda : «λ» ≤ Λ)
    (t : ℝ) (D U : Set (Space d)) (v w : Space d → ℝ)
    (hv : MemLocalEnergy s D U v) (hw : MemHs s w) :
    Integrable (energyIntegrand K t v w)
      ((volume : Measure (Space d × Space d)).restrict (energyInteraction D U)) := by
  let μ : Measure (Space d × Space d) :=
    (volume : Measure (Space d × Space d)).restrict (energyInteraction D U)
  have hprod := localEnergy_nearDifference_integrable s D U v w hv hw
  have hmaj : Integrable (fun z : Space d × Space d =>
      Λ * |gagliardoDifference s v z * gagliardoDifference s w z|) μ :=
    hprod.abs.const_mul Λ
  let v' := hv.1.mk v
  let w' := hw.1.aestronglyMeasurable.aemeasurable.mk w
  have hvpair : ∀ᵐ z ∂μ, v z.1 = v' z.1 ∧ v z.2 = v' z.2 := by
    have h := ae_pair_of_ae_restrict hv.1.ae_eq_mk hv.1.ae_eq_mk
    exact ae_restrict_of_ae_restrict_of_subset
      (show energyInteraction D U ⊆ U ×ˢ U from fun _ hz => hz.1) h
  have hwpair : ∀ᵐ z ∂μ, w z.1 = w' z.1 ∧ w z.2 = w' z.2 := by
    have h := ae_pair_of_ae hw.1.aestronglyMeasurable.aemeasurable.ae_eq_mk
      hw.1.aestronglyMeasurable.aemeasurable.ae_eq_mk
    rw [← space_pair_volume_eq_prod] at h
    exact ae_restrict_of_ae h
  have heq : energyIntegrand K t v w =ᵐ[μ] energyIntegrand K t v' w' := by
    filter_upwards [hvpair, hwpair] with z hz hwz
    simp [energyIntegrand, hz.1, hz.2, hwz.1, hwz.2]
  have hmeas : AEStronglyMeasurable (energyIntegrand K t v w) μ := by
    have hm : Measurable (energyIntegrand K t v' w') := by
      unfold energyIntegrand
      exact (((hv.1.measurable_mk.comp measurable_fst).sub
        (hv.1.measurable_mk.comp measurable_snd)).mul
        ((hw.1.aestronglyMeasurable.aemeasurable.measurable_mk.comp measurable_fst).sub
        (hw.1.aestronglyMeasurable.aemeasurable.measurable_mk.comp measurable_snd))).mul
        (kernel_toReal_measurable_fixedTime hK t)
    exact hm.aestronglyMeasurable.congr heq.symm
  apply Integrable.mono hmaj hmeas
  filter_upwards [ae_restrict_of_ae (realKernel_ae_eq (K := K) hd t)] with z hz
  change ‖(v z.1 - v z.2) * (w z.1 - w z.2) * (K t z.1 z.2).toReal‖ ≤ _
  rw [← hz, Real.norm_eq_abs, Real.norm_eq_abs]
  calc
    _ ≤ Λ * |gagliardoDifference s v z| * |gagliardoDifference s w z| :=
      energyIntegrand_abs_le_gagliardo hK hlambda hLambda t v w z
    _ = _ := by
      simp only [abs_mul, abs_abs, abs_of_nonneg (le_trans hlambda.le hLambda)]
      ring

/-- Cauchy–Schwarz bound for the actual elliptic pairing on the local interaction region. -/
theorem localEnergy_near_testPair_bound {s «λ» Λ : ℝ} {K : Kernel d}
    (hd : 0 < d) (hK : IsEllipticKernel s «λ» Λ K)
    (hlambda : 0 < «λ») (hLambda : «λ» ≤ Λ)
    (t : ℝ) (D U : Set (Space d)) (v w : Space d → ℝ)
    (hv : MemLocalEnergy s D U v) (hw : MemHs s w) :
    |∫ z in energyInteraction D U, energyIntegrand K t v w z| ≤
      Λ * (fractionalEnergy s D U v).toReal ^ (1 / 2 : ℝ) *
        (fractionalEnergy s Set.univ Set.univ w).toReal ^ (1 / 2 : ℝ) := by
  let μ : Measure (Space d × Space d) :=
    (volume : Measure (Space d × Space d)).restrict (energyInteraction D U)
  have hvG := memLp_gagliardo_localInteraction s D U hv.1 hv.2.2
  have hwG : MemLp (gagliardoDifference s w) 2 μ :=
    (((memHs_iff_memLp_gagliardo s w).1 hw).2).mono_measure Measure.restrict_le_self
  have hprod : Integrable (fun z : Space d × Space d =>
      gagliardoDifference s v z * gagliardoDifference s w z) μ :=
    hvG.integrable_mul hwG
  have hmaj : Integrable (fun z : Space d × Space d =>
      Λ * |gagliardoDifference s v z| * |gagliardoDifference s w z|) μ := by
    convert hprod.abs.const_mul Λ using 1
    ext z
    rw [abs_mul]
    ring
  have hraw := localEnergy_near_testPair_integrable hd hK hlambda hLambda
    t D U v w hv hw
  have hpoint : ∀ᵐ z ∂μ, |energyIntegrand K t v w z| ≤
      Λ * |gagliardoDifference s v z| * |gagliardoDifference s w z| := by
    filter_upwards [ae_restrict_of_ae (realKernel_ae_eq (K := K) hd t)] with z hz
    change |(v z.1 - v z.2) * (w z.1 - w z.2) * (K t z.1 z.2).toReal| ≤ _
    rw [← hz]
    exact energyIntegrand_abs_le_gagliardo hK hlambda hLambda t v w z
  have hCS : (∫ z : Space d × Space d in energyInteraction D U,
      |gagliardoDifference s v z| * |gagliardoDifference s w z|) ≤
      (fractionalEnergy s D U v).toReal ^ (1 / 2 : ℝ) *
      (fractionalEnergy s D U w).toReal ^ (1 / 2 : ℝ) := by
    have hvG' : MemLp (gagliardoDifference s v) (ENNReal.ofReal (2 : ℝ)) μ := by
      simpa [μ] using hvG
    have hwG' : MemLp (gagliardoDifference s w) (ENNReal.ofReal (2 : ℝ)) μ := by
      simpa [μ] using hwG
    have h := integral_mul_norm_le_Lp_mul_Lq
      (μ := μ) (p := (2 : ℝ)) (q := (2 : ℝ))
      (f := gagliardoDifference s v) (g := gagliardoDifference s w)
      (Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩) hvG' hwG'
    simp only [Real.norm_eq_abs, one_div] at h
    have hvE := integral_gagliardo_localInteraction_sq s D U v hvG
    have hwE := integral_gagliardo_localInteraction_sq s D U w hwG
    simp_rw [Real.rpow_two, sq_abs] at h
    rw [hvE, hwE] at h
    simpa only [one_div] using h
  have hwenergy : fractionalEnergy s D U w ≤
      fractionalEnergy s Set.univ Set.univ w :=
    fractionalEnergy_mono s w (Set.subset_univ _) (Set.subset_univ _)
  have hwreal : (fractionalEnergy s D U w).toReal ≤
      (fractionalEnergy s Set.univ Set.univ w).toReal :=
    ENNReal.toReal_mono hw.2.ne hwenergy
  have hΛ : 0 ≤ Λ := le_trans hlambda.le hLambda
  calc
    |∫ z in energyInteraction D U, energyIntegrand K t v w z| ≤
        ∫ z in energyInteraction D U, |energyIntegrand K t v w z| :=
      abs_integral_le_integral_abs
    _ ≤ ∫ z in energyInteraction D U,
        Λ * |gagliardoDifference s v z| * |gagliardoDifference s w z| :=
      integral_mono_ae hraw.abs hmaj hpoint
    _ = Λ * ∫ z in energyInteraction D U,
        |gagliardoDifference s v z| * |gagliardoDifference s w z| := by
      rw [show (fun z : Space d × Space d =>
          Λ * |gagliardoDifference s v z| * |gagliardoDifference s w z|) =
          (fun z => Λ * (|gagliardoDifference s v z| *
            |gagliardoDifference s w z|)) by ext z; ring, integral_const_mul]
    _ ≤ Λ * (fractionalEnergy s D U v).toReal ^ (1 / 2 : ℝ) *
        (fractionalEnergy s D U w).toReal ^ (1 / 2 : ℝ) := by
      convert mul_le_mul_of_nonneg_left hCS hΛ using 1
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left
      · exact Real.rpow_le_rpow (ENNReal.toReal_nonneg) hwreal (by norm_num)
      · exact mul_nonneg hΛ (Real.rpow_nonneg (ENNReal.toReal_nonneg) _)

private theorem near_testPair_zero_outside_interaction
    (K : Kernel d) (t : ℝ) (D U : Set (Space d)) (v w : Space d → ℝ)
    (hwzero : ∀ᵐ x ∂(volume : Measure (Space d)).restrict Dᶜ, w x = 0) :
    energyIntegrand K t v w =ᵐ[
      (volume : Measure (Space d × Space d)).restrict
        ((U ×ˢ U) \ energyInteraction D U)] 0 := by
  have hsub : (U ×ˢ U) \ energyInteraction D U ⊆ Dᶜ ×ˢ Dᶜ := by
    intro z hz
    by_contra hnot
    exact hz.2 ⟨hz.1, hnot⟩
  have hpair := ae_pair_of_ae_restrict hwzero hwzero
  have hzero := ae_restrict_of_ae_restrict_of_subset hsub hpair
  filter_upwards [hzero] with z hz
  simp [energyIntegrand, hz.1, hz.2]

/-- A supported test makes the actual pair integrand integrable on all of `U × U`.
Pairs with both endpoints outside `D` contribute zero. -/
theorem localEnergy_near_ambient_integrable {s «λ» Λ : ℝ} {K : Kernel d}
    (hd : 0 < d) (hK : IsEllipticKernel s «λ» Λ K)
    (hlambda : 0 < «λ») (hLambda : «λ» ≤ Λ)
    (t : ℝ) (D U : Set (Space d)) (v w : Space d → ℝ)
    (hv : MemLocalEnergy s D U v) (hw : MemHs s w)
    (hwzero : ∀ᵐ x ∂(volume : Measure (Space d)).restrict Dᶜ, w x = 0) :
    Integrable (energyIntegrand K t v w)
      ((volume : Measure (Space d × Space d)).restrict (U ×ˢ U)) := by
  have hA : energyInteraction D U ⊆ U ×ˢ U := fun _ hz => hz.1
  have hset : energyInteraction D U ∪
      ((U ×ˢ U) \ energyInteraction D U) = U ×ˢ U := by
    ext z
    simp only [mem_union, mem_sdiff]
    constructor
    · rintro (hz | ⟨hz, _⟩)
      · exact hA hz
      · exact hz
    · intro hz
      by_cases h : z ∈ energyInteraction D U
      · exact Or.inl h
      · exact Or.inr ⟨hz, h⟩
  have hnear := localEnergy_near_testPair_integrable hd hK hlambda hLambda
    t D U v w hv hw
  have hfar : Integrable (energyIntegrand K t v w)
      ((volume : Measure (Space d × Space d)).restrict
        ((U ×ˢ U) \ energyInteraction D U)) := by
    have hz : Integrable (0 : Space d × Space d → ℝ)
        ((volume : Measure (Space d × Space d)).restrict
          ((U ×ˢ U) \ energyInteraction D U)) := integrable_zero _ _ _
    exact hz.congr (near_testPair_zero_outside_interaction K t D U v w hwzero).symm
  rw [← hset]
  exact IntegrableOn.union hnear hfar

/-- The near integral on `U × U` equals the interaction integral for a supported test. -/
theorem localEnergy_near_ambient_eq_interaction (K : Kernel d) (t : ℝ)
    (D U : Set (Space d)) (v w : Space d → ℝ)
    (hwzero : ∀ᵐ x ∂(volume : Measure (Space d)).restrict Dᶜ, w x = 0) :
    (∫ z in U ×ˢ U, energyIntegrand K t v w z) =
      ∫ z in energyInteraction D U, energyIntegrand K t v w z := by
  have hA : energyInteraction D U ⊆ U ×ˢ U := fun _ hz => hz.1
  have hset : energyInteraction D U ∪
      ((U ×ˢ U) \ energyInteraction D U) = U ×ˢ U := by
    ext z
    simp only [mem_union, mem_sdiff]
    constructor
    · rintro (hz | ⟨hz, _⟩)
      · exact hA hz
      · exact hz
    · intro hz
      by_cases h : z ∈ energyInteraction D U
      · exact Or.inl h
      · exact Or.inr ⟨hz, h⟩
  rw [← hset]
  exact integral_union_eq_left_of_ae
    (near_testPair_zero_outside_interaction K t D U v w hwzero)

/-- Cauchy–Schwarz bound for the complete near part of a supported-test pairing. -/
theorem localEnergy_near_ambient_bound {s «λ» Λ : ℝ} {K : Kernel d}
    (hd : 0 < d) (hK : IsEllipticKernel s «λ» Λ K)
    (hlambda : 0 < «λ») (hLambda : «λ» ≤ Λ)
    (t : ℝ) (D U : Set (Space d)) (v w : Space d → ℝ)
    (hv : MemLocalEnergy s D U v) (hw : MemHs s w)
    (hwzero : ∀ᵐ x ∂(volume : Measure (Space d)).restrict Dᶜ, w x = 0) :
    |∫ z in U ×ˢ U, energyIntegrand K t v w z| ≤
      Λ * (fractionalEnergy s D U v).toReal ^ (1 / 2 : ℝ) *
        (fractionalEnergy s Set.univ Set.univ w).toReal ^ (1 / 2 : ℝ) := by
  rw [localEnergy_near_ambient_eq_interaction K t D U v w hwzero]
  exact localEnergy_near_testPair_bound hd hK hlambda hLambda t D U v w hv hw

/-- A local `Vˢ(D | U)` input with finite weighted tail has an absolutely
integrable full-space pair integrand against an `Hˢ` test supported in `D`.
The local input is not required to have global `Hˢ` energy. -/
theorem localEnergy_testPair_integrable {s «λ» Λ : ℝ} {K : Kernel d}
    (hd : 0 < d) (hs : 0 < s)
    (hK : IsEllipticKernel s «λ» Λ K)
    (hlambda : 0 < «λ») (hLambda : «λ» ≤ Λ)
    (t : ℝ) (D U : Set (Space d))
    (hD : Bornology.IsBounded D) (hDmeas : MeasurableSet D)
    (hU : MeasurableSet U) (hDU : closure D ⊆ U)
    (δ : ℝ) (hδ : 0 < δ)
    (hsep : ∀ x ∈ D, ∀ y ∈ Uᶜ, δ ≤ ‖x - y‖)
    (u w : Space d → ℝ)
    (hu : MemLocalEnergy s D U u)
    (hext : AEMeasurable u ((volume : Measure (Space d)).restrict Uᶜ))
    (hutail : weightedTailNorm s u < ∞)
    (hw : MemHs s w)
    (hwzero : ∀ᵐ x ∂(volume : Measure (Space d)).restrict Dᶜ, w x = 0) :
    Integrable (energyIntegrand K t u w)
      (volume : Measure (Space d × Space d)) := by
  have hnear := localEnergy_near_ambient_integrable hd hK hlambda hLambda
    t D U u w hu hw hwzero
  have hcross := localEnergy_exterior_ambient_integrable hd hs hK hlambda hLambda
    t D U hD hDmeas hU hDU δ hδ hsep u w hu hext hutail hw hwzero
  have hcrossP : Integrable (energyIntegrand K t u w)
      (((volume : Measure (Space d)).restrict U).prod
        ((volume : Measure (Space d)).restrict Uᶜ)) := by
    change Integrable (energyIntegrand K t u w)
      ((volume : Measure (Space d × Space d)).restrict (U ×ˢ Uᶜ)) at hcross
    rw [space_pair_restrict_eq_prod] at hcross
    exact hcross
  have hswapP : Integrable (energyIntegrand K t u w)
      (((volume : Measure (Space d)).restrict Uᶜ).prod
        ((volume : Measure (Space d)).restrict U)) := by
    have h := (integrable_swap_iff).2 hcrossP
    rw [energyIntegrand_swap hK t u w] at h
    exact h
  have hswap : IntegrableOn (energyIntegrand K t u w) (Uᶜ ×ˢ U) volume := by
    change Integrable (energyIntegrand K t u w)
      ((volume : Measure (Space d × Space d)).restrict (Uᶜ ×ˢ U))
    rw [space_pair_restrict_eq_prod]
    exact hswapP
  have hsub : Uᶜ ×ˢ Uᶜ ⊆ Dᶜ ×ˢ Dᶜ := by
    intro z hz
    exact ⟨fun hx => hz.1 ((subset_closure.trans hDU) hx),
      fun hy => hz.2 ((subset_closure.trans hDU) hy)⟩
  have hzero : energyIntegrand K t u w =ᵐ[
      (volume : Measure (Space d × Space d)).restrict (Uᶜ ×ˢ Uᶜ)] 0 :=
    ae_restrict_of_ae_restrict_of_subset hsub
      (energyIntegrand_zero_on_double_exterior K t D u w hwzero)
  have hfar : IntegrableOn (energyIntegrand K t u w) (Uᶜ ×ˢ Uᶜ) volume :=
    (integrable_zero _ _ _).congr hzero.symm
  have hset : (U ×ˢ U) ∪ ((U ×ˢ Uᶜ) ∪
      ((Uᶜ ×ˢ U) ∪ (Uᶜ ×ˢ Uᶜ))) = Set.univ := by
    ext z
    by_cases hx : z.1 ∈ U <;> by_cases hy : z.2 ∈ U <;>
      simp [hx, hy, Set.mem_prod]
  have hall := IntegrableOn.union hnear
    (IntegrableOn.union hcross (IntegrableOn.union hswap hfar))
  rw [hset] at hall
  simpa only [IntegrableOn, Measure.restrict_univ] using hall

private theorem integral_pair_four_regions (U : Set (Space d))
    (hU : MeasurableSet U) (f : Space d × Space d → ℝ)
    (hf : Integrable f (volume : Measure (Space d × Space d))) :
    (∫ z : Space d × Space d, f z) =
      (∫ z in U ×ˢ U, f z) + (∫ z in U ×ˢ Uᶜ, f z) +
      (∫ z in Uᶜ ×ˢ U, f z) + (∫ z in Uᶜ ×ˢ Uᶜ, f z) := by
  let A := U ×ˢ U
  let B := U ×ˢ Uᶜ
  let C := Uᶜ ×ˢ U
  let D := Uᶜ ×ˢ Uᶜ
  have hAB : Disjoint A B := by
    apply Set.disjoint_left.mpr
    intro z hzA hzB
    exact hzB.2 hzA.2
  have hCD : Disjoint C D := by
    apply Set.disjoint_left.mpr
    intro z hzC hzD
    exact hzD.2 hzC.2
  have hAC : Disjoint (A ∪ B) (C ∪ D) := by
    apply Set.disjoint_left.mpr
    intro z hzL hzR
    rcases hzL with hzA | hzB
    · rcases hzR with hzC | hzD
      · exact hzC.1 hzA.1
      · exact hzD.1 hzA.1
    · rcases hzR with hzC | hzD
      · exact hzC.1 hzB.1
      · exact hzD.1 hzB.1
  have hset : (A ∪ B) ∪ (C ∪ D) = Set.univ := by
    ext z
    by_cases hx : z.1 ∈ U <;> by_cases hy : z.2 ∈ U <;>
      simp [A, B, C, D, hx, hy, Set.mem_prod]
  have hABeq := setIntegral_union hAB (hU.prod hU.compl)
    (hf.integrableOn : IntegrableOn f A volume)
    (hf.integrableOn : IntegrableOn f B volume)
  have hCDeq := setIntegral_union hCD (hU.compl.prod hU.compl)
    (hf.integrableOn : IntegrableOn f C volume)
    (hf.integrableOn : IntegrableOn f D volume)
  have hAlleq := setIntegral_union hAC
    ((hU.compl.prod hU).union (hU.compl.prod hU.compl))
    (hf.integrableOn : IntegrableOn f (A ∪ B) volume)
    (hf.integrableOn : IntegrableOn f (C ∪ D) volume)
  rw [hset, setIntegral_univ, hABeq, hCDeq] at hAlleq
  dsimp [A, B, C, D] at hAlleq
  linarith

private theorem exterior_ambient_eq_cross (K : Kernel d) (t : ℝ)
    (D U : Set (Space d)) (hDU : D ⊆ U)
    (u w : Space d → ℝ)
    (hwzero : ∀ᵐ x ∂(volume : Measure (Space d)).restrict Dᶜ, w x = 0) :
    (∫ z in U ×ˢ Uᶜ, energyIntegrand K t u w z) =
      ∫ z in D ×ˢ Uᶜ, energyIntegrand K t u w z := by
  have hsub : (U \ D) ×ˢ Uᶜ ⊆ Dᶜ ×ˢ Dᶜ := by
    intro z hz
    exact ⟨hz.1.2, fun hy => hz.2 (hDU hy)⟩
  have hzero : energyIntegrand K t u w =ᵐ[
      (volume : Measure (Space d × Space d)).restrict ((U \ D) ×ˢ Uᶜ)] 0 :=
    ae_restrict_of_ae_restrict_of_subset hsub
      (energyIntegrand_zero_on_double_exterior K t D u w hwzero)
  have hset : (D ×ˢ Uᶜ) ∪ ((U \ D) ×ˢ Uᶜ) = U ×ˢ Uᶜ := by
    ext z
    constructor
    · rintro (hz | hz)
      · exact ⟨hDU hz.1, hz.2⟩
      · exact ⟨hz.1.1, hz.2⟩
    · intro hz
      by_cases h : z.1 ∈ D
      · exact Or.inl ⟨h, hz.2⟩
      · exact Or.inr ⟨⟨hz.1, h⟩, hz.2⟩
  rw [← hset]
  exact integral_union_eq_left_of_ae hzero

private theorem exterior_integral_symm (hK : IsEllipticKernel s «λ» Λ K)
    (t : ℝ) (U : Set (Space d)) (u w : Space d → ℝ) :
    (∫ z in Uᶜ ×ˢ U, energyIntegrand K t u w z) =
      ∫ z in U ×ˢ Uᶜ, energyIntegrand K t u w z := by
  let μ : Measure (Space d) := (volume : Measure (Space d)).restrict U
  let ν : Measure (Space d) := (volume : Measure (Space d)).restrict Uᶜ
  have h := integral_prod_swap (μ := μ) (ν := ν) (energyIntegrand K t u w)
  have hsym := energyIntegrand_swap hK t u w
  change (fun z => energyIntegrand K t u w z.swap) = energyIntegrand K t u w at hsym
  rw [hsym] at h
  rw [show ν.prod μ =
      (volume : Measure (Space d × Space d)).restrict (Uᶜ ×ˢ U) from
        (space_pair_restrict_eq_prod Uᶜ U).symm,
    show μ.prod ν =
      (volume : Measure (Space d × Space d)).restrict (U ×ˢ Uᶜ) from
        (space_pair_restrict_eq_prod U Uᶜ).symm] at h
  exact h

/-- A symmetric integrable form with a supported test splits into its near
part and twice its oriented exterior part. -/
theorem localEnergy_full_integral_decomposition
    (hK : IsEllipticKernel s «λ» Λ K)
    (t : ℝ) (D U : Set (Space d)) (hU : MeasurableSet U)
    (hDU : D ⊆ U) (u w : Space d → ℝ)
    (hwzero : ∀ᵐ x ∂(volume : Measure (Space d)).restrict Dᶜ, w x = 0)
    (hfull : Integrable (energyIntegrand K t u w)
      (volume : Measure (Space d × Space d))) :
    (∫ z : Space d × Space d, energyIntegrand K t u w z) =
      (∫ z in U ×ˢ U, energyIntegrand K t u w z) +
        2 * (∫ z in D ×ˢ Uᶜ, energyIntegrand K t u w z) := by
  have hzero : energyIntegrand K t u w =ᵐ[
      (volume : Measure (Space d × Space d)).restrict (Uᶜ ×ˢ Uᶜ)] 0 := by
    have hsub : Uᶜ ×ˢ Uᶜ ⊆ Dᶜ ×ˢ Dᶜ := by
      intro z hz
      exact ⟨fun hx => hz.1 (hDU hx), fun hy => hz.2 (hDU hy)⟩
    exact ae_restrict_of_ae_restrict_of_subset hsub
      (energyIntegrand_zero_on_double_exterior K t D u w hwzero)
  rw [integral_pair_four_regions U hU _ hfull,
    exterior_integral_symm hK t U u w,
    exterior_ambient_eq_cross K t D U hDU u w hwzero,
    integral_eq_zero_of_ae hzero]
  ring

/-- Fubini's bridge to the public form holds for the local-energy input as
soon as the supported-test integrability theorem applies. -/
theorem localEnergy_energyForm_eq_productIntegral {s «λ» Λ : ℝ} {K : Kernel d}
    (hd : 0 < d) (hs : 0 < s)
    (hK : IsEllipticKernel s «λ» Λ K)
    (hlambda : 0 < «λ») (hLambda : «λ» ≤ Λ)
    (t : ℝ) (D U : Set (Space d))
    (hD : Bornology.IsBounded D) (hDmeas : MeasurableSet D)
    (hU : MeasurableSet U) (hDU : closure D ⊆ U)
    (δ : ℝ) (hδ : 0 < δ)
    (hsep : ∀ x ∈ D, ∀ y ∈ Uᶜ, δ ≤ ‖x - y‖)
    (u w : Space d → ℝ)
    (hu : MemLocalEnergy s D U u)
    (hext : AEMeasurable u ((volume : Measure (Space d)).restrict Uᶜ))
    (hutail : weightedTailNorm s u < ∞)
    (hw : MemHs s w)
    (hwzero : ∀ᵐ x ∂(volume : Measure (Space d)).restrict Dᶜ, w x = 0) :
    energyForm K t u w = (1 / 2 : ℝ) *
      ∫ z : Space d × Space d, energyIntegrand K t u w z := by
  unfold energyForm
  rw [integral_space_pair_eq_iterated (energyIntegrand K t u w)
    (localEnergy_testPair_integrable hd hs hK hlambda hLambda t D U
      hD hDmeas hU hDU δ hδ hsep u w hu hext hutail hw hwzero)]
  rfl

/-- The local energy form is bounded by the interaction energy and the two
separated exterior products. Both exterior constants are chosen from the
geometry before the kernel, time, local input, or supported test is supplied. -/
theorem localEnergy_testPair_bound {s «λ» Λ : ℝ}
    (hd : 0 < d) (hs : 0 < s)
    (hlambda : 0 < «λ») (hLambda : «λ» ≤ Λ)
    (D U : Set (Space d))
    (hD : Bornology.IsBounded D) (hDmeas : MeasurableSet D)
    (hU : MeasurableSet U) (hDU : closure D ⊆ U)
    (δ : ℝ) (hδ : 0 < δ)
    (hsep : ∀ x ∈ D, ∀ y ∈ Uᶜ, δ ≤ ‖x - y‖) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
      ∀ (K : Kernel d) (_hK : IsEllipticKernel s «λ» Λ K)
      (t : ℝ) (u w : Space d → ℝ)
      (_hu : MemLocalEnergy s D U u)
      (_hext : AEMeasurable u ((volume : Measure (Space d)).restrict Uᶜ))
      (_hutail : weightedTailNorm s u < ∞)
      (_hw : MemHs s w)
      (_hwzero : ∀ᵐ x ∂(volume : Measure (Space d)).restrict Dᶜ, w x = 0),
      |energyForm K t u w| ≤
        (Λ / 2) * (fractionalEnergy s D U u).toReal ^ (1 / 2 : ℝ) *
          (fractionalEnergy s Set.univ Set.univ w).toReal ^ (1 / 2 : ℝ) +
        Λ * (C₁ * δ ^ (-2 * s) * (∫ x in D, |u x * w x|) +
          C₂ * (weightedTailNorm s u).toReal * (∫ x in D, |w x|)) := by
  obtain ⟨C₁, C₂, hC₁, hC₂, hcross⟩ :=
    localEnergy_exterior_cross_bound hd hs hlambda hLambda
      D U hD hDmeas hU hDU δ hδ hsep
  refine ⟨C₁, C₂, hC₁, hC₂, ?_⟩
  intro K hK t u w hu hext hutail hw hwzero
  have hfull := localEnergy_testPair_integrable hd hs hK hlambda hLambda
    t D U hD hDmeas hU hDU δ hδ hsep u w hu hext hutail hw hwzero
  have hdecomp := localEnergy_full_integral_decomposition hK t D U hU
    ((subset_closure).trans hDU) u w hwzero hfull
  have hbridge := localEnergy_energyForm_eq_productIntegral hd hs hK hlambda hLambda
    t D U hD hDmeas hU hDU δ hδ hsep u w hu hext hutail hw hwzero
  let A := ∫ z in U ×ˢ U, energyIntegrand K t u w z
  let B := ∫ z in D ×ˢ Uᶜ, energyIntegrand K t u w z
  have hform : energyForm K t u w = (1 / 2 : ℝ) * (A + 2 * B) := by
    rw [hbridge, hdecomp]
  have habs : |energyForm K t u w| ≤ (1 / 2 : ℝ) * |A| + |B| := by
    rw [hform, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    have htri := abs_add_le A (2 * B)
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at htri
    nlinarith
  have hnear := localEnergy_near_ambient_bound hd hK hlambda hLambda
    t D U u w hu hw hwzero
  have hfar := hcross K hK t u w hu hext hutail hw hwzero
  calc
    |energyForm K t u w| ≤ (1 / 2 : ℝ) * |A| + |B| := habs
    _ ≤ (1 / 2 : ℝ) *
        (Λ * (fractionalEnergy s D U u).toReal ^ (1 / 2 : ℝ) *
          (fractionalEnergy s Set.univ Set.univ w).toReal ^ (1 / 2 : ℝ)) +
        Λ * (C₁ * δ ^ (-2 * s) * (∫ x in D, |u x * w x|) +
          C₂ * (weightedTailNorm s u).toReal * (∫ x in D, |w x|)) :=
      add_le_add (mul_le_mul_of_nonneg_left hnear (by norm_num)) hfar
    _ = _ := by ring

/-- Cauchy--Schwarz for the local product appearing in the exterior pairing. -/
theorem localEnergy_local_product_l2_bound (D : Set (Space d))
    (u w : Space d → ℝ)
    (hu : MemLp u 2 ((volume : Measure (Space d)).restrict D))
    (hw : MemLp w 2 ((volume : Measure (Space d)).restrict D)) :
    (∫ x in D, |u x * w x|) ≤
      ‖hu.toLp u‖ * ‖hw.toLp w‖ := by
  let μ : Measure (Space d) := (volume : Measure (Space d)).restrict D
  have hu' : MemLp u (ENNReal.ofReal (2 : ℝ)) μ := by simpa [μ] using hu
  have hw' : MemLp w (ENNReal.ofReal (2 : ℝ)) μ := by simpa [μ] using hw
  have h := integral_mul_norm_le_Lp_mul_Lq
    (μ := μ) (p := (2 : ℝ)) (q := (2 : ℝ)) (f := u) (g := w)
    (Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩) hu' hw'
  have huEq : (∫ x, |u x| ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) = ‖hu.toLp u‖ := by
    have heq := lpNorm_nnreal_eq_integral_norm_rpow
      (f := u) (μ := μ) (p := (2 : NNReal)) (by norm_num) hu.aestronglyMeasurable
    simp only [NNReal.coe_ofNat] at heq
    simpa only [Real.norm_eq_abs, one_div] using
      (heq.symm.trans (Lp.norm_toLp u hu).symm)
  have hwEq : (∫ x, |w x| ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) = ‖hw.toLp w‖ := by
    have heq := lpNorm_nnreal_eq_integral_norm_rpow
      (f := w) (μ := μ) (p := (2 : NNReal)) (by norm_num) hw.aestronglyMeasurable
    simp only [NNReal.coe_ofNat] at heq
    simpa only [Real.norm_eq_abs, one_div] using
      (heq.symm.trans (Lp.norm_toLp w hw).symm)
  simp only [Real.norm_eq_abs, one_div] at h
  simp only [one_div] at huEq hwEq
  rw [huEq, hwEq] at h
  simpa only [abs_mul, μ] using h

set_option maxHeartbeats 800000 in
-- Elaboration spends extra heartbeats on the mixed-norm and weighted integral bounds.
/-- The bounded test domain supplies one fixed finite-measure constant for
the local `L¹` norm of any `L²` test. -/
theorem localEnergy_test_l1_l2_bound (D : Set (Space d))
    (hD : Bornology.IsBounded D) :
    ∃ C : ℝ, 0 < C ∧ ∀ (w : Space d → ℝ)
      (hw : MemLp w 2 ((volume : Measure (Space d)).restrict D)),
      (∫ x in D, |w x|) ≤ C * ‖hw.toLp w‖ := by
  let μ : Measure (Space d) := (volume : Measure (Space d)).restrict D
  let : IsFiniteMeasure μ := (isFiniteMeasure_restrict).2 hD.measure_lt_top.ne
  let hc : MemLp (fun _ : Space d => (1 : ℝ)) 2 μ := memLp_const 1
  let C : ℝ := 1 + ‖hc.toLp (fun _ : Space d => (1 : ℝ))‖
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro w hw
  have hw' : MemLp w (ENNReal.ofReal (2 : ℝ)) μ := by simpa [μ] using hw
  have hc' : MemLp (fun _ : Space d => (1 : ℝ))
      (ENNReal.ofReal (2 : ℝ)) μ := by simpa using hc
  have h := integral_mul_norm_le_Lp_mul_Lq
    (μ := μ) (p := (2 : ℝ)) (q := (2 : ℝ))
    (f := w) (g := fun _ : Space d => (1 : ℝ))
    (Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩) hw' hc'
  have hwEq : (∫ x, |w x| ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) = ‖hw.toLp w‖ := by
    have heq := lpNorm_nnreal_eq_integral_norm_rpow
      (f := w) (μ := μ) (p := (2 : NNReal)) (by norm_num) hw.aestronglyMeasurable
    simp only [NNReal.coe_ofNat] at heq
    simpa only [Real.norm_eq_abs, one_div] using
      (heq.symm.trans (Lp.norm_toLp w hw).symm)
  have hcEq : (∫ x, |(1 : ℝ)| ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) =
      ‖hc.toLp (fun _ : Space d => (1 : ℝ))‖ := by
    have heq := lpNorm_nnreal_eq_integral_norm_rpow
      (f := fun _ : Space d => (1 : ℝ)) (μ := μ) (p := (2 : NNReal))
      (by norm_num) hc.aestronglyMeasurable
    simp only [NNReal.coe_ofNat] at heq
    simpa only [Real.norm_eq_abs, one_div] using
      (heq.symm.trans (Lp.norm_toLp (fun _ : Space d => (1 : ℝ)) hc).symm)
  simp only [Real.norm_eq_abs, abs_one, mul_one, one_div] at h
  simp only [one_div] at hwEq hcEq
  simp only [abs_one] at hcEq
  rw [hwEq, hcEq] at h
  have hnonneg : 0 ≤ ‖hw.toLp w‖ := norm_nonneg _
  have hC : ‖hc.toLp (fun _ : Space d => (1 : ℝ))‖ ≤ C := by dsimp [C]; linarith
  have := mul_le_mul_of_nonneg_left hC hnonneg
  simpa only [μ, mul_comm] using h.trans this

/-- The concrete representative's local `L²` norm and full Gagliardo
seminorm are both controlled by its graph-space `Hˢ` norm. -/
theorem localEnergy_test_hs_norm_controls (s : ℝ) (D : Set (Space d))
    (w : Space d → ℝ) (hw : MemHs s w) :
    lpNorm w 2 ((volume : Measure (Space d)).restrict D) ≤
      ‖Hs.ofMemHs s w hw‖ ∧
    (fractionalEnergy s Set.univ Set.univ w).toReal ^ (1 / 2 : ℝ) ≤
      ‖Hs.ofMemHs s w hw‖ := by
  let hD : MemLp w 2 ((volume : Measure (Space d)).restrict D) :=
    hw.1.mono_measure Measure.restrict_le_self
  have hlocal : ‖hD.toLp w‖ ≤ ‖hw.1.toLp w‖ := by
    rw [Lp.norm_toLp, Lp.norm_toLp]
    exact ENNReal.toReal_mono hw.1.eLpNorm_ne_top
      (eLpNorm_mono_measure w Measure.restrict_le_self)
  have hproj : ‖hw.1.toLp w‖ ≤ ‖Hs.ofMemHs s w hw‖ := by
    exact WithLp.norm_fst_le (x := (Hs.ofMemHs s w hw).val)
  constructor
  · rw [Lp.norm_toLp] at hlocal
    exact hlocal.trans hproj
  · have hsq := Hs.norm_sq_ofMemHs s w hw
    have hE : 0 ≤ (fractionalEnergy s Set.univ Set.univ w).toReal :=
      ENNReal.toReal_nonneg
    rw [← Real.sqrt_eq_rpow] 
    have hroot := Real.sq_sqrt hE
    have hnonneg : 0 ≤ ‖Hs.ofMemHs s w hw‖ := norm_nonneg _
    have hL2 : 0 ≤ ‖hw.1.toLp w‖ ^ 2 := sq_nonneg _
    nlinarith

/-- For a fixed local input the pairing is bounded by the concrete test's
full `Hˢ` graph norm. All geometric constants precede the local input. -/
theorem localEnergy_testPair_hs_bound {s «λ» Λ : ℝ} {K : Kernel d}
    (hd : 0 < d) (hs : 0 < s)
    (hK : IsEllipticKernel s «λ» Λ K)
    (hlambda : 0 < «λ») (hLambda : «λ» ≤ Λ)
    (D U : Set (Space d))
    (hD : Bornology.IsBounded D) (hDmeas : MeasurableSet D)
    (hU : MeasurableSet U) (hDU : closure D ⊆ U)
    (δ : ℝ) (hδ : 0 < δ)
    (hsep : ∀ x ∈ D, ∀ y ∈ Uᶜ, δ ≤ ‖x - y‖) :
    ∃ C₁ C₂ C₃ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ 0 < C₃ ∧
      ∀ (t : ℝ) (u w : Space d → ℝ)
      (hu : MemLocalEnergy s D U u)
      (_hext : AEMeasurable u ((volume : Measure (Space d)).restrict Uᶜ))
      (_hutail : weightedTailNorm s u < ∞)
      (hw : MemHs s w)
      (_hwzero : ∀ᵐ x ∂(volume : Measure (Space d)).restrict Dᶜ, w x = 0),
      |energyForm K t u w| ≤
        ((Λ / 2) * (fractionalEnergy s D U u).toReal ^ (1 / 2 : ℝ) +
          Λ * C₁ * δ ^ (-2 * s) * ‖hu.2.1.toLp u‖ +
          Λ * C₂ * (weightedTailNorm s u).toReal * C₃) *
          ‖Hs.ofMemHs s w hw‖ := by
  obtain ⟨C₁, C₂, hC₁, hC₂, hbound⟩ :=
    localEnergy_testPair_bound hd hs hlambda hLambda D U
      hD hDmeas hU hDU δ hδ hsep
  obtain ⟨C₃, hC₃, hL1⟩ := localEnergy_test_l1_l2_bound D hD
  refine ⟨C₁, C₂, C₃, hC₁, hC₂, hC₃, ?_⟩
  intro t u w hu hext hutail hw hwzero
  let hwD : MemLp w 2 ((volume : Measure (Space d)).restrict D) :=
    hw.1.mono_measure Measure.restrict_le_self
  have hnorm := localEnergy_test_hs_norm_controls s D w hw
  have hwDnorm : ‖hwD.toLp w‖ ≤ ‖Hs.ofMemHs s w hw‖ := by
    rw [Lp.norm_toLp]
    exact hnorm.1
  have hprod := localEnergy_local_product_l2_bound D u w hu.2.1 hwD
  have hprodH : (∫ x in D, |u x * w x|) ≤
      ‖hu.2.1.toLp u‖ * ‖Hs.ofMemHs s w hw‖ :=
    hprod.trans (mul_le_mul_of_nonneg_left hwDnorm (norm_nonneg _))
  have hL1H : (∫ x in D, |w x|) ≤
      C₃ * ‖Hs.ofMemHs s w hw‖ :=
    (hL1 w hwD).trans (mul_le_mul_of_nonneg_left hwDnorm hC₃.le)
  have hΛ : 0 ≤ Λ := le_trans hlambda.le hLambda
  have hδpow : 0 ≤ δ ^ (-2 * s) := Real.rpow_nonneg hδ.le _
  have htail : 0 ≤ (weightedTailNorm s u).toReal := ENNReal.toReal_nonneg
  have hinput : 0 ≤ (fractionalEnergy s D U u).toReal ^ (1 / 2 : ℝ) :=
    Real.rpow_nonneg ENNReal.toReal_nonneg _
  calc
    |energyForm K t u w| ≤
        (Λ / 2) * (fractionalEnergy s D U u).toReal ^ (1 / 2 : ℝ) *
          (fractionalEnergy s Set.univ Set.univ w).toReal ^ (1 / 2 : ℝ) +
        Λ * (C₁ * δ ^ (-2 * s) * (∫ x in D, |u x * w x|) +
          C₂ * (weightedTailNorm s u).toReal * (∫ x in D, |w x|)) :=
      hbound K hK t u w hu hext hutail hw hwzero
    _ ≤ (Λ / 2) * (fractionalEnergy s D U u).toReal ^ (1 / 2 : ℝ) *
          ‖Hs.ofMemHs s w hw‖ +
        Λ * (C₁ * δ ^ (-2 * s) *
          (‖hu.2.1.toLp u‖ * ‖Hs.ofMemHs s w hw‖) +
          C₂ * (weightedTailNorm s u).toReal *
            (C₃ * ‖Hs.ofMemHs s w hw‖)) := by
      gcongr
      · exact hnorm.2
    _ = _ := by ring

/-- Uniform continuity at the zero test in the concrete `Hˢ` norm, for a
fixed local-energy input with finite weighted tail. -/
theorem localEnergy_testPair_continuous_at_zero {s «λ» Λ : ℝ} {K : Kernel d}
    (hd : 0 < d) (hs : 0 < s)
    (hK : IsEllipticKernel s «λ» Λ K)
    (hlambda : 0 < «λ») (hLambda : «λ» ≤ Λ)
    (D U : Set (Space d))
    (hD : Bornology.IsBounded D) (hDmeas : MeasurableSet D)
    (hU : MeasurableSet U) (hDU : closure D ⊆ U)
    (δ : ℝ) (hδ : 0 < δ)
    (hsep : ∀ x ∈ D, ∀ y ∈ Uᶜ, δ ≤ ‖x - y‖)
    (u : Space d → ℝ)
    (hu : MemLocalEnergy s D U u)
    (hext : AEMeasurable u ((volume : Measure (Space d)).restrict Uᶜ))
    (hutail : weightedTailNorm s u < ∞) :
    ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧
      ∀ (t : ℝ) (w : Space d → ℝ) (hw : MemHs s w)
        (_hwzero : ∀ᵐ x ∂(volume : Measure (Space d)).restrict Dᶜ, w x = 0),
        ‖Hs.ofMemHs s w hw‖ < η → |energyForm K t u w| < ε := by
  obtain ⟨C₁, C₂, C₃, hC₁, hC₂, hC₃, hbound⟩ :=
    localEnergy_testPair_hs_bound hd hs hK hlambda hLambda D U
      hD hDmeas hU hDU δ hδ hsep
  let A : ℝ := (Λ / 2) * (fractionalEnergy s D U u).toReal ^ (1 / 2 : ℝ) +
    Λ * C₁ * δ ^ (-2 * s) * ‖hu.2.1.toLp u‖ +
    Λ * C₂ * (weightedTailNorm s u).toReal * C₃
  have hΛ : 0 ≤ Λ := le_trans hlambda.le hLambda
  have hA : 0 ≤ A := by dsimp [A]; positivity
  intro ε hε
  have hA1 : 0 < A + 1 := by linarith
  refine ⟨ε / (A + 1), div_pos hε hA1, ?_⟩
  intro t w hw hwzero hsmall
  have hbound' : |energyForm K t u w| ≤ A * ‖Hs.ofMemHs s w hw‖ :=
    hbound t u w hu hext hutail hw hwzero
  have hmul := mul_lt_mul_of_pos_left hsmall hA1
  have hcancel : (A + 1) * (ε / (A + 1)) = ε := by
    field_simp
  rw [hcancel] at hmul
  have hnorm : 0 ≤ ‖Hs.ofMemHs s w hw‖ := norm_nonneg _
  exact lt_of_le_of_lt hbound' (by nlinarith)

/-- A dual `L²` time pair of scalar majorants makes the local energy pairing
time-integrable. The form's time measurability is stated explicitly. -/
theorem localEnergy_testPair_time_integrable {s «λ» Λ : ℝ} {K : Kernel d}
    (hd : 0 < d) (hs : 0 < s)
    (hK : IsEllipticKernel s «λ» Λ K)
    (hlambda : 0 < «λ») (hLambda : «λ» ≤ Λ)
    (D U : Set (Space d))
    (hD : Bornology.IsBounded D) (hDmeas : MeasurableSet D)
    (hU : MeasurableSet U) (hDU : closure D ⊆ U)
    (δ : ℝ) (hδ : 0 < δ)
    (hsep : ∀ x ∈ D, ∀ y ∈ Uᶜ, δ ≤ ‖x - y‖) :
    ∃ C₁ C₂ C₃ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ 0 < C₃ ∧
      ∀ (I : Set ℝ) (ut wt : ℝ → Space d → ℝ)
      (hu : ∀ t, MemLocalEnergy s D U (ut t))
      (_hext : ∀ t, AEMeasurable (ut t)
        ((volume : Measure (Space d)).restrict Uᶜ))
      (_hutail : ∀ t, weightedTailNorm s (ut t) < ∞)
      (hw : ∀ t, MemHs s (wt t))
      (_hwzero : ∀ t, ∀ᵐ x ∂(volume : Measure (Space d)).restrict Dᶜ,
        wt t x = 0)
      (A B : ℝ → ℝ)
      (_hA : MemLp A 2 ((volume : Measure ℝ).restrict I))
      (_hB : MemLp B 2 ((volume : Measure ℝ).restrict I))
      (_hAsize : ∀ᵐ t ∂(volume : Measure ℝ).restrict I,
        (Λ / 2) * (fractionalEnergy s D U (ut t)).toReal ^ (1 / 2 : ℝ) +
          Λ * C₁ * δ ^ (-2 * s) * ‖(hu t).2.1.toLp (ut t)‖ +
          Λ * C₂ * (weightedTailNorm s (ut t)).toReal * C₃ ≤ A t)
      (_hBsize : ∀ᵐ t ∂(volume : Measure ℝ).restrict I,
        ‖Hs.ofMemHs s (wt t) (hw t)‖ ≤ B t)
      (_hA0 : 0 ≤ᵐ[(volume : Measure ℝ).restrict I] A)
      (_hB0 : 0 ≤ᵐ[(volume : Measure ℝ).restrict I] B)
      (_hmeas : AEStronglyMeasurable
        (fun t => energyForm K t (ut t) (wt t))
        ((volume : Measure ℝ).restrict I)),
      IntegrableOn (fun t => energyForm K t (ut t) (wt t)) I volume ∧
      |∫ t in I, energyForm K t (ut t) (wt t)| ≤
        (∫ t in I, |A t| ^ (2 : ℝ)) ^ (1 / 2 : ℝ) *
          (∫ t in I, |B t| ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
  obtain ⟨C₁, C₂, C₃, hC₁, hC₂, hC₃, hspatial⟩ :=
    localEnergy_testPair_hs_bound hd hs hK hlambda hLambda D U
      hD hDmeas hU hDU δ hδ hsep
  refine ⟨C₁, C₂, C₃, hC₁, hC₂, hC₃, ?_⟩
  intro I ut wt hu hext hutail hw hwzero A B hA hB hAsize hBsize hA0 hB0 hmeas
  let μ : Measure ℝ := (volume : Measure ℝ).restrict I
  have hAB : Integrable (fun t => A t * B t) μ := hA.integrable_mul hB
  have hmajor : ∀ᵐ t ∂μ,
      |energyForm K t (ut t) (wt t)| ≤ A t * B t := by
    filter_upwards [hAsize, hBsize, hA0, hB0] with t hAt hBt hApos hBpos
    calc
      |energyForm K t (ut t) (wt t)| ≤
          ((Λ / 2) * (fractionalEnergy s D U (ut t)).toReal ^ (1 / 2 : ℝ) +
            Λ * C₁ * δ ^ (-2 * s) * ‖(hu t).2.1.toLp (ut t)‖ +
            Λ * C₂ * (weightedTailNorm s (ut t)).toReal * C₃) *
            ‖Hs.ofMemHs s (wt t) (hw t)‖ :=
        hspatial t (ut t) (wt t) (hu t) (hext t) (hutail t) (hw t) (hwzero t)
      _ ≤ A t * B t :=
        mul_le_mul hAt hBt (norm_nonneg _) hApos
  have hpair : Integrable (fun t => energyForm K t (ut t) (wt t)) μ := by
    apply Integrable.mono hAB hmeas
    filter_upwards [hmajor, hA0, hB0] with t ht hAt hBt
    simpa only [Real.norm_eq_abs, abs_mul, abs_of_nonneg hAt,
      abs_of_nonneg hBt] using ht
  have hA' : MemLp A (ENNReal.ofReal (2 : ℝ)) μ := by simpa [μ] using hA
  have hB' : MemLp B (ENNReal.ofReal (2 : ℝ)) μ := by simpa [μ] using hB
  have hHolder := integral_mul_norm_le_Lp_mul_Lq
    (μ := μ) (p := (2 : ℝ)) (q := (2 : ℝ)) (f := A) (g := B)
    (Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩) hA' hB'
  have habs : Integrable (fun t => |energyForm K t (ut t) (wt t)|) μ := hpair.abs
  have hnormprod : Integrable (fun t => |A t| * |B t|) μ := by
    simpa only [Real.norm_eq_abs, abs_mul] using hAB.abs
  constructor
  · exact hpair
  · calc
      |∫ t in I, energyForm K t (ut t) (wt t)| ≤
          ∫ t in I, |energyForm K t (ut t) (wt t)| :=
        abs_integral_le_integral_abs
      _ ≤ ∫ t in I, |A t| * |B t| := by
        apply integral_mono_ae habs hnormprod
        filter_upwards [hmajor, hA0, hB0] with t ht hAt hBt
        simpa only [abs_mul, abs_of_nonneg hAt, abs_of_nonneg hBt] using ht
      _ ≤ _ := by simpa only [Real.norm_eq_abs, μ] using hHolder

/-- Linearity in a difference of supported tests holds for a local-energy
first input; the first input need not have full-space `Hˢ` energy. -/
theorem localEnergy_testPair_difference {s «λ» Λ : ℝ} {K : Kernel d}
    (hd : 0 < d) (hs : 0 < s)
    (hK : IsEllipticKernel s «λ» Λ K)
    (hlambda : 0 < «λ») (hLambda : «λ» ≤ Λ)
    (t : ℝ) (D U : Set (Space d))
    (hD : Bornology.IsBounded D) (hDmeas : MeasurableSet D)
    (hU : MeasurableSet U) (hDU : closure D ⊆ U)
    (δ : ℝ) (hδ : 0 < δ)
    (hsep : ∀ x ∈ D, ∀ y ∈ Uᶜ, δ ≤ ‖x - y‖)
    (u w₁ w₂ : Space d → ℝ)
    (hu : MemLocalEnergy s D U u)
    (hext : AEMeasurable u ((volume : Measure (Space d)).restrict Uᶜ))
    (hutail : weightedTailNorm s u < ∞)
    (hw₁ : MemHs s w₁) (hw₂ : MemHs s w₂)
    (hz₁ : ∀ᵐ x ∂(volume : Measure (Space d)).restrict Dᶜ, w₁ x = 0)
    (hz₂ : ∀ᵐ x ∂(volume : Measure (Space d)).restrict Dᶜ, w₂ x = 0) :
    energyForm K t u (w₁ + (-1 : ℝ) • w₂) =
      energyForm K t u w₁ - energyForm K t u w₂ := by
  let w : Space d → ℝ := w₁ + (-1 : ℝ) • w₂
  have hw : MemHs s w := hw₁.add s (hw₂.smul s (-1))
  have hz : ∀ᵐ x ∂(volume : Measure (Space d)).restrict Dᶜ, w x = 0 := by
    filter_upwards [hz₁, hz₂] with x h₁ h₂
    simp [w, Pi.add_apply, h₁, h₂]
  have h₁ := localEnergy_testPair_integrable hd hs hK hlambda hLambda
    t D U hD hDmeas hU hDU δ hδ hsep u w₁ hu hext hutail hw₁ hz₁
  have h₂ := localEnergy_testPair_integrable hd hs hK hlambda hLambda
    t D U hD hDmeas hU hDU δ hδ hsep u w₂ hu hext hutail hw₂ hz₂
  have hpoint : energyIntegrand K t u w =
      energyIntegrand K t u w₁ - energyIntegrand K t u w₂ := by
    funext z
    simp only [w, energyIntegrand, Pi.add_apply, Pi.smul_apply,
      Pi.sub_apply, smul_eq_mul]
    ring
  have hb := localEnergy_energyForm_eq_productIntegral hd hs hK hlambda hLambda
    t D U hD hDmeas hU hDU δ hδ hsep u w hu hext hutail hw hz
  have hb₁ := localEnergy_energyForm_eq_productIntegral hd hs hK hlambda hLambda
    t D U hD hDmeas hU hDU δ hδ hsep u w₁ hu hext hutail hw₁ hz₁
  have hb₂ := localEnergy_energyForm_eq_productIntegral hd hs hK hlambda hLambda
    t D U hD hDmeas hU hDU δ hδ hsep u w₂ hu hext hutail hw₂ hz₂
  rw [show w₁ + (-1 : ℝ) • w₂ = w from rfl, hb, hpoint]
  change (1 / 2 : ℝ) *
    (∫ z : Space d × Space d,
      energyIntegrand K t u w₁ z - energyIntegrand K t u w₂ z) = _
  rw [integral_sub h₁ h₂, hb₁, hb₂]
  ring

/-- The local-energy pairing is Lipschitz in the supported test's full `Hˢ`
norm. The coefficient is fixed before time and test functions. -/
theorem localEnergy_testPair_lipschitz {s «λ» Λ : ℝ} {K : Kernel d}
    (hd : 0 < d) (hs : 0 < s)
    (hK : IsEllipticKernel s «λ» Λ K)
    (hlambda : 0 < «λ») (hLambda : «λ» ≤ Λ)
    (D U : Set (Space d))
    (hD : Bornology.IsBounded D) (hDmeas : MeasurableSet D)
    (hU : MeasurableSet U) (hDU : closure D ⊆ U)
    (δ : ℝ) (hδ : 0 < δ)
    (hsep : ∀ x ∈ D, ∀ y ∈ Uᶜ, δ ≤ ‖x - y‖)
    (u : Space d → ℝ)
    (hu : MemLocalEnergy s D U u)
    (hext : AEMeasurable u ((volume : Measure (Space d)).restrict Uᶜ))
    (hutail : weightedTailNorm s u < ∞) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : ℝ) (w₁ w₂ : Space d → ℝ)
      (hw₁ : MemHs s w₁) (hw₂ : MemHs s w₂)
      (_hz₁ : ∀ᵐ x ∂(volume : Measure (Space d)).restrict Dᶜ, w₁ x = 0)
      (_hz₂ : ∀ᵐ x ∂(volume : Measure (Space d)).restrict Dᶜ, w₂ x = 0),
      |energyForm K t u w₁ - energyForm K t u w₂| ≤
        C * ‖Hs.ofMemHs s w₁ hw₁ - Hs.ofMemHs s w₂ hw₂‖ := by
  obtain ⟨C₁, C₂, C₃, hC₁, hC₂, hC₃, hbound⟩ :=
    localEnergy_testPair_hs_bound hd hs hK hlambda hLambda D U
      hD hDmeas hU hDU δ hδ hsep
  let C : ℝ := (Λ / 2) * (fractionalEnergy s D U u).toReal ^ (1 / 2 : ℝ) +
    Λ * C₁ * δ ^ (-2 * s) * ‖hu.2.1.toLp u‖ +
    Λ * C₂ * (weightedTailNorm s u).toReal * C₃
  have hΛ : 0 ≤ Λ := le_trans hlambda.le hLambda
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro t w₁ w₂ hw₁ hw₂ hz₁ hz₂
  let w : Space d → ℝ := w₁ + (-1 : ℝ) • w₂
  have hw : MemHs s w := hw₁.add s (hw₂.smul s (-1))
  have hz : ∀ᵐ x ∂(volume : Measure (Space d)).restrict Dᶜ, w x = 0 := by
    filter_upwards [hz₁, hz₂] with x h₁ h₂
    simp [w, Pi.add_apply, h₁, h₂]
  have hgraph : Hs.ofMemHs s w hw =
      Hs.ofMemHs s w₁ hw₁ - Hs.ofMemHs s w₂ hw₂ := by
    change Hs.ofMemHs s (w₁ + (-1 : ℝ) • w₂)
      (hw₁.add s (hw₂.smul s (-1))) = _
    rw [Hs.ofMemHs_add s w₁ ((-1 : ℝ) • w₂) hw₁ (hw₂.smul s (-1)),
      Hs.ofMemHs_smul s (-1) w₂ hw₂]
    simp [sub_eq_add_neg]
  rw [← localEnergy_testPair_difference hd hs hK hlambda hLambda t D U
    hD hDmeas hU hDU δ hδ hsep u w₁ w₂ hu hext hutail hw₁ hw₂ hz₁ hz₂,
    show w₁ + (-1 : ℝ) • w₂ = w from rfl]
  have h := hbound t u w hu hext hutail hw hz
  rw [hgraph] at h
  exact h

/-- Strong convergence of supported `Hˢ` tests passes through the local-energy
pairing, without any full-space energy assumption on its first input. -/
theorem localEnergy_testPair_tendsto {s «λ» Λ : ℝ} {K : Kernel d}
    (hd : 0 < d) (hs : 0 < s)
    (hK : IsEllipticKernel s «λ» Λ K)
    (hlambda : 0 < «λ») (hLambda : «λ» ≤ Λ)
    (t : ℝ) (D U : Set (Space d))
    (hD : Bornology.IsBounded D) (hDmeas : MeasurableSet D)
    (hU : MeasurableSet U) (hDU : closure D ⊆ U)
    (δ : ℝ) (hδ : 0 < δ)
    (hsep : ∀ x ∈ D, ∀ y ∈ Uᶜ, δ ≤ ‖x - y‖)
    (u : Space d → ℝ) (hu : MemLocalEnergy s D U u)
    (hext : AEMeasurable u ((volume : Measure (Space d)).restrict Uᶜ))
    (hutail : weightedTailNorm s u < ∞)
    {ι : Type*} (l : Filter ι) (w : ι → Space d → ℝ) (v : Space d → ℝ)
    (hw : ∀ i, MemHs s (w i)) (hv : MemHs s v)
    (hwzero : ∀ i, ∀ᵐ x ∂(volume : Measure (Space d)).restrict Dᶜ, w i x = 0)
    (hvzero : ∀ᵐ x ∂(volume : Measure (Space d)).restrict Dᶜ, v x = 0)
    (hconv : Filter.Tendsto (fun i => Hs.ofMemHs s (w i) (hw i)) l
      (nhds (Hs.ofMemHs s v hv))) :
    Filter.Tendsto (fun i => energyForm K t u (w i)) l
      (nhds (energyForm K t u v)) := by
  obtain ⟨C, _, hbound⟩ := localEnergy_testPair_lipschitz hd hs hK hlambda hLambda
    D U hD hDmeas hU hDU δ hδ hsep u hu hext hutail
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hdist := tendsto_iff_dist_tendsto_zero.mp hconv
  have hmajor := hdist.const_mul C
  simp only [mul_zero] at hmajor
  apply squeeze_zero (fun i => dist_nonneg) (fun i => ?_) hmajor
  simpa only [Real.dist_eq, dist_eq_norm, Real.norm_eq_abs] using
    hbound t (w i) v (hw i) hv (hwzero i) hvzero

end MathLeanDirichletHeatKernelBounds.Internal
