/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Integral.Prod
import MathLeanDirichletHeatKernelBounds.Internal.Interior.RiccatiDissipation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! A real-variable moving-threshold distribution estimate from an actual
absolutely continuous monotone mean and its differential variance bound. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal Interval

namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

private theorem measure_sq_threshold_le {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (f : α → ℝ) (hf : Measurable f) {d : ℝ} (hd : 0 < d)
    (hfi : Integrable (fun x => f x ^ 2) μ) (E : Set α)
    (hE_sq : ∀ x ∈ E, d ^ 2 ≤ f x ^ 2) :
    μ E ≤ ENNReal.ofReal ((∫ x, f x ^ 2 ∂μ) / d ^ 2) := by
  let ε : ℝ≥0∞ := ENNReal.ofReal (d ^ 2)
  let g : α → ℝ≥0∞ := fun x => ENNReal.ofReal (f x ^ 2)
  have hε0 : ε ≠ 0 := ne_of_gt (ENNReal.ofReal_pos.mpr (sq_pos_of_pos hd))
  have hεtop : ε ≠ ∞ := ENNReal.ofReal_ne_top
  have hg : Measurable g := (hf.pow_const 2).ennreal_ofReal
  have hfSqNonneg : 0 ≤ᵐ[μ] (fun x => f x ^ 2) :=
    ae_of_all _ (fun x => sq_nonneg (f x))
  have hlin : ENNReal.ofReal (∫ x, f x ^ 2 ∂μ) =
      ∫⁻ x, g x ∂μ :=
    ofReal_integral_eq_lintegral_ofReal hfi hfSqNonneg
  have hsubset : E ⊆ {x | ε ≤ g x} := by
    intro x hx
    dsimp [ε, g]
    exact ENNReal.ofReal_le_ofReal (hE_sq x hx)
  have hmarkov : μ E ≤ ENNReal.ofReal (∫ x, f x ^ 2 ∂μ) / ε := by
    calc
      μ E ≤ μ {x | ε ≤ g x} := measure_mono hsubset
      _ ≤ (∫⁻ x, g x ∂μ) / ε :=
        meas_ge_le_lintegral_div hg.aemeasurable hε0 hεtop
      _ = ENNReal.ofReal (∫ x, f x ^ 2 ∂μ) / ε := by rw [← hlin]
  calc
    μ E ≤ ENNReal.ofReal (∫ x, f x ^ 2 ∂μ) / ε := hmarkov
    _ = ENNReal.ofReal ((∫ x, f x ^ 2 ∂μ) / d ^ 2) := by
      dsimp [ε]
      rw [← ENNReal.ofReal_div_of_pos (sq_pos_of_pos hd)]

private theorem variance_density_le {c d variance dissipation : ℝ}
    (hc : 0 < c) (hd : 0 < d) (hvar : c * variance ≤ dissipation) :
    variance / d ^ 2 ≤ (1 / c) * (dissipation / d ^ 2) := by
  have hscaled : variance ≤ dissipation / c := by
    rw [le_div_iff₀ hc]
    calc
      variance * c = c * variance := mul_comm _ _
      _ ≤ dissipation := hvar
  calc
    variance / d ^ 2 ≤ (dissipation / c) / d ^ 2 :=
      div_le_div_of_nonneg_right hscaled (sq_nonneg d)
    _ = (1 / c) * (dissipation / d ^ 2) := by
      field_simp [hc.ne', ne_of_gt hd]

private theorem scaled_interval_lintegral_le {a b c q : ℝ}
    (hab : a < b) (hc : 0 < c) (hq : 0 < q) (f : ℝ → ℝ)
    (hfint : IntervalIntegrable f volume a b)
    (hfbound : (∫ t in a..b, f t) ≤ 1 / q)
    (hfnonneg : 0 ≤ᵐ[volume.restrict (Ioo a b)] (fun t => (1 / c) * f t)) :
    (∫⁻ t, ENNReal.ofReal ((1 / c) * f t) ∂volume.restrict (Ioo a b)) ≤
      ENNReal.ofReal (1 / (c * q)) := by
  let ν : Measure ℝ := volume.restrict (Ioo a b)
  have hscaledInterval : IntervalIntegrable (fun t => (1 / c) * f t) volume a b :=
    hfint.const_mul (1 / c)
  have hscaledInt : Integrable (fun t => (1 / c) * f t) ν := by
    exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).mp hscaledInterval
  have hreal : (∫ t, (1 / c) * f t ∂ν) ≤ 1 / (c * q) := by
    rw [integral_const_mul]
    have hrel : (∫ t, f t ∂ν) = ∫ t in a..b, f t := by
      simp only [ν, intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo]
    rw [hrel]
    calc
      (1 / c) * (∫ t in a..b, f t) ≤ (1 / c) * (1 / q) :=
        mul_le_mul_of_nonneg_left hfbound (by positivity)
      _ = 1 / (c * q) := by field_simp [hc.ne', hq.ne']
  rw [← ofReal_integral_eq_lintegral_ofReal hscaledInt hfnonneg]
  exact ENNReal.ofReal_le_ofReal hreal

/-- Both moving-threshold level distributions follow from a measurable
space-time function whose spatial variance controls the derivative of an
absolutely continuous antitone mean. The spatial square is assumed genuinely
integrable for almost every time, so its Bochner integral cannot use the
nonintegrable zero fallback. -/
theorem monotone_mean_level_distribution
    {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    {a b c q : ℝ} (hab : a < b) (hc : 0 < c) (hq : 0 < q)
    (W : ℝ → ℝ) (hWmeas : Measurable W)
    (hWac : AbsolutelyContinuousOnInterval W a b)
    (hWmono : AntitoneOn W (Icc a b))
    (v : ℝ × α → ℝ) (hv : Measurable v)
    (hvarianceIntegrable : ∀ᵐ t ∂volume.restrict (Ioo a b),
      Integrable (fun x => (v (t, x) - W t) ^ 2) μ)
    (hvarianceBound : ∀ᵐ t ∂volume.restrict (Ioo a b),
      c * (∫ x, (v (t, x) - W t) ^ 2 ∂μ) ≤ -deriv W t) :
    ((volume.restrict (Ioo a b)).prod μ) {z | W a + q < v z} ≤
      ENNReal.ofReal (1 / (c * q)) ∧
    ((volume.restrict (Ioo a b)).prod μ) {z | v z < W b - q} ≤
      ENNReal.ofReal (1 / (c * q)) := by
  let ν : Measure ℝ := volume.restrict (Ioo a b)
  let Fplus : ℝ → ℝ := riccatiDissipationPlus q a W
  let Fminus : ℝ → ℝ := riccatiDissipationMinus q b W
  have hRiccati := antitone_reciprocal_dissipation_identity hab W hWac hWmono hq
  rcases hRiccati with
    ⟨hFplusInt, hFminusInt, _, _, _, hFplusLe, _, hFminusLe⟩
  have hderivNonpos : ∀ᵐ t ∂ν, deriv W t ≤ 0 := by
    filter_upwards [hvarianceBound] with t hbound
    have hvarNonneg : 0 ≤ ∫ x, (v (t, x) - W t) ^ 2 ∂μ :=
      integral_nonneg (fun x => sq_nonneg _)
    have : 0 ≤ c * (∫ x, (v (t, x) - W t) ^ 2 ∂μ) := mul_nonneg hc.le hvarNonneg
    linarith
  have hFplusNonnegAE : 0 ≤ᵐ[ν] Fplus := by
    filter_upwards [hderivNonpos] with t ht
    dsimp [Fplus, riccatiDissipationPlus]
    exact div_nonneg (by linarith) (sq_nonneg _)
  have hFminusNonnegAE : 0 ≤ᵐ[ν] Fminus := by
    filter_upwards [hderivNonpos] with t ht
    dsimp [Fminus, riccatiDissipationMinus]
    exact div_nonneg (by linarith) (sq_nonneg _)
  have hscaledPlusNonneg : 0 ≤ᵐ[ν] (fun t => (1 / c) * Fplus t) :=
    hFplusNonnegAE.mono (fun _ ht => mul_nonneg (by positivity) ht)
  have hscaledMinusNonneg : 0 ≤ᵐ[ν] (fun t => (1 / c) * Fminus t) :=
    hFminusNonnegAE.mono (fun _ ht => mul_nonneg (by positivity) ht)
  have htimePlus := scaled_interval_lintegral_le hab hc hq Fplus hFplusInt hFplusLe
    hscaledPlusNonneg
  have htimeMinus := scaled_interval_lintegral_le hab hc hq Fminus hFminusInt hFminusLe
    hscaledMinusNonneg
  have hupperMeas : MeasurableSet {z : ℝ × α | W a + q < v z} :=
    measurableSet_lt measurable_const hv
  have hlowerMeas : MeasurableSet {z : ℝ × α | v z < W b - q} :=
    measurableSet_lt hv measurable_const
  have hupperFiber :
      (fun t => μ (Prod.mk t ⁻¹' {z : ℝ × α | W a + q < v z})) ≤ᵐ[ν]
        (fun t => ENNReal.ofReal ((1 / c) * Fplus t)) := by
    filter_upwards [hvarianceIntegrable, hvarianceBound,
      ae_restrict_mem measurableSet_Ioo] with t hInt hbound ht
    have htcc : t ∈ Icc a b := ⟨ht.1.le, ht.2.le⟩
    have haI : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
    have hWa : W t ≤ W a := hWmono haI htcc ht.1.le
    have hd : 0 < q + (W a - W t) := by
      have hgap : 0 ≤ W a - W t := sub_nonneg.mpr hWa
      linarith
    have hvt : Measurable (fun x => v (t, x)) :=
      hv.comp (measurable_const.prodMk measurable_id)
    have hWfiber : Measurable (fun _ : α => W t) := hWmeas.comp measurable_const
    have hcenter : Measurable (fun x => v (t, x) - W t) := hvt.sub hWfiber
    let E : Set α := {x | W a + q < v (t, x)}
    have hEsq : ∀ x ∈ E, (q + (W a - W t)) ^ 2 ≤ (v (t, x) - W t) ^ 2 := by
      intro x hx
      have hstrict : q + (W a - W t) < v (t, x) - W t := by
        dsimp [E] at hx
        linarith
      exact (sq_le_sq₀ hd.le (le_trans hd.le hstrict.le)).2 hstrict.le
    have hmarkov := measure_sq_threshold_le μ (fun x => v (t, x) - W t) hcenter
      (d := q + (W a - W t)) hd hInt E hEsq
    have hscaled :
        (∫ x, (v (t, x) - W t) ^ 2 ∂μ) / (q + (W a - W t)) ^ 2 ≤
          (1 / c) * Fplus t := by
      have hbase := variance_density_le hc hd hbound
      simpa [Fplus, riccatiDissipationPlus] using hbase
    have hfiber : μ E ≤ ENNReal.ofReal ((1 / c) * Fplus t) := by
      exact hmarkov.trans (ENNReal.ofReal_le_ofReal hscaled)
    simpa [E] using hfiber
  have hlowerFiber :
      (fun t => μ (Prod.mk t ⁻¹' {z : ℝ × α | v z < W b - q})) ≤ᵐ[ν]
        (fun t => ENNReal.ofReal ((1 / c) * Fminus t)) := by
    filter_upwards [hvarianceIntegrable, hvarianceBound,
      ae_restrict_mem measurableSet_Ioo] with t hInt hbound ht
    have htcc : t ∈ Icc a b := ⟨ht.1.le, ht.2.le⟩
    have hbI : b ∈ Icc a b := ⟨hab.le, le_rfl⟩
    have hWb : W b ≤ W t := hWmono htcc hbI ht.2.le
    have hd : 0 < q + (W t - W b) := by
      have hgap : 0 ≤ W t - W b := sub_nonneg.mpr hWb
      linarith
    have hvt : Measurable (fun x => v (t, x)) :=
      hv.comp (measurable_const.prodMk measurable_id)
    have hWfiber : Measurable (fun _ : α => W t) := hWmeas.comp measurable_const
    have hcenter : Measurable (fun x => v (t, x) - W t) := hvt.sub hWfiber
    let E : Set α := {x | v (t, x) < W b - q}
    have hEsq : ∀ x ∈ E, (q + (W t - W b)) ^ 2 ≤ (v (t, x) - W t) ^ 2 := by
      intro x hx
      have hstrict : q + (W t - W b) < W t - v (t, x) := by
        dsimp [E] at hx
        linarith
      have hnegSq : (q + (W t - W b)) ^ 2 ≤ (W t - v (t, x)) ^ 2 :=
        (sq_le_sq₀ hd.le (le_trans hd.le hstrict.le)).2 hstrict.le
      calc
        (q + (W t - W b)) ^ 2 ≤ (W t - v (t, x)) ^ 2 := hnegSq
        _ = (v (t, x) - W t) ^ 2 := by ring
    have hmarkov := measure_sq_threshold_le μ (fun x => v (t, x) - W t) hcenter
      (d := q + (W t - W b)) hd hInt E hEsq
    have hscaled :
        (∫ x, (v (t, x) - W t) ^ 2 ∂μ) / (q + (W t - W b)) ^ 2 ≤
          (1 / c) * Fminus t := by
      have hbase := variance_density_le hc hd hbound
      simpa [Fminus, riccatiDissipationMinus] using hbase
    have hfiber : μ E ≤ ENNReal.ofReal ((1 / c) * Fminus t) := by
      exact hmarkov.trans (ENNReal.ofReal_le_ofReal hscaled)
    simpa [E] using hfiber
  constructor
  · rw [Measure.prod_apply hupperMeas]
    exact (lintegral_mono_ae hupperFiber).trans htimePlus
  · rw [Measure.prod_apply hlowerMeas]
    exact (lintegral_mono_ae hlowerFiber).trans htimeMinus

end MathLeanDirichletHeatKernelBounds.Internal.Interior
