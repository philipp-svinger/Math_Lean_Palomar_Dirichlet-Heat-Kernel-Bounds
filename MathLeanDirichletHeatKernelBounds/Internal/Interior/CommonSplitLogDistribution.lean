/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathLeanDirichletHeatKernelBounds.Internal.Interior.IntegratedMeanDifferential
import MathLeanDirichletHeatKernelBounds.Internal.Interior.MonotoneMeanLevelDistribution

/-! A common split-time logarithmic distribution estimate from the actual
all-endpoints integrated mean inequality.  This is a generic real-analysis
assembly; it contains no PDE assertion. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped Interval

namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

private theorem split_log_distribution_of_drift_corrected
    {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    {a z b c C q : ℝ} (haz : a < z) (hzb : z < b) (hc : 0 < c) (hC : 0 ≤ C)
    (hq : 0 < q) (V W : ℝ → ℝ) (v : ℝ × α → ℝ) (hWz : W z = V z - C * z)
    (hfutureDistribution : ∀ r : ℝ, 0 < r →
      ((volume.restrict (Ioo z b)).prod μ) {p | W z + r < v p - C * p.1} ≤
        ENNReal.ofReal (1 / (c * r)))
    (hpastDistribution : ∀ r : ℝ, 0 < r →
      ((volume.restrict (Ioo a z)).prod μ) {p | v p - C * p.1 < W z - r} ≤
        ENNReal.ofReal (1 / (c * r))) :
    let M : ℝ := μ.real univ
    let L : ℝ := b - a
    let A : ℝ := 2 / c + 2 * C * M * L ^ 2
    ((volume.restrict (Ioo z b)).prod μ) {p | V z + q < v p} ≤ ENNReal.ofReal (A / q) ∧
    ((volume.restrict (Ioo a z)).prod μ) {p | v p < V z - q} ≤ ENNReal.ofReal (A / q) := by
  let M : ℝ := μ.real univ
  let L : ℝ := b - a
  let A : ℝ := 2 / c + 2 * C * M * L ^ 2
  let vbar : ℝ × α → ℝ := fun p => v p - C * p.1
  have hL : 0 < L := by dsimp [L]; linarith
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hboxMeasureMono {l r : ℝ} (E F : Set (ℝ × α))
      (hEF : E ∩ (Ioo l r ×ˢ univ) ⊆ F ∩ (Ioo l r ×ˢ univ)) :
      ((volume.restrict (Ioo l r)).prod μ) E ≤
        ((volume.restrict (Ioo l r)).prod μ) F := by
    let B : Set (ℝ × α) := Ioo l r ×ˢ univ
    have hB : MeasurableSet B := measurableSet_Ioo.prod MeasurableSet.univ
    calc
      _ = (volume.prod μ).restrict B E := by
        rw [Measure.restrict_prod_eq_prod_univ]
      _ = (volume.prod μ) (E ∩ B) := Measure.restrict_apply' hB
      _ ≤ (volume.prod μ) (F ∩ B) := measure_mono (by simpa [B] using hEF)
      _ = (volume.prod μ).restrict B F := (Measure.restrict_apply' hB).symm
      _ = _ := by rw [Measure.restrict_prod_eq_prod_univ]
  have hboxMass {l r : ℝ} (hlr : l < r) :
      ((volume.restrict (Ioo l r)).prod μ) (Ioo l r ×ˢ univ) =
        ENNReal.ofReal ((r - l) * M) := by
    rw [Measure.prod_prod]
    have htime : (volume.restrict (Ioo l r)) (Ioo l r) = ENNReal.ofReal (r - l) := by
      rw [Measure.restrict_apply_self, Real.volume_Ioo]
    rw [htime, ← ofReal_measureReal (μ := μ) (s := univ),
      ← ENNReal.ofReal_mul (sub_nonneg.mpr hlr.le)]
  have hAmajor : 2 / c ≤ A := by
    dsimp [A]
    exact le_add_of_nonneg_right (by positivity)
  have hsmallReal (hqsmall : q < 2 * C * L) : L * M ≤ A / q := by
    apply (le_div_iff₀ hq).2
    calc
      (L * M) * q = q * (M * L) := by ring
      _ ≤ (2 * C * L) * (M * L) :=
        mul_le_mul_of_nonneg_right hqsmall.le (mul_nonneg hM hL.le)
      _ = 2 * C * M * L ^ 2 := by ring
      _ ≤ 2 / c + 2 * C * M * L ^ 2 := le_add_of_nonneg_left (by positivity)
      _ = A := rfl
  have hlargeReal : 2 / (c * q) ≤ A / q := by
    have htwo : 2 / (c * q) = (2 / c) / q := by
      field_simp [hc.ne', hq.ne']
    rw [htwo]
    exact div_le_div_of_nonneg_right hAmajor (by positivity)
  have hhalfIdentity : 1 / (c * (q / 2)) = 2 / (c * q) := by
    field_simp [hc.ne', hq.ne']
  by_cases hlarge : 2 * C * L ≤ q
  · have hhalf : 0 < q / 2 := by positivity
    have hfutureSubset :
        {p : ℝ × α | V z + q < v p} ∩ (Ioo z b ×ˢ univ) ⊆
          {p | W z + q / 2 < vbar p} ∩ (Ioo z b ×ˢ univ) := by
      rintro p ⟨hp, ⟨ht, hx⟩⟩
      have htimeDiff : p.1 - z ≤ b - a := by linarith [ht.2, haz]
      have hdrift : C * (p.1 - z) ≤ q / 2 := by
        calc
          C * (p.1 - z) ≤ C * (b - a) := mul_le_mul_of_nonneg_left htimeDiff hC
          _ ≤ q / 2 := by linarith [hlarge]
      have hcentral : W z + q / 2 ≤ V z + q - C * p.1 := by
        rw [hWz]
        have hprod : C * p.1 - C * z = C * (p.1 - z) := by ring
        linarith [hdrift, hprod]
      have hlevel : W z + q / 2 < vbar p := by
        dsimp [vbar]
        exact lt_of_le_of_lt hcentral (sub_lt_sub_right hp (C * p.1))
      exact ⟨hlevel, ⟨ht, hx⟩⟩
    have hpastSubset :
        {p : ℝ × α | v p < V z - q} ∩ (Ioo a z ×ˢ univ) ⊆
          {p | vbar p < W z - q / 2} ∩ (Ioo a z ×ˢ univ) := by
      rintro p ⟨hp, ⟨ht, hx⟩⟩
      have htimeDiff : z - p.1 ≤ b - a := by linarith [ht.1, hzb]
      have hdrift : C * (z - p.1) ≤ q / 2 := by
        calc
          C * (z - p.1) ≤ C * (b - a) := mul_le_mul_of_nonneg_left htimeDiff hC
          _ ≤ q / 2 := by linarith [hlarge]
      have hprod : C * z - C * p.1 = C * (z - p.1) := by ring
      have hcentral : V z - q - C * p.1 ≤ W z - q / 2 := by
        rw [hWz]
        linarith [hdrift, hprod]
      have hlevel : vbar p < W z - q / 2 := by
        dsimp [vbar]
        exact lt_of_lt_of_le (sub_lt_sub_right hp (C * p.1)) hcentral
      exact ⟨hlevel, ⟨ht, hx⟩⟩
    have hfutureMove := hfutureDistribution (q / 2) hhalf
    have hpastMove := hpastDistribution (q / 2) hhalf
    constructor
    · calc
        ((volume.restrict (Ioo z b)).prod μ) {p | V z + q < v p} ≤
            ((volume.restrict (Ioo z b)).prod μ) {p | W z + q / 2 < vbar p} :=
          hboxMeasureMono _ _ hfutureSubset
        _ ≤ ENNReal.ofReal (1 / (c * (q / 2))) := hfutureMove
        _ = ENNReal.ofReal (2 / (c * q)) := by rw [hhalfIdentity]
        _ ≤ ENNReal.ofReal (A / q) := ENNReal.ofReal_le_ofReal hlargeReal
    · calc
        ((volume.restrict (Ioo a z)).prod μ) {p | v p < V z - q} ≤
            ((volume.restrict (Ioo a z)).prod μ) {p | vbar p < W z - q / 2} :=
          hboxMeasureMono _ _ hpastSubset
        _ ≤ ENNReal.ofReal (1 / (c * (q / 2))) := hpastMove
        _ = ENNReal.ofReal (2 / (c * q)) := by rw [hhalfIdentity]
        _ ≤ ENNReal.ofReal (A / q) := ENNReal.ofReal_le_ofReal hlargeReal
  · have hqsmall : q < 2 * C * L := lt_of_not_ge hlarge
    have hfutureLength : b - z ≤ L := by dsimp [L]; linarith [haz]
    have hpastLength : z - a ≤ L := by dsimp [L]; linarith [hzb]
    have hfutureCylinder :
        ((volume.restrict (Ioo z b)).prod μ) {p | V z + q < v p} ≤
          ENNReal.ofReal (L * M) := by
      calc
        _ ≤ ((volume.restrict (Ioo z b)).prod μ) (Ioo z b ×ˢ univ) :=
          hboxMeasureMono _ _ (by
            intro p hp
            exact ⟨hp.2, hp.2⟩)
        _ = ENNReal.ofReal ((b - z) * M) := hboxMass hzb
        _ ≤ ENNReal.ofReal (L * M) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hfutureLength hM)
    have hpastCylinder :
        ((volume.restrict (Ioo a z)).prod μ) {p | v p < V z - q} ≤
          ENNReal.ofReal (L * M) := by
      calc
        _ ≤ ((volume.restrict (Ioo a z)).prod μ) (Ioo a z ×ˢ univ) :=
          hboxMeasureMono _ _ (by
            intro p hp
            exact ⟨hp.2, hp.2⟩)
        _ = ENNReal.ofReal ((z - a) * M) := hboxMass haz
        _ ≤ ENNReal.ofReal (L * M) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hpastLength hM)
    have hsmallBound := ENNReal.ofReal_le_ofReal (hsmallReal hqsmall)
    exact ⟨hfutureCylinder.trans hsmallBound, hpastCylinder.trans hsmallBound⟩

/-- The same split value controls both tails.  The level constant is selected
from only the interval, drift, dissipation coefficient, and spatial measure,
before the mean, space-time function, or level is quantified. -/
theorem common_split_log_distribution
    {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    {a z b c C : ℝ} (haz : a < z) (hzb : z < b)
    (hc : 0 < c) (hC : 0 ≤ C) :
    ∃ A : ℝ, 0 < A ∧
      ∀ (V : ℝ → ℝ) (v : ℝ × α → ℝ),
        AbsolutelyContinuousOnInterval V a b →
        Measurable v →
        IntegrableOn
          (fun t => ∫ x, (v (t, x) - V t) ^ 2 ∂μ) (Ioo a b) volume →
        (∀ᵐ t ∂(volume.restrict (Ioo a b)),
          Integrable (fun x => (v (t, x) - V t) ^ 2) μ) →
        (∀ r t : ℝ, r ∈ Icc a b → t ∈ Icc a b → r ≤ t →
          V t - V r + c * (∫ s in r..t,
            ∫ x, (v (s, x) - V s) ^ 2 ∂μ) ≤ C * (t - r)) →
        ∀ q : ℝ, 0 < q →
          ((volume.restrict (Ioo z b)).prod μ)
              {p | V z + q < v p} ≤ ENNReal.ofReal (A / q) ∧
          ((volume.restrict (Ioo a z)).prod μ)
              {p | v p < V z - q} ≤ ENNReal.ofReal (A / q) := by
  classical
  let M : ℝ := μ.real univ
  let L : ℝ := b - a
  let A : ℝ := 2 / c + 2 * C * M * L ^ 2
  have hL : 0 < L := by dsimp [L]; linarith
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hA : 0 < A := by
    dsimp [A]
    positivity
  refine ⟨A, hA, ?_⟩
  intro V v hV hv hDint hSquares hmean q hq
  let D : ℝ → ℝ := fun t => ∫ x, (v (t, x) - V t) ^ 2 ∂μ
  have hab : a < b := lt_trans haz hzb
  have hDintegrable : IntegrableOn D (Ioo a b) volume := by
    simpa only [D] using hDint
  have hDnonneg : 0 ≤ᵐ[volume.restrict (Ioo a b)] D := by
    exact ae_of_all _ (fun t =>
      integral_nonneg (fun x => sq_nonneg (v (t, x) - V t)))
  -- Absolute continuity is only stated on [a,b].  Extend by zero off that
  -- closed interval to obtain the global measurability required downstream.
  let Vext : ℝ → ℝ := (Icc a b).piecewise V (fun _ => 0)
  have hVcontinuous : ContinuousOn V (Icc a b) := by
    simpa only [uIcc_of_le hab.le] using hV.continuousOn
  have hVextMeas : Measurable Vext := by
    dsimp [Vext]
    exact hVcontinuous.measurable_piecewise continuousOn_const measurableSet_Icc
  have hVextEq : Set.EqOn V Vext (uIcc a b) := by
    intro t ht
    have ht' : t ∈ Icc a b := by simpa only [uIcc_of_le hab.le] using ht
    simp [Vext, ht']
  have hVextAC : AbsolutelyContinuousOnInterval Vext a b := hV.congr hVextEq
  have hVextOn (t : ℝ) (ht : t ∈ Icc a b) : Vext t = V t := by
    simp [Vext, ht]
  have hmeanExt : ∀ r t : ℝ, r ∈ Icc a b → t ∈ Icc a b → r ≤ t →
      Vext t - Vext r + c * (∫ s in r..t, D s) ≤ C * (t - r) := by
    intro r t hr ht hrt
    simpa only [D, hVextOn t ht, hVextOn r hr] using hmean r t hr ht hrt
  let W : ℝ → ℝ := fun t => Vext t - C * t
  have hWmeas : Measurable W :=
    hVextMeas.sub (measurable_const.mul measurable_id)
  have hbase := integrated_mean_differential hab hc hC Vext D hVextAC
    hDintegrable hDnonneg hmeanExt
  have hWac : AbsolutelyContinuousOnInterval W a b := by
    simpa only [W] using hbase.1
  have hWmono : AntitoneOn W (Icc a b) := by
    simpa only [W] using hbase.2.1
  have hWderiv : ∀ᵐ t ∂(volume.restrict (Ioo a b)),
      c * D t ≤ -deriv W t := by
    simpa only [W] using hbase.2.2
  let vbar : ℝ × α → ℝ := fun p => v p - C * p.1
  have hvbar : Measurable vbar := by
    dsimp [vbar]
    exact hv.sub (measurable_const.mul measurable_fst)
  have hcenterEq (t : ℝ) (ht : t ∈ Icc a b) :
      (fun x => (vbar (t, x) - W t) ^ 2) =
        fun x => (v (t, x) - V t) ^ 2 := by
    funext x
    dsimp [vbar, W]
    rw [hVextOn t ht]
    ring
  have hvarianceIntegrable :
      ∀ᵐ t ∂(volume.restrict (Ioo a b)),
        Integrable (fun x => (vbar (t, x) - W t) ^ 2) μ := by
    filter_upwards [hSquares, ae_restrict_mem measurableSet_Ioo] with t hsq ht
    have htcc : t ∈ Icc a b := Ioo_subset_Icc_self ht
    simpa only [hcenterEq t htcc] using hsq
  have hvarianceBound :
      ∀ᵐ t ∂(volume.restrict (Ioo a b)),
        c * (∫ x, (vbar (t, x) - W t) ^ 2 ∂μ) ≤ -deriv W t := by
    filter_upwards [hWderiv, ae_restrict_mem measurableSet_Ioo] with t hderiv ht
    have htcc : t ∈ Icc a b := Ioo_subset_Icc_self ht
    have heq : (∫ x, (vbar (t, x) - W t) ^ 2 ∂μ) = D t := by
      calc
        _ = ∫ x, (v (t, x) - V t) ^ 2 ∂μ :=
          integral_congr_ae (ae_of_all μ (fun x => congrFun (hcenterEq t htcc) x))
        _ = D t := rfl
    rw [heq]
    exact hderiv
  have hfutureTime : Ioo z b ⊆ Ioo a b := by
    intro t ht
    exact ⟨lt_trans haz ht.1, ht.2⟩
  have hpastTime : Ioo a z ⊆ Ioo a b := by
    intro t ht
    exact ⟨ht.1, lt_trans ht.2 hzb⟩
  have hvarianceIntegrableFuture := hvarianceIntegrable.filter_mono
    (ae_mono (Measure.restrict_mono hfutureTime le_rfl))
  have hvarianceIntegrablePast := hvarianceIntegrable.filter_mono
    (ae_mono (Measure.restrict_mono hpastTime le_rfl))
  have hvarianceBoundFuture := hvarianceBound.filter_mono
    (ae_mono (Measure.restrict_mono hfutureTime le_rfl))
  have hvarianceBoundPast := hvarianceBound.filter_mono
    (ae_mono (Measure.restrict_mono hpastTime le_rfl))
  have hWacFuture : AbsolutelyContinuousOnInterval W z b := hWac.mono (by
    rw [uIcc_of_le hzb.le, uIcc_of_le hab.le]
    intro t ht
    exact ⟨le_trans haz.le ht.1, ht.2⟩)
  have hWacPast : AbsolutelyContinuousOnInterval W a z := hWac.mono (by
    rw [uIcc_of_le haz.le, uIcc_of_le hab.le]
    intro t ht
    exact ⟨ht.1, le_trans ht.2 hzb.le⟩)
  have hWmonoFuture : AntitoneOn W (Icc z b) := hWmono.mono (by
    intro t ht
    exact ⟨le_trans haz.le ht.1, ht.2⟩)
  have hWmonoPast : AntitoneOn W (Icc a z) := hWmono.mono (by
    intro t ht
    exact ⟨ht.1, le_trans ht.2 hzb.le⟩)
  have hfutureDistribution (r : ℝ) (hr : 0 < r) :
      ((volume.restrict (Ioo z b)).prod μ) {p | W z + r < vbar p} ≤
        ENNReal.ofReal (1 / (c * r)) := by
    have hdist := monotone_mean_level_distribution μ hzb hc hr W hWmeas
      hWacFuture hWmonoFuture vbar hvbar hvarianceIntegrableFuture hvarianceBoundFuture
    exact hdist.1
  have hpastDistribution (r : ℝ) (hr : 0 < r) :
      ((volume.restrict (Ioo a z)).prod μ) {p | vbar p < W z - r} ≤
        ENNReal.ofReal (1 / (c * r)) := by
    have hdist := monotone_mean_level_distribution μ haz hc hr W hWmeas
      hWacPast hWmonoPast vbar hvbar hvarianceIntegrablePast hvarianceBoundPast
    exact hdist.2
  have hWz : W z = V z - C * z := by
    dsimp [W]
    rw [hVextOn z ⟨haz.le, hzb.le⟩]
  exact split_log_distribution_of_drift_corrected μ haz hzb hc hC hq V W v hWz
    hfutureDistribution hpastDistribution

end MathLeanDirichletHeatKernelBounds.Internal.Interior
