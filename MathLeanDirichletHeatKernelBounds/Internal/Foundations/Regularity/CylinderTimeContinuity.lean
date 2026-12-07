/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.CylinderAverages
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.MeasureBasics
import Mathlib.Analysis.Normed.Order.Lattice
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Continuity of moving-cylinder integrals and genuine mean oscillation. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

/-- At fixed radius and spatial center the integral of actual integrable data
over the backward cylinder depends continuously on the terminal time. -/
theorem continuous_centeredCylinder_integral_time
    {d : ℕ} (s : ℝ) (x₀ : Space d) {R : ℝ} (hR : 0 < R)
    (u : SpaceTime d → ℝ) (hu : Integrable u volume) :
    Continuous (fun t => ∫ z in centeredCylinder s univ t x₀ R, u z) := by
  let B := ball x₀ R
  let g (t : ℝ) := ∫ x in B, u (t, x)
  have hU : Integrable u ((volume : Measure ℝ).prod ((volume : Measure (Space d)).restrict B)) := by
    rw [← Measure.restrict_univ (μ := (volume : Measure ℝ)), ← spacetime_restrict_eq_prod]
    exact hu.integrableOn
  have hg : Integrable g volume := hU.integral_prod_left
  let G (t : ℝ) := ∫ τ in (0 : ℝ)..t, g τ
  have hG : Continuous G := hg.continuous_primitive 0
  have hPos : 0 ≤ R ^ (2 * s) := Real.rpow_nonneg hR.le _
  have hEq (t : ℝ) : (∫ z in centeredCylinder s univ t x₀ R, u z) = G t - G (t - R ^ (2 * s)) := by
    let I := backwardInterval s t R
    have hAdj := intervalIntegral.integral_add_adjacent_intervals (f := g) (μ := volume)
      (a := (0 : ℝ)) (b := t - R ^ (2 * s)) (c := t) hg.intervalIntegrable hg.intervalIntegrable
    have hI : (∫ τ in (t - R ^ (2 * s))..t, g τ) = ∫ τ in I, g τ := by
      rw [intervalIntegral.integral_of_le (sub_le_self _ hPos), integral_Ioc_eq_integral_Ioo]
      rfl
    rw [hI] at hAdj
    have he : (∫ z in centeredCylinder s univ t x₀ R, u z) = ∫ τ in I, g τ := by
      simp only [centeredCylinder, univ_inter]
      rw [spacetime_restrict_eq_prod]
      exact integral_prod _ (by rw [← spacetime_restrict_eq_prod]; exact hu.integrableOn)
    rw [he]
    change G (t - R ^ (2 * s)) + (∫ τ in I, g τ) = G t at hAdj
    linarith only [hAdj]
  simp_rw [hEq]
  exact hG.sub (hG.comp (continuous_id.sub continuous_const))

/-- Genuine mean oscillation is continuous along terminal times whose
cylinders fit in the original finite-measure set. Only integrability on
that set is required. -/
theorem tendsto_cylinderMeanOscillation_time_of_fit
    {d : ℕ} (hd : 0 < d) (s t₀ : ℝ) (x₀ : Space d) {R : ℝ} (hR : 0 < R)
    (u : SpaceTime d → ℝ) (L : Set (SpaceTime d))
    (hL : MeasurableSet L) (hLfin : (volume : Measure (SpaceTime d)) L ≠ ∞)
    (hu : IntegrableOn u L volume) (l : Filter ℝ) (hl : l ≤ 𝓝 t₀)
    (hFit : ∀ᶠ t in l, centeredCylinder s univ t x₀ R ⊆ L)
    (hFit₀ : centeredCylinder s univ t₀ x₀ R ⊆ L) :
    Tendsto (fun t => cylinderMeanOscillation s univ t x₀ R u) l
      (𝓝 (cylinderMeanOscillation s univ t₀ x₀ R u)) := by
  let Q (t : ℝ) := centeredCylinder s (univ : Set (Space d)) t x₀ R
  let V := (volume : Measure (Space d)).real (ball 0 1)
  let P := R ^ ((d : ℝ) + 2 * s) * V
  have hP : 0 < P := mul_pos (Real.rpow_pos_of_pos hR _) (unit_ball_volume_real_pos hd)
  have hVol (t : ℝ) : (volume : Measure (SpaceTime d)) (Q t) = ENNReal.ofReal P := by
    rw [show Q t = centeredCylinder s univ t x₀ R from rfl, centeredCylinder_volume hd t x₀ R s hR,
      ← ENNReal.ofReal_toReal (measure_ball_lt_top (μ := (volume : Measure (Space d)))
        (x := 0) (r := 1)).ne, ← ENNReal.ofReal_mul (Real.rpow_nonneg hR.le _)]
    rfl
  have hReal (t : ℝ) : (volume : Measure (SpaceTime d)).real (Q t) = P := by
    rw [measureReal_def, hVol t, ENNReal.toReal_ofReal hP.le]
  have hQm (t : ℝ) : MeasurableSet (Q t) := measurableSet_centeredCylinder s MeasurableSet.univ t
    x₀ R
  let m (t : ℝ) := cylinderAverage s (univ : Set (Space d)) t x₀ R u
  have hMean (t : ℝ) : m t = P⁻¹ * ∫ z in Q t, u z := by
    dsimp only [m, cylinderAverage]
    rw [setAverage_eq, smul_eq_mul]
    rw [show (volume : Measure (SpaceTime d)).real (centeredCylinder s univ t x₀ R) = P from
      hReal t]
  have hContFixed (f : SpaceTime d → ℝ) (hf : IntegrableOn f L volume) :
      Tendsto (fun t => ∫ z in Q t, f z) l (𝓝 (∫ z in Q t₀, f z)) := by
    let F := L.indicator f
    have hF : Integrable F volume := (integrable_indicator_iff hL).2 hf
    have hCont := ((continuous_centeredCylinder_integral_time s x₀ hR F hF).continuousAt
      (x := t₀)).tendsto.mono_left hl
    have hEq (t : ℝ) (ht : Q t ⊆ L) : (∫ z in Q t, F z) = ∫ z in Q t, f z :=
      setIntegral_congr_fun (hQm t) (fun z hz => indicator_of_mem (ht hz) f)
    rw [show (∫ z in Q t₀, F z) = ∫ z in Q t₀, f z from hEq t₀ hFit₀] at hCont
    exact hCont.congr' (hFit.mono fun t ht => hEq t ht)
  have hMeanLim : Tendsto m l (𝓝 (m t₀)) := by
    rw [hMean t₀]
    exact ((hContFixed u hu).const_mul P⁻¹).congr'
      (Eventually.of_forall fun t => (hMean t).symm)
  let U (t : ℝ) := ∫ z in Q t, |u z - m t|
  let W (t : ℝ) := ∫ z in Q t, |u z - m t₀|
  let : IsFiniteMeasure ((volume : Measure (SpaceTime d)).restrict L) :=
    isFiniteMeasure_restrict.mpr hLfin
  have hF (c : ℝ) : IntegrableOn (fun z => |u z - c|) L volume :=
    (hu.sub (integrable_const c)).abs
  have hW : Tendsto W l (𝓝 (W t₀)) := hContFixed _ (hF _)
  have hBound : ∀ᶠ t in l, ‖U t - W t‖ ≤ P * |m t - m t₀| := by
    filter_upwards [hFit] with t ht
    let μ := (volume : Measure (SpaceTime d)).restrict (Q t)
    have hμ : μ univ = ENNReal.ofReal P := (Measure.restrict_apply_univ _).trans (hVol t)
    let : IsFiniteMeasure μ := ⟨hμ ▸ ENNReal.ofReal_lt_top⟩
    have htU : Integrable (fun z => |u z - m t|) μ := (hF (m t)).mono_set ht
    have htW : Integrable (fun z => |u z - m t₀|) μ := (hF (m t₀)).mono_set ht
    change ‖(∫ z, |u z - m t| ∂μ) - (∫ z, |u z - m t₀| ∂μ)‖ ≤ _
    rw [← integral_sub htU htW]
    calc
      _ ≤ ∫ z, ‖|u z - m t| - |u z - m t₀|‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ _z, |m t - m t₀| ∂μ := by
        apply integral_mono (htU.sub htW).norm (integrable_const _)
        intro z
        refine (norm_abs_sub_abs _ _).trans_eq ?_
        rw [Real.norm_eq_abs, show u z - m t - (u z - m t₀) = m t₀ - m t by ring,
          abs_sub_comm]
      _ = _ := by
        rw [integral_const, smul_eq_mul, measureReal_def, hμ, ENNReal.toReal_ofReal hP.le]
  have hmDifference : Tendsto (fun t => |m t - m t₀|) l (𝓝 0) := by
    have hConst : Tendsto (fun _ : ℝ => m t₀) l (𝓝 (m t₀)) := tendsto_const_nhds
    simpa only [sub_self, abs_zero] using (hMeanLim.sub hConst).abs
  have hDifference : Tendsto (fun t => U t - W t) l (𝓝 0) := by
    apply squeeze_zero_norm' hBound
    simpa only [mul_zero] using hmDifference.const_mul P
  have hU : Tendsto U l (𝓝 (U t₀)) := by
    simpa only [sub_add_cancel, zero_add, U, W] using hDifference.add hW
  have hOsc (t : ℝ) : cylinderMeanOscillation s univ t x₀ R u = P⁻¹ * U t := by
    unfold cylinderMeanOscillation
    rw [setAverage_eq, smul_eq_mul]
    rw [show (volume : Measure (SpaceTime d)).real (centeredCylinder s univ t x₀ R) = P from
      hReal t]
  simp_rw [hOsc]
  exact hU.const_mul _

end MathLeanDirichletHeatKernelBounds.Internal
