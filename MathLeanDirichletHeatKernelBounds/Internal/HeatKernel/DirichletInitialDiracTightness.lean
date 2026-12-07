/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.BoundaryDonorProfile
import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.WholeSpaceProfileMass
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Tightness at a fixed point for a bounded-domain heat-kernel section. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

open Filter MeasureTheory Metric Set
open scoped Topology

/-- The rough upper profile concentrates each nonnegative section at its
pole as the elapsed time tends to zero. Unit limiting mass gives the
pointwise Dirac trace against every continuous test on the bounded domain. -/
theorem tendsto_dirichlet_test_integral_of_mass_tendsto_one
    {d : ℕ} (hd : 0 < d) {s T C : ℝ} (hs : 0 < s) (hT : 0 < T) (hC : 0 ≤ C)
    (Ω : Set (Space d)) (hΩ : MeasurableSet Ω) (hΩb : Bornology.IsBounded Ω)
    (y : Space d) (u : ℝ → Space d → ℝ)
    (hMeas : ∀ t ∈ Ioo 0 T, AEStronglyMeasurable (u t) (volume.restrict Ω))
    (hUpper : ∀ t ∈ Ioo 0 T, ∀ x ∈ Ω,
      0 ≤ u t x ∧ u t x ≤ C * wholeSpaceHeatKernelProfile s t x y)
    (hMassBound : ∀ t ∈ Ioo 0 T, (∫ x in Ω, u t x) ≤ 1)
    (hMass : Tendsto (fun t => ∫ x in Ω, u t x) (𝓝[>] (0 : ℝ)) (𝓝 1))
    (ψ : Space d → ℝ) (hψ : Continuous ψ) :
    Tendsto (fun t => ∫ x in Ω, u t x * ψ x) (𝓝[>] (0 : ℝ)) (𝓝 (ψ y)) := by
  let μ := (volume : Measure (Space d)).restrict Ω
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hΩb.measure_lt_top.ne
  have hInt (t : ℝ) (ht : t ∈ Ioo 0 T) : Integrable (u t) μ := by
    have hDom : Integrable (fun x => C * wholeSpaceHeatKernelProfile s t x y) μ :=
      ((wholeSpaceHeatKernelProfile_integrable hd hs ht.1 y).mono_measure
        Measure.restrict_le_self).const_mul C
    refine hDom.mono' (hMeas t ht) ?_
    filter_upwards [ae_restrict_mem hΩ] with x hx
    simpa only [Real.norm_eq_abs, abs_of_nonneg (hUpper t ht x hx).1] using
      (hUpper t ht x hx).2
  let g : Space d → ℝ := fun x => ψ x - ψ y
  have hg : Continuous g := hψ.sub continuous_const
  obtain ⟨B₀, hB₀⟩ := hΩb.isCompact_closure.exists_bound_of_continuousOn hg.continuousOn
  let B := max B₀ 0
  have hB : 0 ≤ B := le_max_right _ _
  have hG (x : Space d) (hx : x ∈ Ω) : |g x| ≤ B := by
    have h : |g x| ≤ B₀ := by
      simpa only [Real.norm_eq_abs] using hB₀ x (subset_closure hx)
    exact h.trans (le_max_left _ _)
  have hIntDiff (t : ℝ) (ht : t ∈ Ioo 0 T) :
      Integrable (fun x => u t x * g x) μ := by
    refine ((hInt t ht).const_mul B).mono'
      ((hMeas t ht).mul hg.measurable.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem hΩ] with x hx
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hUpper t ht x hx).1, mul_comm B]
    exact mul_le_mul_of_nonneg_left (hG x hx) (hUpper t ht x hx).1
  have hTimes : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioo 0 T := Ioo_mem_nhdsGT hT
  have hZero :
      Tendsto (fun t => ∫ x, u t x * g x ∂μ) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨ρ, hρ, hNear⟩ := Metric.continuousAt_iff.mp hψ.continuousAt
      (ε / 2) (half_pos hε)
    let q : ℝ := (d : ℝ) + 2 * s
    have hq : 0 ≤ q := add_nonneg (Nat.cast_nonneg _) (mul_nonneg zero_le_two hs.le)
    let L : ℝ := B * C / ρ ^ q
    have hL : 0 ≤ L := div_nonneg (mul_nonneg hB hC) (Real.rpow_nonneg hρ.le _)
    have hSmall : ∀ᶠ t in 𝓝[>] (0 : ℝ), μ.real univ * (L * t) < ε / 2 := by
      have hCont : Continuous (fun t : ℝ => μ.real univ * (L * t)) :=
        continuous_const.mul (continuous_const.mul continuous_id)
      have hv : Tendsto (fun t : ℝ => μ.real univ * (L * t))
          (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        have hAt : ContinuousWithinAt (fun t : ℝ => μ.real univ * (L * t))
            (Ioi 0) 0 := hCont.continuousWithinAt
        simpa only [ContinuousWithinAt, mul_zero] using hAt
      exact hv.eventually (eventually_lt_nhds (half_pos hε))
    filter_upwards [hTimes, hSmall] with t ht htSmall
    have hA (x : Space d) (hx : x ∈ Ω) :
        |u t x * g x| ≤ (ε / 2) * u t x + L * t := by
      rw [abs_mul, abs_of_nonneg (hUpper t ht x hx).1]
      by_cases hdist : dist x y < ρ
      · have hClose : |g x| ≤ ε / 2 := by
          simpa only [g, Real.dist_eq] using (hNear hdist).le
        exact (mul_le_mul_of_nonneg_left hClose (hUpper t ht x hx).1).trans
          (by rw [mul_comm]; exact le_add_of_nonneg_right (mul_nonneg hL ht.1.le))
      · have hProfile : wholeSpaceHeatKernelProfile s t x y ≤ t / ρ ^ q := by
          rw [wholeSpaceHeatKernelProfile_eq_div_max hs ht.1, ← dist_eq_norm x y]
          have hDenom := Real.rpow_le_rpow hρ.le
            ((le_of_not_gt hdist).trans (le_max_right (t ^ (1 / (2 * s))) (dist x y))) hq
          exact div_le_div_of_nonneg_left ht.1.le (Real.rpow_pos_of_pos hρ q) hDenom
        have hAway : u t x ≤ C * (t / ρ ^ q) :=
          (hUpper t ht x hx).2.trans (mul_le_mul_of_nonneg_left hProfile hC)
        calc
          u t x * |g x| ≤ (C * (t / ρ ^ q)) * B :=
            mul_le_mul hAway (hG x hx) (abs_nonneg _) ((hUpper t ht x hx).1.trans hAway)
          _ = L * t := by dsimp only [L]; ring
          _ ≤ _ := le_add_of_nonneg_left (mul_nonneg (half_pos hε).le (hUpper t ht x hx).1)
    have hMu := hInt t ht
    have hConst : Integrable (fun _ : Space d => L * t) μ := integrable_const _
    have hLe := integral_mono_ae (hIntDiff t ht).abs
      ((hMu.const_mul (ε / 2)).add hConst) (by
        filter_upwards [ae_restrict_mem hΩ] with x hx
        exact hA x hx)
    have hMass₁ : (∫ x, u t x ∂μ) ≤ 1 := hMassBound t ht
    change (∫ x, |u t x * g x| ∂μ) ≤ ∫ x, (ε / 2) * u t x + L * t ∂μ at hLe
    rw [integral_add (hMu.const_mul (ε / 2)) hConst, integral_const_mul,
      integral_const, smul_eq_mul] at hLe
    rw [Real.dist_eq, sub_zero]
    calc
      _ ≤ ∫ x, |u t x * g x| ∂μ := abs_integral_le_integral_abs
      _ ≤ (ε / 2) * (∫ x, u t x ∂μ) + μ.real univ * (L * t) := hLe
      _ ≤ ε / 2 + μ.real univ * (L * t) :=
        add_le_add (mul_le_of_le_one_right (half_pos hε).le hMass₁) le_rfl
      _ < ε := by linarith only [htSmall]
  have hψLimit : Tendsto (fun _ : ℝ => ψ y) (𝓝[>] (0 : ℝ)) (𝓝 (ψ y)) :=
    tendsto_const_nhds
  have hSum := hZero.add (hMass.mul hψLimit)
  have hEq : (fun t => (∫ x, u t x * g x ∂μ) + (∫ x, u t x ∂μ) * ψ y)
      =ᶠ[𝓝[>] (0 : ℝ)] fun t => ∫ x, u t x * ψ x ∂μ := by
    filter_upwards [hTimes] with t ht
    rw [← integral_mul_const, ← integral_add (hIntDiff t ht) ((hInt t ht).mul_const _)]
    apply integral_congr_ae
    filter_upwards [] with x
    dsimp only [g]
    ring
  simpa only [one_mul, zero_add] using hSum.congr' hEq

end MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

end
