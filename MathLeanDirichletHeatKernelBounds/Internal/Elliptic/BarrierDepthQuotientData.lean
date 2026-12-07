/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.BarrierQuotientSectionBound
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.CylinderAverages
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.RadialIntegrals
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.MeasureBasics

/-! Actual quotient mean and mass extracted from the fitted boundary remainder. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Metric Set
open scoped ENNReal

/-- At the positive depth radius, the same bounded remainder controls
the actual quotient mean relative to the expansion coefficient and its
spacetime oscillation about that mean. -/
theorem barrier_depth_quotient_data_of_remainder
    {d : ℕ} (hd : 0 < d) {s ε t₀ R r A b P M : ℝ}
    (hR : 0 < R) (hr : 0 < r) (hA : 0 < A) (hb : 0 < b) (hP : 0 < P) (hM : 0 ≤ M)
    (Ω : Set (Space d)) (hΩ : IsOpen Ω) (hΩc : Ωᶜ.Nonempty)
    (x₀ : Space d) (hx₀ : x₀ ∈ Ω) (hInside : ball x₀ r ⊆ Ω)
    (u : SpaceTime d → ℝ) (ψ : Space d → ℝ) (c : ℝ) :
    let I := backwardInterval s t₀ r
    let B := ball x₀ r
    let Q := I ×ˢ B
    let q (z : SpaceTime d) := u z / ψ z.2
    let a := ⨍ z in Q, q z ∂volume
    let p := (d : ℝ) + 2 * s
    let V := (volume : Measure (Space d)).real (ball 0 1)
    IntegrableOn q Q volume →
    IntegrableOn (fun x => boundaryDistance Ω x ^ (-s)) B volume →
    (∫ x in B, boundaryDistance Ω x ^ (-s)) ≤ P * r ^ ((d : ℝ) - s) →
    (∀ x ∈ B, b * boundaryDistance Ω x ^ s ≤ ψ x) →
    (∀ᵐ z ∂volume.restrict Q, |u z - c * ψ z.2| ≤ A * M * (r / R) ^ (s + ε)) →
    |a - c| ≤ (A * P / (b * V)) * M * R ^ (-(s + ε)) * r ^ ε ∧
      (∫ z in Q, |q z - a|) ≤ (2 * (A * P / b)) * M * r ^ (p - s) * (r / R) ^ (s + ε) := by
  intro I B Q q a p V hq hInt hMoment hPsi hRem
  let γ := s + ε
  let E := A * M * (r / R) ^ γ
  let G := (E / b) * (P * r ^ ((d : ℝ) - s))
  have hE : 0 ≤ E := by dsimp only [E]; positivity
  have hV : 0 < V := unit_ball_volume_real_pos hd
  have hD : Ω ∩ B = B := inter_eq_right.mpr hInside
  have hLow : ∀ x ∈ Ω ∩ B, b * boundaryDistance Ω x ^ s ≤ ψ x :=
    fun x hx => hPsi x hx.2
  have hMeanBound := barrier_quotient_average_sub_le_of_remainder hr hb hE Ω hΩ hΩc x₀ hx₀
    u ψ c (by rw [hD]; exact hq) (by rw [hD]; exact hInt) hLow
    (by rw [hD]; exact hRem)
  have hVol : (volume : Measure (Space d)).real B = r ^ (d : ℝ) * V := by
    rw [ball_volume_real_eq_radius_pow hd x₀ hr, Real.rpow_natCast]
  have hVolPos : 0 < (volume : Measure (Space d)).real B := by rw [hVol]; positivity
  have hMean : (volume : Measure (Space d)).real B * |a - c| ≤ G := by
    rw [hD] at hMeanBound
    exact hMeanBound.trans (mul_le_mul_of_nonneg_left hMoment (div_nonneg hE hb.le))
  have hRadial : r ^ γ * r ^ ((d : ℝ) - s) = r ^ (d : ℝ) * r ^ ε := by
    rw [← Real.rpow_add hr, ← Real.rpow_add hr]
    congr 1
    dsimp only [γ]
    ring
  refine ⟨?_, ?_⟩
  · apply le_of_mul_le_mul_left _ hVolPos
    refine hMean.trans_eq ?_
    change G = (volume : Measure (Space d)).real B *
      ((A * P / (b * V)) * M * R ^ (-γ) * r ^ ε)
    rw [hVol]
    calc
      G = (A * M * P / b) * R ^ (-γ) * (r ^ γ * r ^ ((d : ℝ) - s)) := by
        dsimp only [G, E]
        rw [Real.div_rpow hr.le hR.le, Real.rpow_neg hR.le, div_eq_mul_inv (r ^ γ)]
        ring
      _ = _ := by rw [hRadial]; field_simp [hb.ne', hV.ne']
  have hSections := ae_barrier_quotient_section_le_of_remainder hr hb hE Ω hΩ hΩc x₀ hx₀
    u ψ c (by rw [hD]; exact hq) (by rw [hD]; exact hInt) hLow
    (by rw [hD]; exact hRem)
  rw [hD] at hSections
  have hBound : ∀ᵐ t ∂volume.restrict I, (∫ x in B, |q (t, x) - a|) ≤ 2 * G := by
    filter_upwards [hSections] with t ht
    exact ht.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hMoment (div_nonneg hE hb.le)) (by norm_num))
  let μ := (volume : Measure ℝ).restrict I
  let ν := (volume : Measure (Space d)).restrict B
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have hProd : (volume : Measure (SpaceTime d)).restrict Q = μ.prod ν :=
    spacetime_restrict_eq_prod I B
  have hqProd : Integrable q (μ.prod ν) := hProd ▸ hq
  have hAbs : Integrable (fun z => |q z - a|) (μ.prod ν) := (hqProd.sub (integrable_const a)).abs
  have hTime : μ.real univ = r ^ (2 * s) := by
    rw [measureReal_def, Measure.restrict_apply_univ]
    change ((volume : Measure ℝ) (Ioo (t₀ - r ^ (2 * s)) t₀)).toReal = _
    rw [Real.volume_Ioo, sub_sub_cancel, ENNReal.toReal_ofReal (Real.rpow_nonneg hr.le _)]
  have hRadius : r ^ (2 * s) * r ^ ((d : ℝ) - s) = r ^ (p - s) := by
    rw [← Real.rpow_add hr]
    congr 1
    dsimp only [p]
    ring
  calc
    (∫ z in Q, |q z - a|) = ∫ t, (∫ x, |q (t, x) - a| ∂ν) ∂μ := by
      rw [hProd]
      exact integral_prod _ hAbs
    _ ≤ ∫ _t, 2 * G ∂μ := integral_mono_ae hAbs.integral_prod_left (integrable_const _) hBound
    _ = _ := by
      rw [integral_const, smul_eq_mul, hTime]
      dsimp only [G, E]
      calc
        _ = (2 * (A * P / b)) * M * (r ^ (2 * s) * r ^ ((d : ℝ) - s)) * (r / R) ^ γ := by ring
        _ = _ := by rw [hRadius]

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic

end
