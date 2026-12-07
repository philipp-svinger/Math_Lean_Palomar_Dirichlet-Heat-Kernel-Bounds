/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Interface.Definitions
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.BoundaryDistance
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Growth bounds and a positive lower value for the rescaled elliptic barrier. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

/-- The comparison with the original boundary distance implies the required
radial bound near the boundary center. -/
theorem barrier_radial_growth_of_boundary_comparison
    {d : ℕ} {s p P a : ℝ} (hs : 0 < s) (hp : 0 ≤ p) (hP : 0 ≤ P)
    (Ω : Set (Space d)) (hOrigin : (0 : Space d) ∈ frontier Ω)
    (ψ : Space d → ℝ)
    (hZero : ∀ x ∈ ball (0 : Space d) a, x ∉ Ω → ψ x = 0)
    (hCompare : ∀ x ∈ Ω ∩ ball (0 : Space d) a,
      p * boundaryDistance Ω x ^ s ≤ ψ x ∧ ψ x ≤ P * boundaryDistance Ω x ^ s) :
    ∀ x ∈ ball (0 : Space d) a, |ψ x| ≤ P * ‖x‖ ^ s := by
  intro x hx
  by_cases hxΩ : x ∈ Ω
  · obtain ⟨hψ₀, hψ⟩ := hCompare x ⟨hxΩ, hx⟩
    have hD := boundaryDistance_nonneg Ω x
    have hD₀ : boundaryDistance Ω x ≤ ‖x‖ := by
      simpa only [boundaryDistance_zero_of_frontier hOrigin, zero_add, dist_zero_right]
        using boundaryDistance_le_add_dist Ω x 0
    rw [abs_of_nonneg ((mul_nonneg hp (Real.rpow_nonneg hD _)).trans hψ₀)]
    exact hψ.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hD hD₀ hs.le) hP)
  · rw [hZero x hx hxΩ, abs_zero]
    exact mul_nonneg hP (Real.rpow_nonneg (norm_nonneg _) _)

/-- The literal barrier dilation has order (s) growth all the way to
infinity, under the source upper comparison near the fixed origin
and the global bounded amplitude. -/
theorem barrier_dilation_ae_power_growth
    {d : ℕ} {s P a : ℝ} (hs : 0 < s) (hP : 0 ≤ P) (ha : 0 < a)
    (ψ : Space d → ℝ)
    (hBound : ∀ᵐ x ∂(volume : Measure (Space d)), |ψ x| ≤ 1)
    (hNear : ∀ x ∈ ball (0 : Space d) a, |ψ x| ≤ P * ‖x‖ ^ s)
    (r : ℝ) (hr : 0 < r) :
    ∀ᵐ x ∂(volume : Measure (Space d)),
      |ψ (r • x) / r ^ s| ≤ (P + (a ^ s)⁻¹) * ‖x‖ ^ s := by
  have hrP : 0 < r ^ s := Real.rpow_pos_of_pos hr _
  have haP : 0 < a ^ s := Real.rpow_pos_of_pos ha _
  have hP₁ : P ≤ P + (a ^ s)⁻¹ := le_add_of_nonneg_right (inv_nonneg.mpr haP.le)
  have hP₂ : (a ^ s)⁻¹ ≤ P + (a ^ s)⁻¹ := le_add_of_nonneg_left hP
  have hScale := Measure.quasiMeasurePreserving_smul (volume : Measure (Space d)) hr.ne'
  filter_upwards [hScale.ae hBound] with x hx
  have hnorm : ‖r • x‖ = r * ‖x‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr]
  have hpow : ‖r • x‖ ^ s = r ^ s * ‖x‖ ^ s := by
    rw [hnorm, Real.mul_rpow hr.le (norm_nonneg _)]
  rw [abs_div, abs_of_pos hrP]
  apply (div_le_iff₀ hrP).2
  by_cases hIn : r • x ∈ ball (0 : Space d) a
  · calc
      _ ≤ P * ‖r • x‖ ^ s := hNear (r • x) hIn
      _ = (P * ‖x‖ ^ s) * r ^ s := by rw [hpow]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hP₁ (Real.rpow_nonneg (norm_nonneg _) _)) hrP.le
  · have hpowA := Real.rpow_le_rpow ha.le (not_lt.mp
        (fun h => hIn (mem_ball_zero_iff.mpr h))) hs.le
    calc
      _ ≤ 1 := hx
      _ = (a ^ s)⁻¹ * a ^ s := (inv_mul_cancel₀ haP.ne').symm
      _ ≤ (a ^ s)⁻¹ * ‖r • x‖ ^ s := mul_le_mul_of_nonneg_left hpowA (inv_nonneg.mpr haP.le)
      _ = ((a ^ s)⁻¹ * ‖x‖ ^ s) * r ^ s := by rw [hpow]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hP₂ (Real.rpow_nonneg (norm_nonneg _) _)) hrP.le

/-- A uniform positive lower tail of values on each original small ball
survives the actual normalized dilation and uniform convergence on the closed unit ball. -/
theorem barrier_dilation_limit_has_positive_value
    {d : ℕ} {s m a : ℝ} (hm : 0 < m) (ha : 0 < a)
    (r : ℕ → ℝ) (hr : ∀ n, 0 < r n)
    (ψ : ℕ → Space d → ℝ) (φ : Space d → ℝ)
    (hMass : ∀ᶠ n in atTop, ∃ A : Set (Space d),
      MeasurableSet A ∧ A ⊆ ball (0 : Space d) (r n) ∧
      a * r n ^ (d : ℝ) ≤ (volume : Measure (Space d)).real A ∧
      ∀ᵐ x ∂((volume : Measure (Space d)).restrict A), m * r n ^ s ≤ ψ n x)
    (hConverge : TendstoUniformlyOn (fun n x => ψ n (r n • x) / r n ^ s) φ atTop
      (closedBall (0 : Space d) 1)) :
    ∃ x : Space d, x ∈ ball (0 : Space d) 1 ∧ 0 < φ x := by
  have hClose := Metric.tendstoUniformlyOn_iff.mp hConverge (m / 2) (half_pos hm)
  obtain ⟨n, hnMass, hnClose⟩ := (hMass.and hClose).exists
  obtain ⟨A, hA, hSub, hVol, hBelow⟩ := hnMass
  have hPos : 0 < (volume : Measure (Space d)).real A :=
    (mul_pos ha (Real.rpow_pos_of_pos (hr n) _)).trans_le hVol
  have hApos : (volume : Measure (Space d)) A ≠ 0 := by
    intro he
    simp [measureReal_def, he] at hPos
  let : (ae ((volume : Measure (Space d)).restrict A)).NeBot :=
    ae_neBot.mpr (by intro he; exact hApos (by
      have h := congrArg (fun μ : Measure (Space d) => μ univ) he
      simpa only [Measure.restrict_apply_univ, FunLike.coe_zero, Pi.zero_apply] using h))
  obtain ⟨y, hy, hY⟩ := ((ae_restrict_mem hA).and hBelow).exists
  let x : Space d := (r n)⁻¹ • y
  have hx : x ∈ ball (0 : Space d) 1 := by
    apply mem_ball_zero_iff.mpr
    have hynorm := mem_ball_zero_iff.mp (hSub hy)
    change ‖(r n)⁻¹ • y‖ < 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hr n))]
    exact (mul_lt_mul_of_pos_left hynorm (inv_pos.mpr (hr n))).trans_le
      (inv_mul_cancel₀ (hr n).ne').le
  have hScale : r n • x = y := by
    simp only [x, smul_smul, mul_inv_cancel₀ (hr n).ne', one_smul]
  have hValue : m ≤ ψ n (r n • x) / r n ^ s := by
    rw [hScale]
    exact (le_div_iff₀ (Real.rpow_pos_of_pos (hr n) _)).mpr hY
  have hError := hnClose x (ball_subset_closedBall hx)
  rw [Real.dist_eq] at hError
  refine ⟨x, hx, ?_⟩
  linarith only [(abs_lt.mp hError).1, hValue, hm]

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic
