/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.FractionalPoincare

/-! Reusable mathematical consequences and concrete adapters. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.FractionalPoincare

open MeasureTheory Metric
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ENNReal

variable {d : ℕ}

/-- Zero exterior data on any subdomain of the ball obeys the annulus interaction bound. -/
theorem subdomain_annulus_kernel (hd : 0 < d) {s : ℝ}
    (hs : 0 < s) {x₀ x : Space d} {R : ℝ} (hR : 0 < R)
    (hx : x ∈ ball x₀ R) (D : Set (Space d)) (hD : MeasurableSet D)
    (hDB : D ⊆ ball x₀ R) (v : Space d → ℝ)
    (hv : v =ᵐ[(volume : Measure (Space d)).restrict Dᶜ] (fun _ => 0)) :
    0 < (volume : Measure (Space d)).real
      (ball x₀ (3 * R) \ ball x₀ (2 * R)) ∧
    ∀ᵐ y ∂(volume : Measure (Space d)).restrict
        (ball x₀ (3 * R) \ ball x₀ R),
      (v x) ^ 2 ≤ (4 * R) ^ ((d : ℝ) + 2 * s) *
        ((v x - v y) ^ 2 / ‖x - y‖ ^ ((d : ℝ) + 2 * s)) := by
  have hzero : ∀ᵐ y ∂(volume : Measure (Space d)),
      y ∈ Dᶜ → v y = 0 := (ae_restrict_iff' hD.compl).1 hv
  have hballzero : v =ᵐ[(volume : Measure (Space d)).restrict (ball x₀ R)ᶜ]
      (fun _ => 0) := by
    apply (ae_restrict_iff' measurableSet_ball.compl).2
    filter_upwards [hzero] with y hy hyball
    exact hy (fun hyD => hyball (hDB hyD))
  exact ⟨separated_annulus_volume_pos hd x₀ hR,
    zeroExterior_ball_sq_le_annulus_kernel_ae hd hs hR hx v hballzero⟩

/-- The two successive inequalities of `eq:EstimateL1toL2toHs`, including the middle term. -/
theorem paper_l1_l2_hs_chain (hd : 0 < d) {s : ℝ}
    (hs : 0 < s) (_hs1 : s < 1) (x₀ : Space d) {R : ℝ} (hR : 0 < R)
    (v : Space d → ℝ) (hv : MemHs s v)
    (hzero : v =ᵐ[(volume : Measure (Space d)).restrict (ball x₀ R)ᶜ]
      (fun _ => 0)) :
    let U := (volume : Measure (Space d)).real (ball (0 : Space d) 1)
    let C := (4 : ℝ) ^ ((d : ℝ) + 2 * s) / (((3 : ℝ) ^ d - (2 : ℝ) ^ d) * U)
    Integrable v volume ∧
    (∫ x in ball x₀ R, |v x| ∂volume) ≤
      U ^ (1 / 2 : ℝ) * R ^ ((d : ℝ) / 2) *
        (∫ x in ball x₀ R, (v x) ^ 2 ∂volume) ^ (1 / 2 : ℝ) ∧
    U ^ (1 / 2 : ℝ) * R ^ ((d : ℝ) / 2) *
        (∫ x in ball x₀ R, (v x) ^ 2 ∂volume) ^ (1 / 2 : ℝ) ≤
      (C * U) ^ (1 / 2 : ℝ) * R ^ ((d : ℝ) / 2 + s) *
        (fractionalEnergy s Set.univ Set.univ v).toReal ^ (1 / 2 : ℝ) := by
  dsimp only
  refine ⟨integrable_zeroExterior_ball x₀ hR v hv hzero,
    ball_l1_le_radius_l2 hd x₀ hR v hv, ?_⟩
  have h := mul_le_mul_of_nonneg_left
    (poincare_zeroExterior_ball_l2 hd hs x₀ hR v hv hzero)
    (mul_nonneg (Real.rpow_nonneg (unit_ball_volume_real_pos hd).le (1 / 2 : ℝ))
      (Real.rpow_nonneg hR.le ((d : ℝ) / 2)))
  have hQ : 0 ≤ (3 : ℝ) ^ d - (2 : ℝ) ^ d := by
    apply sub_nonneg.mpr
    gcongr
    norm_num
  have hC : 0 ≤ (4 : ℝ) ^ ((d : ℝ) + 2 * s) /
      (((3 : ℝ) ^ d - (2 : ℝ) ^ d) *
        (volume : Measure (Space d)).real (ball (0 : Space d) 1)) :=
    div_nonneg (Real.rpow_nonneg (by norm_num) _)
      (mul_nonneg hQ (unit_ball_volume_real_pos hd).le)
  rw [Real.mul_rpow hC (unit_ball_volume_real_pos hd).le, Real.rpow_add hR]
  convert h using 1; ring

/-- In dimension one a single positive constant works uniformly over every ball,
including the orders `s ≥ 1/2` excluded by a critical-Sobolev argument. -/
theorem one_dimensional_poincare {s : ℝ} (hs : 0 < s) (_hs1 : s < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x₀ : Space 1) (R : ℝ), 0 < R →
      ∀ v : Space 1 → ℝ,
      (MemHs s v →
        v =ᵐ[(volume : Measure (Space 1)).restrict (ball x₀ R)ᶜ] (fun _ => 0) →
        (∫ x : Space 1, (v x) ^ 2) ≤
          C * R ^ (2 * s) * (fractionalEnergy s Set.univ Set.univ v).toReal) ∧
      (MemLocalEnergy s (ball x₀ R) (ball x₀ R) v →
        R ^ (-2 * s) * (∫ x in ball x₀ R,
          (v x - (⨍ y in ball x₀ R, v y ∂volume)) ^ 2 ∂volume) ≤
          C * (fractionalEnergy s (ball x₀ R) (ball x₀ R) v).toReal) := by
  let U := (volume : Measure (Space 1)).real (ball (0 : Space 1) 1)
  let C₀ := (4 : ℝ) ^ (1 + 2 * s) / U
  let Cₘ := (2 : ℝ) ^ (1 + 2 * s) / U
  have hU : 0 < U := unit_ball_volume_real_pos (by decide : 0 < 1)
  have hC₀ : 0 < C₀ := div_pos (Real.rpow_pos_of_pos (by norm_num) _) hU
  refine ⟨max C₀ Cₘ, lt_of_lt_of_le hC₀ (le_max_left _ _), ?_⟩
  intro x₀ R hR v
  constructor
  · intro hv hz
    have h := poincare_zeroExterior_ball (by decide : 0 < 1) hs x₀ hR v hv hz
    have h' : (∫ x : Space 1, (v x) ^ 2) ≤
        C₀ * R ^ (2 * s) * (fractionalEnergy s Set.univ Set.univ v).toReal := by
      norm_num [C₀, U] at h ⊢
      exact h
    exact h'.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hR.le _))
      ENNReal.toReal_nonneg)
  · intro hv
    have h := poincare_mean_ball_scaled (by decide : 0 < 1) hs x₀ hR v hv
    have h' : R ^ (-2 * s) * (∫ x in ball x₀ R,
        (v x - (⨍ y in ball x₀ R, v y ∂volume)) ^ 2 ∂volume) ≤
        Cₘ * (fractionalEnergy s (ball x₀ R) (ball x₀ R) v).toReal := by
      simpa [Cₘ, U] using h
    exact h'.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) ENNReal.toReal_nonneg)

end MathLeanDirichletHeatKernelBounds.Internal.FractionalPoincare
