/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.Representatives
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Turn the cylindrical fixed-coefficient estimates into the pointwise
error at every point of the original unit cylinder. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open Filter MeasureTheory Metric Set

private theorem continuousOn_abs_le_of_ae_on_open
    {d : ℕ} {U : Set (SpaceTime d)} (hU : IsOpen U)
    (f : SpaceTime d → ℝ) (hf : ContinuousOn f U) (C : ℝ)
    (h : ∀ᵐ z ∂((volume : Measure (SpaceTime d)).restrict U), |f z| ≤ C) :
    ∀ z ∈ U, |f z| ≤ C := by
  have hc : (fun z => max (|f z|) C) =ᵐ[(volume : Measure (SpaceTime d)).restrict U]
      fun _ => C := h.mono fun _ hz => max_eq_right hz
  have hh := Measure.eqOn_open_of_ae_eq hc hU (hf.abs.sup continuousOn_const)
    continuousOn_const
  exact fun z hz => max_eq_right_iff.mp (hh hz)

/-- Small-cylinder power bounds and the full-cylinder bound give a pointwise time-space power
estimate on the unit cylinder. -/
theorem parabolic_pointwise_power_of_cylinder_bounds_exists
    {d : ℕ} {s γ r₀ : ℝ} (hs : 0 < s) (hγ : 0 < γ) (hr₀ : 0 < r₀) (hr₀₁ : r₀ ≤ 1) :
    ∃ C : ℝ, 0 < C ∧
      let Q (r : ℝ) := Ioo (-(r ^ (2 * s))) 0 ×ˢ ball (0 : Space d) r
      ∀ (f : SpaceTime d → ℝ), ContinuousOn f (Q 1) →
      ∀ N M : ℝ, 0 ≤ N → 0 ≤ M →
      (∀ᵐ z ∂((volume : Measure (SpaceTime d)).restrict (Q 1)), |f z| ≤ N) →
      (∀ r : ℝ, 0 < r → r ≤ r₀ →
        ∀ᵐ z ∂((volume : Measure (SpaceTime d)).restrict (Q r)), |f z| ≤ M * r ^ γ) →
      ∀ z ∈ Q 1, |f z| ≤ C * (N + M) * (‖z.2‖ ^ γ + |z.1| ^ (γ / (2 * s))) := by
  let ρ := r₀ / 2
  let C := (2 : ℝ) ^ γ + (ρ ^ γ)⁻¹
  have hs₂ : 0 < 2 * s := by positivity
  have hρ : 0 < ρ := div_pos hr₀ (by norm_num)
  have hρpow : 0 < ρ ^ γ := Real.rpow_pos_of_pos hρ _
  have h2pow : 0 < (2 : ℝ) ^ γ := Real.rpow_pos_of_pos (by norm_num) _
  have hC : 0 < C := add_pos h2pow (inv_pos.mpr hρpow)
  refine ⟨C, hC, ?_⟩
  intro Q f hf N M hN hM hOrig hInner z hz
  have hQ (r : ℝ) : IsOpen (Q r) := isOpen_Ioo.prod isOpen_ball
  let T := |z.1| ^ (1 / (2 * s))
  let δ := max ‖z.2‖ T
  have ht : z.1 < 0 := hz.1.2
  have hT : 0 < T := Real.rpow_pos_of_pos (abs_pos.mpr ht.ne) _
  have hδ : 0 < δ := hT.trans_le (le_max_right _ _)
  have hTime : T ^ (2 * s) = -z.1 := by
    dsimp only [T]
    rw [one_div, Real.rpow_inv_rpow (abs_nonneg _) hs₂.ne', abs_of_neg ht]
  have hTimeγ : T ^ γ = |z.1| ^ (γ / (2 * s)) := by
    dsimp only [T]
    rw [← Real.rpow_mul (abs_nonneg _), show 1 / (2 * s) * γ = γ / (2 * s) by ring]
  let S := ‖z.2‖ ^ γ + |z.1| ^ (γ / (2 * s))
  have hS : δ ^ γ ≤ S := by
    rcases le_total ‖z.2‖ T with h | h
    · change (max ‖z.2‖ T) ^ γ ≤ S
      rw [max_eq_right h, hTimeγ]
      exact le_add_of_nonneg_left (Real.rpow_nonneg (norm_nonneg _) _)
    · change (max ‖z.2‖ T) ^ γ ≤ S
      rw [max_eq_left h]
      exact le_add_of_nonneg_right (Real.rpow_nonneg (abs_nonneg _) _)
  have hS₀ : 0 ≤ S := by positivity
  have hNM : 0 ≤ N + M := add_nonneg hN hM
  by_cases hδρ : δ ≤ ρ
  · let r := 2 * δ
    have hrδ : δ < r := by dsimp only [r]; linarith only [hδ]
    have hr : 0 < r := hδ.trans hrδ
    have hre : r ≤ r₀ := by
      change δ ≤ r₀ / 2 at hδρ
      dsimp only [r]
      linarith only [hδρ]
    have hTlt : T < r := (le_max_right _ _).trans_lt hrδ
    have hTpow := Real.rpow_lt_rpow hT.le hTlt hs₂
    rw [hTime] at hTpow
    have hBall : ‖z.2‖ < r := (le_max_left _ _).trans_lt hrδ
    have hzQ : z ∈ Q r := ⟨⟨by linarith only [hTpow], ht⟩,
      mem_ball.mpr (by rwa [dist_zero_right])⟩
    have hR₁ := hre.trans hr₀₁
    have hTimeSub : r ^ (2 * s) ≤ (1 : ℝ) ^ (2 * s) :=
      Real.rpow_le_rpow hr.le hR₁ hs₂.le
    have hSub : Q r ⊆ Q 1 :=
      prod_mono (Ioo_subset_Ioo_left (neg_le_neg hTimeSub)) (ball_subset_ball hR₁)
    have hFine := continuousOn_abs_le_of_ae_on_open (hQ r) f (hf.mono hSub)
      (M * r ^ γ) (hInner r hr hre) z hzQ
    calc
      |f z| ≤ M * r ^ γ := hFine
      _ = ((2 : ℝ) ^ γ * M) * δ ^ γ := by
        dsimp only [r]
        rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hδ.le]
        ring
      _ ≤ ((2 : ℝ) ^ γ * M) * S := mul_le_mul_of_nonneg_left hS (mul_nonneg h2pow.le hM)
      _ ≤ C * (N + M) * S := mul_le_mul_of_nonneg_right
        (mul_le_mul (le_add_of_nonneg_right (inv_nonneg.mpr hρpow.le))
          (le_add_of_nonneg_left hN) hM hC.le) hS₀
  · have hCoarse := continuousOn_abs_le_of_ae_on_open (hQ 1) f hf N hOrig z hz
    have hFloor : ρ ^ γ ≤ S :=
      (Real.rpow_le_rpow hρ.le (le_of_not_ge hδρ) hγ.le).trans hS
    have hUnit : 1 ≤ (ρ ^ γ)⁻¹ * S := by
      calc
        1 = (ρ ^ γ)⁻¹ * (ρ ^ γ) := (inv_mul_cancel₀ hρpow.ne').symm
        _ ≤ _ := mul_le_mul_of_nonneg_left hFloor (inv_nonneg.mpr hρpow.le)
    calc
      |f z| ≤ N := hCoarse
      _ ≤ N + M := le_add_of_nonneg_right hM
      _ ≤ (N + M) * ((ρ ^ γ)⁻¹ * S) := le_mul_of_one_le_right hNM hUnit
      _ = (ρ ^ γ)⁻¹ * (N + M) * S := by ring
      _ ≤ C * (N + M) * S := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left h2pow.le) hNM) hS₀

end MathLeanDirichletHeatKernelBounds.Internal
