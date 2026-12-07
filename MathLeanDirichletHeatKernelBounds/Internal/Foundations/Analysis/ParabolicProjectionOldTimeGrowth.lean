/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.ParabolicProjectionCoefficientEnvelope

import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.MeasureBasics
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Residual growth at all spatial radii, restricted to the actual original
time strip. This does not construct an ancient-time extension. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open MeasureTheory Set Metric
open scoped ENNReal

/-- A strict larger-scale envelope and the original global spatial bounds
of the solution and polynomial growth of the barrier control the fixed-base
residual on every cylinder intersected with its actual old-time strip.
The constant is chosen before the profile and scale data. -/
theorem parabolic_projection_old_time_growth_of_barrier_growth_exists
    {d : ℕ} (hd : 0 < d) {s ε P m a B : ℝ}
    (hs : 0 < s) (hε : 0 < ε) (hP : 0 < P) (hm : 0 < m) (ha : 0 < a)
    (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (u : SpaceTime d → ℝ),
        MemLp u 2 ((volume : Measure (SpaceTime d)).restrict
          (Ioo (-1) 0 ×ˢ ball (0 : Space d) 1)) →
        (∀ᵐ z ∂((volume : Measure (SpaceTime d)).restrict
          (Ioo (-1) 0 ×ˢ (univ : Set (Space d)))), |u z| ≤ 1) →
      ∀ (ψ : Space d → ℝ),
        MemLp ψ 2 ((volume : Measure (Space d)).restrict
          (ball (0 : Space d) 1)) →
        (∀ᵐ x ∂(volume : Measure (Space d)), |ψ x| ≤ B * (1 + ‖x‖ ^ s)) →
      (∀ ρ : ℝ, 0 < ρ → ρ < 1 →
        (∀ᵐ x ∂((volume : Measure (Space d)).restrict
          (ball (0 : Space d) ρ)), |ψ x| ≤ P * ρ ^ s) ∧
        ∃ A : Set (Space d), MeasurableSet A ∧
          A ⊆ ball (0 : Space d) ρ ∧
          a * ρ ^ (d : ℝ) ≤ (volume : Measure (Space d)).real A ∧
          (∀ᵐ x ∂((volume : Measure (Space d)).restrict A),
            m * ρ ^ s ≤ ψ x)) →
      ∀ {r : ℝ}, 0 < r → r ≤ 1 / 8 →
      ∀ T : ℝ, 1 ≤ T →
      (∀ ρ : ℝ, r < ρ → ρ < 1 →
        ∀ᵐ z ∂((volume : Measure (SpaceTime d)).restrict
          (Ioo (-(ρ ^ (2 * s))) 0 ×ˢ ball (0 : Space d) ρ)),
          |u z -
            ((∫ t in Ioo (-(ρ ^ (2 * s))) 0,
                ∫ x in ball (0 : Space d) ρ, u (t, x) * ψ x) /
              (ρ ^ (2 * s) *
                ∫ x in ball (0 : Space d) ρ, ψ x ^ 2)) * ψ z.2| ≤
            T * ρ ^ (s + ε)) →
      ∀ R : ℝ, 1 ≤ R →
        ∀ᵐ z ∂((volume : Measure (SpaceTime d)).restrict
          ((Ioo (-((r * R) ^ (2 * s))) 0 ∩ Ioo (-1) 0) ×ˢ
            ball (0 : Space d) (r * R))),
          |u z -
            ((∫ t in Ioo (-(r ^ (2 * s))) 0,
                ∫ x in ball (0 : Space d) r, u (t, x) * ψ x) /
              (r ^ (2 * s) *
                ∫ x in ball (0 : Space d) r, ψ x ^ 2)) * ψ z.2| ≤
            C * T * (r * R) ^ (s + ε) := by
  obtain ⟨Cnear, hCnear, hnear⟩ :=
    parabolic_projection_strict_envelope_local_growth_exists hd hs hε hP hm ha
  obtain ⟨Cq, hCq, hcoefficient⟩ :=
    parabolic_projection_base_coefficient_bound_exists hd hs hε hP hm ha
  let γ : ℝ := s + ε
  let Cfar : ℝ := 8 ^ γ + Cq * (B * (8 ^ γ + 8 ^ ε))
  let C : ℝ := Cnear + Cfar
  have hCfar : 0 < Cfar := by
    dsimp [Cfar]
    exact add_pos_of_pos_of_nonneg (Real.rpow_pos_of_pos (by norm_num) γ) (by positivity)
  refine ⟨C, add_pos hCnear hCfar, ?_⟩
  intro u hu huGlobal ψ hψ hψGlobal hgeom r hr hrSmall T hT hEnvelope R hR
  have hT0 : 0 ≤ T := le_trans (by norm_num) hT
  let ρ : ℝ := r * R
  let Q : ℝ → Set (SpaceTime d) := fun q =>
    Ioo (-(q ^ (2 * s))) 0 ×ˢ ball (0 : Space d) q
  let W : Set (SpaceTime d) :=
    (Ioo (-(ρ ^ (2 * s))) 0 ∩ Ioo (-1) 0) ×ˢ ball (0 : Space d) ρ
  let q : ℝ :=
    (∫ t in Ioo (-(r ^ (2 * s))) 0,
      ∫ x in ball (0 : Space d) r, u (t, x) * ψ x) /
      (r ^ (2 * s) * ∫ x in ball (0 : Space d) r, ψ x ^ 2)
  have huUnit : ∀ᵐ z ∂((volume : Measure (SpaceTime d)).restrict
      (Ioo (-1) 0 ×ˢ ball (0 : Space d) 1)), |u z| ≤ 1 :=
    ae_restrict_of_ae_restrict_of_subset
      (by intro z hz; exact ⟨hz.1, mem_univ _⟩) huGlobal
  have hq : |q| ≤ Cq * T := by
    simpa only [q] using
      hcoefficient u hu huUnit ψ hψ hgeom hr hrSmall T hT hEnvelope
  have hρ : 0 < ρ := mul_pos hr (lt_of_lt_of_le zero_lt_one hR)
  have hγ : 0 < γ := add_pos hs hε
  have hργ : 0 ≤ ρ ^ γ := (Real.rpow_pos_of_pos hρ γ).le
  change ∀ᵐ z ∂((volume : Measure (SpaceTime d)).restrict W),
    |u z - q * ψ z.2| ≤ C * T * ρ ^ γ
  by_cases hsmall : ρ ≤ 1 / 8
  · have hlocal : ∀ᵐ z ∂((volume : Measure (SpaceTime d)).restrict (Q ρ)),
        |u z - q * ψ z.2| ≤ Cnear * T * ρ ^ γ := by
      simpa only [Q, q, ρ, γ] using
        hnear u hu ψ hψ hgeom hr hR hsmall T hT0 hEnvelope
    have hWQ : W ⊆ Q ρ := by
      intro z hz
      exact ⟨hz.1.1, hz.2⟩
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hWQ hlocal] with z hz
    exact hz.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (show Cnear ≤ C from le_add_of_nonneg_right hCfar.le) hT0) hργ)
  · have hlarge : (1 : ℝ) / 8 ≤ ρ := (lt_of_not_ge hsmall).le
    have hscale (α : ℝ) (hα : 0 ≤ α) : 1 ≤ (8 : ℝ) ^ α * ρ ^ α := by
      rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 8) hρ.le]
      exact Real.one_le_rpow (by linarith) hα
    have hone : 1 ≤ (8 : ℝ) ^ γ * ρ ^ γ := hscale γ hγ.le
    have hsPower : ρ ^ s ≤ (8 : ℝ) ^ ε * ρ ^ γ := by
      calc
        ρ ^ s ≤ ρ ^ s * ((8 : ℝ) ^ ε * ρ ^ ε) :=
          le_mul_of_one_le_right (Real.rpow_nonneg hρ.le s) (hscale ε hε.le)
        _ = (8 : ℝ) ^ ε * ρ ^ γ := by
          rw [show γ = s + ε from rfl, Real.rpow_add hρ]
          ring
    have hbarrierScale :
        B * (1 + ρ ^ s) ≤ B * ((8 : ℝ) ^ γ + (8 : ℝ) ^ ε) * ρ ^ γ := by
      calc
        B * (1 + ρ ^ s) ≤ B * ((8 : ℝ) ^ γ * ρ ^ γ + (8 : ℝ) ^ ε * ρ ^ γ) :=
          mul_le_mul_of_nonneg_left (add_le_add hone hsPower) hB
        _ = B * ((8 : ℝ) ^ γ + (8 : ℝ) ^ ε) * ρ ^ γ := by ring
    have hWstrip : W ⊆ Ioo (-1) 0 ×ˢ (univ : Set (Space d)) := by
      intro z hz
      exact ⟨hz.1.2, mem_univ _⟩
    have huW : ∀ᵐ z ∂((volume : Measure (SpaceTime d)).restrict W), |u z| ≤ 1 :=
      ae_restrict_of_ae_restrict_of_subset hWstrip huGlobal
    have hψBall : ∀ᵐ x ∂((volume : Measure (Space d)).restrict
        (ball (0 : Space d) ρ)), |ψ x| ≤ B * (1 + ρ ^ s) := by
      filter_upwards [ae_restrict_of_ae hψGlobal, ae_restrict_mem measurableSet_ball]
        with x hx hxball
      rw [mem_ball, dist_zero_right] at hxball
      have hnorm : ‖x‖ ≤ ρ := hxball.le
      exact hx.trans (mul_le_mul_of_nonneg_left
        (add_le_add_right (Real.rpow_le_rpow (norm_nonneg x) hnorm hs.le) 1) hB)
    have hψW : ∀ᵐ z ∂((volume : Measure (SpaceTime d)).restrict W),
        |ψ z.2| ≤ B * (1 + ρ ^ s) := by
      change ∀ᵐ z ∂((volume : Measure (SpaceTime d)).restrict
        ((Ioo (-(ρ ^ (2 * s))) 0 ∩ Ioo (-1) 0) ×ˢ ball (0 : Space d) ρ)),
        |ψ z.2| ≤ B * (1 + ρ ^ s)
      rw [spacetime_restrict_eq_prod]
      exact Measure.quasiMeasurePreserving_snd.ae hψBall
    filter_upwards [huW, hψW] with z huz hψz
    have hproduct :
        |q * ψ z.2| ≤ (Cq * T) * (B * ((8 : ℝ) ^ γ + (8 : ℝ) ^ ε) * ρ ^ γ) := by
      calc
        |q * ψ z.2| = |q| * |ψ z.2| := abs_mul _ _
        _ ≤ (Cq * T) * (B * (1 + ρ ^ s)) :=
          mul_le_mul hq hψz (abs_nonneg _) (mul_nonneg hCq.le hT0)
        _ ≤ (Cq * T) * (B * ((8 : ℝ) ^ γ + (8 : ℝ) ^ ε) * ρ ^ γ) :=
          mul_le_mul_of_nonneg_left hbarrierScale (mul_nonneg hCq.le hT0)
    have huBound : |u z| ≤ ((8 : ℝ) ^ γ * ρ ^ γ) * T :=
      huz.trans (hT.trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hone hT0))
    calc
      |u z - q * ψ z.2| ≤ |u z| + |q * ψ z.2| := by
        simpa only [sub_eq_add_neg, abs_neg] using abs_add_le (u z) (-(q * ψ z.2))
      _ ≤ ((8 : ℝ) ^ γ * ρ ^ γ) * T +
            (Cq * T) * (B * ((8 : ℝ) ^ γ + (8 : ℝ) ^ ε) * ρ ^ γ) :=
        add_le_add huBound hproduct
      _ = Cfar * T * ρ ^ γ := by dsimp [Cfar]; ring
      _ ≤ C * T * ρ ^ γ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (show Cfar ≤ C from le_add_of_nonneg_left hCnear.le) hT0) hργ

/-- The fixed-base residual growth estimate for a globally bounded barrier. -/
theorem parabolic_projection_old_time_growth_exists
    {d : ℕ} (hd : 0 < d) {s ε P m a : ℝ}
    (hs : 0 < s) (hε : 0 < ε) (hP : 0 < P) (hm : 0 < m) (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (u : SpaceTime d → ℝ),
        MemLp u 2 ((volume : Measure (SpaceTime d)).restrict
          (Ioo (-1) 0 ×ˢ ball (0 : Space d) 1)) →
        (∀ᵐ z ∂((volume : Measure (SpaceTime d)).restrict
          (Ioo (-1) 0 ×ˢ (univ : Set (Space d)))), |u z| ≤ 1) →
      ∀ (ψ : Space d → ℝ),
        MemLp ψ 2 ((volume : Measure (Space d)).restrict
          (ball (0 : Space d) 1)) →
        (∀ᵐ x ∂(volume : Measure (Space d)), |ψ x| ≤ 1) →
      (∀ ρ : ℝ, 0 < ρ → ρ < 1 →
        (∀ᵐ x ∂((volume : Measure (Space d)).restrict
          (ball (0 : Space d) ρ)), |ψ x| ≤ P * ρ ^ s) ∧
        ∃ A : Set (Space d), MeasurableSet A ∧
          A ⊆ ball (0 : Space d) ρ ∧
          a * ρ ^ (d : ℝ) ≤ (volume : Measure (Space d)).real A ∧
          (∀ᵐ x ∂((volume : Measure (Space d)).restrict A),
            m * ρ ^ s ≤ ψ x)) →
      ∀ {r : ℝ}, 0 < r → r ≤ 1 / 8 →
      ∀ T : ℝ, 1 ≤ T →
      (∀ ρ : ℝ, r < ρ → ρ < 1 →
        ∀ᵐ z ∂((volume : Measure (SpaceTime d)).restrict
          (Ioo (-(ρ ^ (2 * s))) 0 ×ˢ ball (0 : Space d) ρ)),
          |u z -
            ((∫ t in Ioo (-(ρ ^ (2 * s))) 0,
                ∫ x in ball (0 : Space d) ρ, u (t, x) * ψ x) /
              (ρ ^ (2 * s) *
                ∫ x in ball (0 : Space d) ρ, ψ x ^ 2)) * ψ z.2| ≤
            T * ρ ^ (s + ε)) →
      ∀ R : ℝ, 1 ≤ R →
        ∀ᵐ z ∂((volume : Measure (SpaceTime d)).restrict
          ((Ioo (-((r * R) ^ (2 * s))) 0 ∩ Ioo (-1) 0) ×ˢ
            ball (0 : Space d) (r * R))),
          |u z -
            ((∫ t in Ioo (-(r ^ (2 * s))) 0,
                ∫ x in ball (0 : Space d) r, u (t, x) * ψ x) /
              (r ^ (2 * s) *
                ∫ x in ball (0 : Space d) r, ψ x ^ 2)) * ψ z.2| ≤
            C * T * (r * R) ^ (s + ε) := by
  obtain ⟨C, hC, hGrowth⟩ := parabolic_projection_old_time_growth_of_barrier_growth_exists
    hd hs hε hP hm ha (B := 1) zero_le_one
  refine ⟨C, hC, ?_⟩
  intro u hu hU ψ hψ hΨ
  exact hGrowth u hu hU ψ hψ (hΨ.mono fun x hx => hx.trans (by
    rw [one_mul]
    exact le_add_of_nonneg_right (Real.rpow_nonneg (norm_nonneg x) s)))

end MathLeanDirichletHeatKernelBounds.Internal

end
