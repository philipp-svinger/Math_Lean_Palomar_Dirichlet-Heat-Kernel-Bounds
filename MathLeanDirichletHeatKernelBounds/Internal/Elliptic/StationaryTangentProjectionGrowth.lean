/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.ParabolicProjectionResidualScore
public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.FixedDomainStationaryAlmostS
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.StationaryCorrectedProfileCompactness
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.ParabolicProjectionCoefficientEnvelope
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.RadialIntegrals

/-! The projection budgets of the actual stationary tangent profiles. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Metric Set
open scoped ENNReal InnerProductSpace

/-- A ball centered halfway along the inward normal gives the structural
mass witness for every actual tangent barrier projection. -/
theorem exists_tangent_barrier_projection_mass
    {d : ℕ} (hd : 0 < d) {s c : ℝ} (hs : 0 < s) (hc : 0 < c) :
    ∃ m a : ℝ, 0 < m ∧ 0 < a ∧
      ∀ (ν : Space d), ‖ν‖ = 1 →
      ∀ (B : Space d → ℝ), (∀ x, 0 < inner ℝ x ν → c * (inner ℝ x ν) ^ s ≤ B x) →
      ∀ r : ℝ, 0 < r →
        ∃ A : Set (Space d), MeasurableSet A ∧ A ⊆ ball (0 : Space d) r ∧
          a * r ^ (d : ℝ) ≤ (volume : Measure (Space d)).real A ∧
          ∀ᵐ x ∂((volume : Measure (Space d)).restrict A), m * r ^ s ≤ B x := by
  let m := c * (1 / 4 : ℝ) ^ s
  let a := (1 / 4 : ℝ) ^ d * (volume : Measure (Space d)).real (ball 0 1)
  refine ⟨m, a, mul_pos hc (Real.rpow_pos_of_pos (by norm_num) _),
    mul_pos (by positivity) (unit_ball_volume_real_pos hd), ?_⟩
  intro ν hν B hB r hr
  let x₀ := (r / 2) • ν
  let A := ball x₀ (r / 4)
  have hX : ‖x₀‖ = r / 2 := by
    rw [show x₀ = _ from rfl, norm_smul, Real.norm_of_nonneg (by positivity), hν, mul_one]
  have hSub : A ⊆ ball (0 : Space d) r := by
    intro x hx
    have h := dist_triangle x x₀ (0 : Space d)
    rw [dist_zero_right, dist_zero_right, hX] at h
    exact mem_ball_zero_iff.mpr (by linarith only [h, mem_ball.mp hx, hr])
  refine ⟨A, measurableSet_ball, hSub, ?_, ?_⟩
  · change a * r ^ (↑d : ℝ) ≤ (volume : Measure (Space d)).real (ball x₀ (r / 4))
    rw [ball_volume_real_eq_radius_pow hd x₀ (by positivity : 0 < r / 4), Real.rpow_natCast,
      show r / 4 = (1 / 4 : ℝ) * r by ring, mul_pow]
    exact le_of_eq (by dsimp only [a]; ring)
  · filter_upwards [ae_restrict_mem (show MeasurableSet A from measurableSet_ball)] with x hx
    have hx' : ‖x - x₀‖ < r / 4 := by simpa only [A, mem_ball, dist_eq_norm] using hx
    have hXheight : inner ℝ x₀ ν = r / 2 := by
      rw [show x₀ = _ from rfl, real_inner_smul_left, real_inner_self_eq_norm_sq, hν]
      ring
    have h := real_inner_le_norm (x₀ - x) ν
    rw [inner_sub_left, hXheight, norm_sub_rev x₀ x, hν, mul_one] at h
    have hL : r / 4 ≤ inner ℝ x ν := by linarith only [h, hx']
    have hP := hB x ((div_pos hr (by norm_num : (0 : ℝ) < 4)).trans_le hL)
    calc
      m * r ^ s = c * (r / 4) ^ s := by
        rw [show r / 4 = (1 / 4 : ℝ) * r by ring, Real.mul_rpow (by norm_num) hr.le]
        dsimp only [m]
        ring
      _ ≤ c * (inner ℝ x ν) ^ s :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hL hs.le) hc.le
      _ ≤ B x := hP

/-- The strict envelope controls the actual stationary residual globally
even though the tangent barrier itself is unbounded. The far field uses
its order-(s) growth and the coefficient bound at a fixed physical scale. -/
theorem stationary_tangent_projection_growth_exists
    {d : ℕ} (hd : 0 < d) {s ε P m a : ℝ}
    (hs : 0 < s) (hε : 0 < ε) (hP : 0 < P) (hm : 0 < m) (ha : 0 < a) :
    ∃ G Q : ℝ, 0 < G ∧ 0 < Q ∧
      ∀ (u B : Space d → ℝ), Continuous u → Continuous B →
        (∀ x, |u x| ≤ 1) → (∀ x, |B x| ≤ P * ‖x‖ ^ s) →
        MemLp (fun z : SpaceTime d => u z.2) 2
          (volume.restrict (Ioo (-1 : ℝ) 0 ×ˢ ball (0 : Space d) 1)) →
        MemLp B 2 (volume.restrict (ball (0 : Space d) 1)) →
        (∀ ρ : ℝ, 0 < ρ → ρ < 1 →
          (∀ᵐ x ∂((volume : Measure (Space d)).restrict (ball (0 : Space d) ρ)), |B x| ≤ P *
            ρ ^ s) ∧
          ∃ A : Set (Space d), MeasurableSet A ∧ A ⊆ ball (0 : Space d) ρ ∧
            a * ρ ^ (d : ℝ) ≤ (volume : Measure (Space d)).real A ∧
            ∀ᵐ x ∂((volume : Measure (Space d)).restrict A), m * ρ ^ s ≤ B x) →
        let q (ρ : ℝ) := parabolicProjectionCoefficient s ρ (fun z : SpaceTime d => u z.2) B
        ∀ r : ℝ, 0 < r → r ≤ 1 / 8 → ∀ T : ℝ, 1 ≤ T →
        (∀ ρ : ℝ, r < ρ → ρ < 1 →
          ∀ᵐ z ∂((volume : Measure (SpaceTime d)).restrict
            (Ioo (-(ρ ^ (2 * s))) 0 ×ˢ ball (0 : Space d) ρ)),
            |u z.2 - q ρ * B z.2| ≤ T * ρ ^ (s + ε)) →
        |q r| ≤ Q * T ∧ ∀ x : Space d,
          |(u (r • x) - q r * B (r • x)) / (r ^ (s + ε) * T)| ≤
            G * (1 + ‖x‖ ^ (s + ε)) := by
  obtain ⟨L, hL, hLocal⟩ := parabolic_projection_strict_envelope_local_growth_exists hd hs hε hP
    hm ha
  obtain ⟨Q, hQ, hBase⟩ := parabolic_projection_base_coefficient_bound_exists hd hs hε hP hm ha
  let γ := s + ε
  let G := max (L * (1 + (2 : ℝ) ^ γ)) ((16 : ℝ) ^ γ + Q * P * (16 : ℝ) ^ ε)
  have hγ : 0 < γ := add_pos hs hε
  have hLG : 0 < L * (1 + (2 : ℝ) ^ γ) := by positivity
  refine ⟨G, Q, hLG.trans_le (le_max_left _ _), hQ, ?_⟩
  intro u B hu hB hU hBabs huLp hBLp hGeom q r hr hr₈ T hT hEnvelope
  have hT₀ : 0 < T := zero_lt_one.trans_le hT
  have hAmp : 0 < r ^ γ * T := mul_pos (Real.rpow_pos_of_pos hr _) hT₀
  have hqr : |q r| ≤ Q * T := hBase _ huLp
    (Eventually.of_forall fun z => hU z.2) B hBLp hGeom hr hr₈ T hT hEnvelope
  refine ⟨hqr, ?_⟩
  intro x
  let R := max 1 (2 * ‖x‖)
  have hR : 1 ≤ R := le_max_left _ _
  have hRpos : 0 < R := zero_lt_one.trans_le hR
  have hNorm : ‖r • x‖ = r * ‖x‖ := by rw [norm_smul, Real.norm_of_nonneg hr.le]
  have hX : ‖x‖ < R := by
    have h := le_max_right (1 : ℝ) (2 * ‖x‖)
    change 2 * ‖x‖ ≤ R at h
    linarith only [hR, h]
  rw [abs_div, abs_of_pos hAmp]
  apply (div_le_iff₀ hAmp).mpr
  by_cases hFit : r * R ≤ 1 / 8
  · have hn := hLocal _ huLp B hBLp hGeom hr hR hFit T hT₀.le hEnvelope
    have hTime : -((r * R) ^ (2 * s)) < 0 :=
      neg_lt_zero.mpr (Real.rpow_pos_of_pos (mul_pos hr hRpos) _)
    have hSpace := ae_spatial_of_stationary_ae_on_cylinder hTime (ball (0 : Space d) (r * R))
      (p := fun y => |u y - q r * B y| ≤ L * T * (r * R) ^ γ) hn
    have hY : r • x ∈ ball (0 : Space d) (r * R) :=
      mem_ball_zero_iff.mpr (hNorm ▸ mul_lt_mul_of_pos_left hX hr)
    have hpoint := abs_sub_le_on_open_of_ae isOpen_ball hu.continuousOn
      (continuous_const.mul hB).continuousOn hSpace _ hY
    have hRP : R ^ γ ≤ (1 + (2 : ℝ) ^ γ) * (1 + ‖x‖ ^ γ) := by
      have hp : 0 ≤ ‖x‖ ^ γ := Real.rpow_nonneg (norm_nonneg _) _
      rcases le_total (2 * ‖x‖) (1 : ℝ) with h | h
      · rw [show R = 1 from max_eq_left h, Real.one_rpow]
        exact one_le_mul_of_one_le_of_one_le
          (le_add_of_nonneg_right (Real.rpow_nonneg (by norm_num) _))
          (le_add_of_nonneg_right hp)
      · rw [show R = 2 * ‖x‖ from max_eq_right h, Real.mul_rpow (by norm_num) (norm_nonneg _)]
        gcongr
        · exact le_add_of_nonneg_left zero_le_one
        · exact le_add_of_nonneg_left zero_le_one
    calc
      _ ≤ L * T * (r * R) ^ γ := hpoint
      _ = (L * R ^ γ) * (r ^ γ * T) := by rw [Real.mul_rpow hr.le hRpos.le]; ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ hAmp.le
        exact (mul_le_mul_of_nonneg_left hRP hL.le).trans_eq (mul_assoc _ _ _).symm |>.trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · let t := r * ‖x‖
    have ht : 1 / 16 < t := by
      rcases le_total (2 * ‖x‖) (1 : ℝ) with h | h
      · exact (hFit (by rw [show R = 1 from max_eq_left h, mul_one]; exact hr₈)).elim
      · have hi : 1 / 8 < r * (2 * ‖x‖) := by
          simpa only [show R = 2 * ‖x‖ from max_eq_right h] using lt_of_not_ge hFit
        change 1 / 16 < r * ‖x‖
        linarith only [hi]
    have ht₀ := (by norm_num : (0 : ℝ) < 1 / 16).trans ht
    have h16 : 1 ≤ 16 * t := by linarith only [ht]
    have hOne : 1 ≤ (16 : ℝ) ^ γ * t ^ γ := by
      rw [← Real.mul_rpow (by norm_num) ht₀.le]
      exact Real.one_le_rpow h16 hγ.le
    have hSmall : t ^ s ≤ (16 : ℝ) ^ ε * t ^ γ := by
      have he : 1 ≤ (16 : ℝ) ^ ε * t ^ ε := by
        rw [← Real.mul_rpow (by norm_num) ht₀.le]
        exact Real.one_le_rpow h16 hε.le
      rw [show γ = s + ε from rfl, Real.rpow_add ht₀]
      have h := mul_le_mul_of_nonneg_right he (Real.rpow_nonneg ht₀.le s)
      calc
        _ ≤ ((16 : ℝ) ^ ε * t ^ ε) * t ^ s := by simpa only [one_mul] using h
        _ = _ := by ring
    have hB' : |B (r • x)| ≤ P * ((16 : ℝ) ^ ε * t ^ γ) := by
      change (r * ‖x‖) ^ s ≤ (16 : ℝ) ^ ε * t ^ γ at hSmall
      rw [← hNorm] at hSmall
      exact (hBabs _).trans (mul_le_mul_of_nonneg_left hSmall hP.le)
    have hNum : |u (r • x) - q r * B (r • x)| ≤
        ((16 : ℝ) ^ γ + Q * P * (16 : ℝ) ^ ε) * t ^ γ * T := by
      calc
        _ ≤ |u (r • x)| + |q r| * |B (r • x)| := by
          simpa only [sub_zero, zero_sub, abs_neg, abs_mul] using
            abs_sub_le (u (r • x)) 0 (q r * B (r • x))
        _ ≤ (16 : ℝ) ^ γ * t ^ γ + (Q * T) * (P * ((16 : ℝ) ^ ε * t ^ γ)) :=
          add_le_add ((hU _).trans hOne)
            (mul_le_mul hqr hB' (abs_nonneg _) (mul_nonneg hQ.le hT₀.le))
        _ ≤ (16 : ℝ) ^ γ * t ^ γ * T + (Q * T) * (P * ((16 : ℝ) ^ ε * t ^ γ)) :=
          add_le_add (le_mul_of_one_le_right (by positivity) hT) le_rfl
        _ = _ := by ring
    have hTeq : t ^ γ = r ^ γ * ‖x‖ ^ γ := Real.mul_rpow hr.le (norm_nonneg _)
    refine hNum.trans ?_
    rw [hTeq]
    calc
      _ = (((16 : ℝ) ^ γ + Q * P * (16 : ℝ) ^ ε) * ‖x‖ ^ γ) * (r ^ γ * T) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul (le_max_right _ _)
        (le_add_of_nonneg_left zero_le_one) (Real.rpow_nonneg (norm_nonneg _) _)
        (hLG.le.trans (le_max_left _ _))) hAmp.le

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic
