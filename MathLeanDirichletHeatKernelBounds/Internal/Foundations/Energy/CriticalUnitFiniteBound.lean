/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.EnergyLowerOrder
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.FractionalPoincare

/-! At the critical dimension threshold, zero exterior data on the unit ball
lets the lower-order Sobolev estimate absorb its actual global L² term. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open MeasureTheory
open scoped ENNReal

variable {d : ℕ}

/-- Every finite exponent above two is controlled for unit-ball zero-exterior
data when `d ≤ 2s`. The constant is fixed before the center and function. -/
theorem critical_unit_zeroExterior_finite_bound_exists
    (hd : 0 < d) {s p : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hcritical : (d : ℝ) ≤ 2 * s) (hp : 2 < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ x₀ : Space d, ∀ f : Space d → ℝ,
      MemHs s f →
      f =ᵐ[(volume : Measure (Space d)).restrict (Metric.ball x₀ 1)ᶜ]
        (fun _ => 0) →
      MemLp f (ENNReal.ofReal p) volume ∧
        (eLpNorm f (ENNReal.ofReal p) volume).toReal ^ 2 ≤
          C * (fractionalEnergy s Set.univ Set.univ f).toReal := by
  have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hp0 : 0 < p := by linarith
  let θ : ℝ := (d : ℝ) / 2 - (d : ℝ) / p
  have hθ_formula : θ = (d : ℝ) * (p - 2) / (2 * p) := by
    dsimp [θ]
    field_simp [hp0.ne']
  have hθ : 0 < θ := by
    rw [hθ_formula]
    exact div_pos (mul_pos hdR (by linarith)) (by positivity)
  have hdhalf : (d : ℝ) / 2 ≤ s := by linarith
  have hdOverP : 0 < (d : ℝ) / p := div_pos hdR hp0
  have hθs : θ < s := by
    dsimp [θ]
    linarith
  have hdθ : 2 * θ < (d : ℝ) := by
    dsimp [θ]
    linarith
  have hdenExponent : (d : ℝ) - 2 * θ = 2 * (d : ℝ) / p := by
    dsimp [θ]
    field_simp [hp0.ne']
    ring
  have hExponent :
      2 * (d : ℝ) / ((d : ℝ) - 2 * θ) = p := by
    rw [hdenExponent]
    field_simp [hdR.ne', hp0.ne']
  let P : ℝ :=
    (4 : ℝ) ^ ((d : ℝ) + 2 * s) /
      (((3 : ℝ) ^ d - (2 : ℝ) ^ d) *
        (volume : Measure (Space d)).real (Metric.ball (0 : Space d) 1))
  have hPden : 0 < ((3 : ℝ) ^ d - (2 : ℝ) ^ d) *
      (volume : Measure (Space d)).real (Metric.ball (0 : Space d) 1) := by
    apply mul_pos _ (unit_ball_volume_real_pos hd)
    have hpow : (2 : ℝ) ^ d < (3 : ℝ) ^ d := by
      gcongr
      norm_num
    exact sub_pos.mpr hpow
  have hP : 0 < P := by
    dsimp [P]
    positivity
  obtain ⟨C₀, hC₀, hSob⟩ :=
    lowerOrder_sobolev hd s θ hθ hθs hs1 hdθ
  refine ⟨C₀ * (1 + P), mul_pos hC₀ (by linarith), ?_⟩
  intro x₀ f hf hzero
  obtain ⟨hLp₀, hSobBound₀⟩ := hSob f hf
  have hLp : MemLp f (ENNReal.ofReal p) volume := by
    simpa only [hExponent] using hLp₀
  have hSobBound :
      (eLpNorm f (ENNReal.ofReal p) volume).toReal ^ 2 ≤
        C₀ * ((fractionalEnergy s Set.univ Set.univ f).toReal +
          ∫ x : Space d, (f x) ^ 2) := by
    simpa only [hExponent] using hSobBound₀
  have hPoincare := poincare_zeroExterior_ball hd hs0 x₀
    (by norm_num : (0 : ℝ) < 1) f hf hzero
  have hL2 :
      (∫ x : Space d, (f x) ^ 2) ≤
        P * (fractionalEnergy s Set.univ Set.univ f).toReal := by
    simpa [P, Real.one_rpow] using hPoincare
  refine ⟨hLp, ?_⟩
  calc
    (eLpNorm f (ENNReal.ofReal p) volume).toReal ^ 2 ≤
        C₀ * ((fractionalEnergy s Set.univ Set.univ f).toReal +
          ∫ x : Space d, (f x) ^ 2) := hSobBound
    _ ≤ C₀ * ((fractionalEnergy s Set.univ Set.univ f).toReal +
          P * (fractionalEnergy s Set.univ Set.univ f).toReal) :=
      mul_le_mul_of_nonneg_left
        (add_le_add le_rfl hL2)
        hC₀.le
    _ = C₀ * (1 + P) * (fractionalEnergy s Set.univ Set.univ f).toReal := by
      ring

end MathLeanDirichletHeatKernelBounds.Internal
