/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.OnePhaseBoundedMeanOscillation
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.CampanatoScaleBalance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Unnormalized L² Campanato decay for globally bounded nonnegative one-phase minima. See the
proof of `thm:aor` in `RosOton2024-main.tex`, lines 925–985. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open MeasureTheory Set Metric
open scoped ENNReal

private theorem boundedCampanato_exponent_eq (D s : ℝ)
    (hD : 0 < D) (hs : 0 < s) :
    s * (1 - (D + 2*s) / (D + 2*s + 2*s)) =
      2*s*s / (D + 4*s) := by
  have hden : D + 4*s ≠ 0 := ne_of_gt (by linarith only [hD, hs])
  rw [show D + 2*s + 2*s = D + 4*s by ring]
  field_simp [hden]; ring

/-- The bounded-class Campanato exponent is positive and strictly below `s` in every positive
dimension. -/
theorem onePhase_bounded_campanato_exponent_bounds
    {d : ℕ} (hd : 0 < d) {s : ℝ} (hs : 0 < s) :
    0 < 2*s*s / ((d : ℝ) + 4*s) ∧
      2*s*s / ((d : ℝ) + 4*s) < s := by
  have hdreal : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have h := campanato_target_exponent_bounds (d : ℝ) s s hdreal hs hs
  rw [boundedCampanato_exponent_eq (d : ℝ) s hdreal hs] at h
  exact h

private theorem boundedCampanato_ratio_power
    (D s r R : ℝ) (hr : 0 < r) (hR : 0 < R) :
    r^D * (r/R)^(2*s) = r^(D + 2*s) * R^(-2*s) := by
  calc
    r^D * (r/R)^(2*s) = (r^D * r^(2*s)) * (R^(2*s))⁻¹ := by
      rw [Real.div_rpow hr.le hR.le, div_eq_mul_inv, mul_assoc]
    _ = r^(D + 2*s) * R^(-2*s) := by
      rw [← Real.rpow_add hr, show -2*s = -(2*s) by ring,
        Real.rpow_neg hR.le]

-- Isolate the weighted algebra from powers, measures and the PDE hypotheses.
private theorem boundedCampanato_weighted_sum
    {A B M : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hM : 0 ≤ M) :
    A + M*B ≤ (1+M)*(A+B) := by
  have hMA : 0 ≤ M*A := mul_nonneg hM hA
  nlinarith only [hMA, hB]

private theorem boundedCampanato_comparison_ball
    {d : ℕ} {D : Set (Space d)} (hBD : ball (0 : Space d) 2 ⊆ D)
    {x₀ : Space d} (hx₀ : x₀ ∈ ball (0 : Space d) (1 / 2 : ℝ))
    {R : ℝ} (hR : R ≤ (1 / 4 : ℝ)) : ball x₀ (2*R) ⊆ D := by
  intro y hy
  apply hBD
  rw [mem_ball] at hx₀ hy ⊢
  calc
    dist y 0 ≤ dist y x₀ + dist x₀ 0 := dist_triangle y x₀ 0
    _ < 2*R + 1/2 := add_lt_add hy hx₀
    _ ≤ 2 := by linarith only [hR]

/-- Uniform unnormalized L² Campanato decay for globally bounded one-phase minima, with exponent
`2*s*s / ((d : ℝ) + 4*s)`. -/
theorem onePhase_bounded_campanato_l2_exists
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ}
    (hs : 0 < s) (hs1 : s < 1) (hlower : 0 < lower) (hupper : lower ≤ upper) :
    ∃ r₀ C : ℝ, 0 < r₀ ∧ r₀ ≤ (1/4 : ℝ) ∧ 0 < C ∧
      ∀ (K0 : Space d → Space d → ℝ≥0∞),
        IsEllipticKernel s lower upper (fun _ => K0) →
      (∀ x y a : Space d, K0 (x+a) (y+a) = K0 x y) →
      ∀ (D : Set (Space d)), IsOpen D → Bornology.IsBounded D →
      ball (0 : Space d) 2 ⊆ D →
      ∀ (u : Variational.InteractionLift d s D),
      (∀ᵐ x ∂volume, 0 ≤ u x ∧ u x ≤ 1) →
      ∀ M : ℝ, 0 ≤ M →
      (∀ z : Variational.InteractionLift d s D,
        (z : Space d → ℝ) =ᵐ[volume.restrict Dᶜ] (u : Space d → ℝ) →
        (∫ y in (Dᶜ ×ˢ Dᶜ)ᶜ, energyIntegrand (fun _ => K0) 0 u u y) +
            M*(volume (D ∩ {x | 0 < u x})).toReal ≤
          (∫ y in (Dᶜ ×ˢ Dᶜ)ᶜ, energyIntegrand (fun _ => K0) 0 z z y) +
            M*(volume (D ∩ {x | 0 < z x})).toReal) →
      ∀ x₀ : Space d, x₀ ∈ ball (0 : Space d) (1/2 : ℝ) →
      ∀ r : ℝ, 0 < r → r ≤ r₀ →
        IntegrableOn (u : Space d → ℝ) (ball x₀ r) volume ∧
        IntegrableOn (fun x => |u x - ⨍ y in ball x₀ r, u y|^2)
          (ball x₀ r) volume ∧
        (∫ x in ball x₀ r, |u x - ⨍ y in ball x₀ r, u y|^2) ≤
          C*(1+M)*r^((d : ℝ) + 2*(2*s*s / ((d : ℝ) + 4*s))) := by
  obtain ⟨rho, Cmean, hrho, _hrhoQuarter, hCmean, hmean⟩ :=
    onePhase_bounded_mean_oscillation_exists hd hs hs1 hlower hupper
  have hdreal : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  obtain ⟨rstar, hrstar, hscale⟩ :=
    campanato_balanced_scale_choice (d : ℝ) s s rho (1/4 : ℝ)
      hdreal hs hs hrho (by norm_num)
  let a : ℝ := ((d : ℝ) + 2*s) / ((d : ℝ) + 2*s + 2*s)
  have hbeta : s*(1-a) = 2*s*s / ((d : ℝ) + 4*s) :=
    boundedCampanato_exponent_eq (d : ℝ) s hdreal hs
  refine ⟨min rstar (1/4), 2*Cmean,
    lt_min hrstar (by norm_num), min_le_right _ _,
    mul_pos (by norm_num) hCmean, ?_⟩
  intro K0 hK htrans D hD hbD hBD u hu M hM hminimum x₀ hx₀ r hr hrr₀
  have hrrstar : r ≤ rstar := hrr₀.trans (min_le_left _ _)
  obtain ⟨hR, hRmax, hrsmall, hbalance⟩ := hscale r hr hrrstar
  change 0 < r^a at hR
  change r^a ≤ (1/4 : ℝ) at hRmax
  change r ≤ rho*r^a at hrsmall
  change r^((d : ℝ) + 2*s) * (r^a)^(-2*s) +
    (r^a)^((d : ℝ) + 2*s) =
      2*r^((d : ℝ) + 2*(s*(1-a))) at hbalance
  rw [hbeta] at hbalance
  have hcomparisonBall : ball x₀ (2*r^a) ⊆ D :=
    boundedCampanato_comparison_ball hBD hx₀ hRmax
  obtain ⟨huInt, hoscInt, hosc⟩ :=
    hmean K0 hK htrans D hD hbD u hu M hM hminimum
      x₀ (r^a) hR hcomparisonBall r hr hrsmall
  have hfirst : 0 ≤ r^(d : ℝ)*(r/(r^a))^(2*s) :=
    mul_nonneg (Real.rpow_nonneg hr.le _)
      (Real.rpow_nonneg (div_nonneg hr.le hR.le) _)
  have hsecond : 0 ≤ (r^a)^((d : ℝ)+2*s) := Real.rpow_nonneg hR.le _
  have hbalancedSum : r^(d : ℝ)*(r/(r^a))^(2*s) +
      (r^a)^((d : ℝ)+2*s) =
        2*r^((d : ℝ) + 2*(2*s*s / ((d : ℝ) + 4*s))) := by
    rw [boundedCampanato_ratio_power (d : ℝ) s r (r^a) hr hR]
    exact hbalance
  refine ⟨huInt, hoscInt, hosc.trans ?_⟩
  calc
    Cmean*(r^(d : ℝ)*(r/(r^a))^(2*s) + M*(r^a)^((d : ℝ)+2*s)) ≤
        Cmean*((1+M)*(r^(d : ℝ)*(r/(r^a))^(2*s) +
          (r^a)^((d : ℝ)+2*s))) :=
      mul_le_mul_of_nonneg_left
        (boundedCampanato_weighted_sum hfirst hsecond hM) hCmean.le
    _ = (2*Cmean)*(1+M)*r^((d : ℝ) + 2*(2*s*s / ((d : ℝ) + 4*s))) := by
      rw [hbalancedSum]
      ring

end MathLeanDirichletHeatKernelBounds.Internal
