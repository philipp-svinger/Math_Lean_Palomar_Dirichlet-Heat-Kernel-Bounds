/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.HomogeneousQuotientAnnularMass
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.GeometricBallMassTail
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.CylinderAverages

/-! Summing the actual child tail, with the depth weight at its child value. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Metric Set
open scoped ENNReal

/-- The dyadic outer radius stays in the comparable parent annulus. -/
private theorem exists_dyadic_outer_radius {r L : ℝ} (hr : 0 < r) (hrL : r ≤ L) :
    ∃ N : ℕ, L / 2 ≤ (2 : ℝ) ^ N * r ∧ (2 : ℝ) ^ N * r ≤ L := by
  obtain ⟨N, h₁, h₂, _⟩ := exists_geometric_radius_bracket
    (show (0 : ℝ) < 1 / 2 by norm_num) (show (1 / 2 : ℝ) < 1 by norm_num) hr hrL
  have hPow : (2 : ℝ) ^ N * (1 / 2 : ℝ) ^ N = 1 := by rw [← mul_pow]; norm_num
  have h₁' := mul_le_mul_of_nonneg_left h₁ (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) N)
  have h₂' := mul_le_mul_of_nonneg_left h₂ (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) N)
  rw [← mul_assoc, hPow, one_mul] at h₁' h₂'
  refine ⟨N, ?_, h₁'⟩
  rw [show r / (1 / 2 : ℝ) = 2 * r by ring,
    show (2 : ℝ) ^ N * (2 * r) = 2 * ((2 : ℝ) ^ N * r) by ring] at h₂'
  linarith only [h₂']

/-- Given the mass of every intervening ball and the exterior budget at
parent scale, the ordinary child tail has the exact additional `ε` decay.
The same weight `max ρ depth` is used for deep and near-boundary centers. -/
theorem homogeneous_quotient_tail_decay_exists
    {d : ℕ} {s ε B P : ℝ} (hs : 0 < s) (hε : 0 < ε) (hεs : ε < s)
    (hB : 0 < B) (hP : 0 < P) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (u : SpaceTime d → ℝ) (x₀ : Space d) (t₀ R ρ depth X : ℝ),
        0 < R → 0 < ρ → ρ ≤ R / 16 → 0 ≤ X →
        let p := (d : ℝ) + 2 * s
        let I := backwardInterval s t₀ ρ
        let ℓ := max R depth
        let ℓρ := max ρ depth
        (∀ a : ℝ, ρ / 4 ≤ a → a ≤ R / 16 →
          ∀ᵐ t ∂volume.restrict I,
            (∫⁻ x in ball x₀ a, ENNReal.ofReal |u (t, x)|) ≤
              ENNReal.ofReal ((B * X * R ^ (-(p + ε)) * ℓρ ^ s * ρ ^ (-s)) *
                a ^ ((d : ℝ) + (s + ε)))) →
        (∀ a : ℝ, R / 32 ≤ a → a ≤ R / 16 →
          ∀ᵐ t ∂volume.restrict I, tail s a x₀ u t ≤ ENNReal.ofReal (P * ℓ ^ s * R ^ (-p) * X)) →
        ∀ᵐ t ∂volume.restrict I, tail s (ρ / 4) x₀ u t ≤
          ENNReal.ofReal (C * ℓρ ^ s * R ^ (-p) * (ρ / R) ^ ε * X) := by
  let γ := s + ε
  have hγ : 0 < γ := add_pos hs hε
  obtain ⟨D, hD, hDyadic⟩ := tail_le_of_geometric_ball_mass_power_exists (d := d)
    hs (show γ < 2 * s by dsimp only [γ]; linarith only [hεs])
  let C := D * B + (32 : ℝ) ^ (2 * s) * P
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro u x₀ t₀ R ρ depth X hR hρ hρR hX p I ℓ ℓρ hMass hOuter
  let r := ρ / 4
  let A := B * X * R ^ (-(p + ε)) * ℓρ ^ s * ρ ^ (-s)
  let E := ℓρ ^ s * R ^ (-p) * (ρ / R) ^ ε * X
  have hr : 0 < r := by dsimp only [r]; positivity
  have hρR' : ρ ≤ R := hρR.trans (by linarith only [hR])
  have hrρ : r ≤ ρ := by dsimp only [r]; linarith only [hρ]
  have hℓ : 0 < ℓ := hR.trans_le (le_max_left _ _)
  have hℓρ : 0 < ℓρ := hρ.trans_le (le_max_left _ _)
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hE : 0 ≤ E := by dsimp only [E]; positivity
  obtain ⟨N, hN₁, hN₂⟩ := exists_dyadic_outer_radius hr (hrρ.trans hρR)
  let a := (2 : ℝ) ^ N * r
  have ha : 0 < a := by dsimp only [a]; positivity
  have haLower : R / 32 ≤ a := by
    rw [show R / 32 = R / 16 / 2 by ring]
    exact hN₁
  have hAllMass : ∀ᵐ t ∂volume.restrict I, ∀ j < N,
      (∫⁻ x in ball x₀ ((2 : ℝ) ^ (j + 1) * r), ENNReal.ofReal |u (t, x)|) ≤
        ENNReal.ofReal (A * ((2 : ℝ) ^ (j + 1) * r) ^ ((d : ℝ) + γ)) := by
    rw [ae_all_iff]
    intro j
    by_cases hj : j < N
    · let b := (2 : ℝ) ^ (j + 1) * r
      have h₁ : r ≤ b := le_mul_of_one_le_left hr.le (one_le_pow₀ (by norm_num))
      have h₂ : b ≤ a := mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by norm_num) (Nat.succ_le_of_lt hj)) hr.le
      exact (hMass b h₁ (h₂.trans hN₂)).mono (fun _ ht _ => ht)
    · exact Filter.Eventually.of_forall fun _ hj' => (hj hj').elim
  have hInner : D * A * r ^ γ ≤ (D * B) * E := by
    refine (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hr.le hrρ hγ.le) (by positivity)).trans_eq ?_
    have hp : R ^ (-(p + ε)) = R ^ (-p) * R ^ (-ε) := by
      rw [← Real.rpow_add hR, show -p + -ε = -(p + ε) by ring]
    have hρpow : ρ ^ (-s) * ρ ^ γ = ρ ^ ε := by
      rw [← Real.rpow_add hρ, show -s + γ = ε by dsimp only [γ]; ring]
    rw [show D * A * ρ ^ γ =
      D * B * ℓρ ^ s * R ^ (-(p + ε)) * (ρ ^ (-s) * ρ ^ γ) * X by dsimp only [A]; ring,
      hρpow, hp]
    dsimp only [E]
    rw [Real.div_rpow hρ.le hR.le, Real.rpow_neg hR.le ε, div_eq_mul_inv]
    ring
  have hDepth : ℓ ≤ (R / ρ) * ℓρ := by
    apply max_le
    · calc
        R = (R / ρ) * ρ := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
    · have hone : 1 ≤ R / ρ := (le_div_iff₀ hρ).mpr (by simpa only [one_mul] using hρR')
      exact (le_max_right ρ depth).trans (le_mul_of_one_le_left hℓρ.le hone)
  have hRatio : r / a ≤ (32 : ℝ) * (ρ / R) := by
    calc
      _ ≤ ρ / (R / 32) := div_le_div₀ hρ.le hrρ (by positivity) haLower
      _ = _ := by ring
  have hv : 0 ≤ ρ / R := by positivity
  have hv₁ : ρ / R ≤ 1 := (div_le_one hR).mpr hρR'
  have hGain : (ρ / R) ^ s ≤ (ρ / R) ^ ε :=
    Real.rpow_le_rpow_of_exponent_ge (div_pos hρ hR) hv₁ hεs.le
  have hOuterReal : (r / a) ^ (2 * s) * (P * ℓ ^ s * R ^ (-p) * X) ≤
      ((32 : ℝ) ^ (2 * s) * P) * E := by
    have hRad := Real.rpow_le_rpow (div_nonneg hr.le ha.le) hRatio (by positivity : 0 ≤ 2 * s)
    have hLength := Real.rpow_le_rpow hℓ.le hDepth hs.le
    have hFactor : (ρ / R) ^ (2 * s) * (R / ρ) ^ s = (ρ / R) ^ s := by
      have he : R / ρ = (ρ / R)⁻¹ := (inv_div _ _).symm
      rw [he, Real.inv_rpow hv, ← Real.rpow_neg hv s, ← Real.rpow_add (div_pos hρ hR),
        show 2 * s + -s = s by ring]
    calc
      _ ≤ ((32 : ℝ) * (ρ / R)) ^ (2 * s) * (P * ℓ ^ s * R ^ (-p) * X) :=
        mul_le_mul_of_nonneg_right hRad (by positivity)
      _ ≤ ((32 : ℝ) * (ρ / R)) ^ (2 * s) * (P * ((R / ρ) * ℓρ) ^ s * R ^ (-p) * X) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLength hP.le) (by positivity)) hX)
          (by positivity)
      _ = ((32 : ℝ) ^ (2 * s) * P * ℓρ ^ s * R ^ (-p) * X) * (ρ / R) ^ s := by
        rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 32) hv,
          Real.mul_rpow (by positivity : 0 ≤ R / ρ) hℓρ.le, ← hFactor]
        ring
      _ ≤ ((32 : ℝ) ^ (2 * s) * P * ℓρ ^ s * R ^ (-p) * X) * (ρ / R) ^ ε :=
        mul_le_mul_of_nonneg_left hGain (by positivity)
      _ = _ := by dsimp only [E]; ring
  filter_upwards [hAllMass, hOuter a haLower hN₂] with t htMass htOuter
  have h := hDyadic u x₀ t r A N hr hA htMass
  refine h.trans ((add_le_add (ENNReal.ofReal_le_ofReal hInner)
    (mul_le_mul_of_nonneg_left htOuter bot_le)).trans ?_)
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (div_nonneg hr.le ha.le) _)]
  refine (add_le_add le_rfl (ENNReal.ofReal_le_ofReal hOuterReal)).trans_eq ?_
  rw [← ENNReal.ofReal_add (mul_nonneg (mul_nonneg hD.le hB.le) hE) (by positivity)]
  congr 1
  dsimp only [C, E]
  ring

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic

end
