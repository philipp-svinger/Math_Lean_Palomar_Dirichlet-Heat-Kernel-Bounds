/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.CylinderAverages

/-! Scale the weighted freezing error on the eighth cylinder back to the parent. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

/-- At the eighth radius, the modified-tail cutoff from freezing differs
by the factor 64 from the original Morrey cutoff. The forcing and height
then have the same parent-radius power as in the Campanato estimate. -/
theorem eighth_radius_frozen_quotient_budget_le
    {d : ℕ} {s σ k R ℓ W T M S F F₀ C : ℝ}
    (hs : 0 < s) (hσ : 0 ≤ σ) (hσs : σ < 2 * s) (hk : 0 ≤ k) (hks : k < 2 * s)
    (hR : 0 < R) (hR₁ : R ≤ 1) (hℓ : 0 < ℓ)
    (hW : 0 ≤ W) (hT : 0 ≤ T) (hM : 0 ≤ M) (hS : 0 ≤ S)
    (hF : 0 ≤ F) (hFle : F₀ ≤ F) (hC : 0 ≤ C) (hSle : S ≤ C * M) :
    let a := R / 8
    let p := (d : ℝ) + 2 * s
    let G := (64 : ℝ) ^ (2 * s - σ)
    a ^ σ * (W + a ^ p * ℓ ^ (-s) * (G * T)) +
      a ^ ((d : ℝ) + 3 * s) * (M + S + a ^ (-k) * F₀) ≤
    G * R ^ σ * (W + ℓ ^ (-s) * R ^ p * T) +
      (1 + C) * R ^ ((d : ℝ) + 3 * s - k) * (M + F) := by
  intro a p G
  have ha : 0 < a := by dsimp only [a]; positivity
  have haR : a ≤ R := by dsimp only [a]; linarith only [hR]
  have ha₁ : a ≤ 1 := haR.trans hR₁
  have hp : 0 ≤ p := by dsimp only [p]; positivity
  have hG₁ : 1 ≤ G := Real.one_le_rpow (by norm_num) (sub_pos.mpr hσs).le
  have hG : 0 ≤ G := zero_le_one.trans hG₁
  have hData : W + a ^ p * ℓ ^ (-s) * (G * T) ≤ G * (W + ℓ ^ (-s) * R ^ p * T) := by
    calc
      _ ≤ G * W + R ^ p * ℓ ^ (-s) * (G * T) :=
        add_le_add (le_mul_of_one_le_left hW hG₁)
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow ha.le haR hp) (by positivity))
            (by positivity))
      _ = _ := by ring
  have hData' : a ^ σ * (W + a ^ p * ℓ ^ (-s) * (G * T)) ≤
      G * R ^ σ * (W + ℓ ^ (-s) * R ^ p * T) := by
    calc
      _ ≤ a ^ σ * (G * (W + ℓ ^ (-s) * R ^ p * T)) :=
        mul_le_mul_of_nonneg_left hData (by positivity)
      _ ≤ R ^ σ * (G * (W + ℓ ^ (-s) * R ^ p * T)) :=
        mul_le_mul_of_nonneg_right (Real.rpow_le_rpow ha.le haR hσ) (by positivity)
      _ = _ := by ring
  let β := (d : ℝ) + 3 * s
  have hβ : 0 ≤ β - k := by dsimp only [β]; linarith only [hs, hks, Nat.cast_nonneg (α := ℝ) d]
  have hHeight : a ^ β ≤ a ^ (β - k) :=
    Real.rpow_le_rpow_of_exponent_ge ha ha₁ (sub_le_self _ hk)
  have hPower : a ^ β * a ^ (-k) = a ^ (β - k) := by
    rw [← Real.rpow_add ha, sub_eq_add_neg]
  have hForce : a ^ β * (M + S + a ^ (-k) * F₀) ≤
      (1 + C) * R ^ (β - k) * (M + F) := by
    calc
      _ = a ^ β * (M + S) + a ^ (β - k) * F₀ := by
        rw [mul_add, ← mul_assoc (a ^ β), hPower]
      _ ≤ a ^ (β - k) * (M + C * M) + a ^ (β - k) * F :=
        add_le_add (mul_le_mul hHeight (add_le_add le_rfl hSle)
          (add_nonneg hM hS) (by positivity))
          (mul_le_mul_of_nonneg_left hFle (by positivity))
      _ ≤ a ^ (β - k) * (M + C * M) + a ^ (β - k) * ((1 + C) * F) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left
          (le_mul_of_one_le_left hF (by linarith only [hC])) (by positivity))
      _ = a ^ (β - k) * ((1 + C) * (M + F)) := by ring
      _ ≤ R ^ (β - k) * ((1 + C) * (M + F)) :=
        mul_le_mul_of_nonneg_right (Real.rpow_le_rpow ha.le haR hβ) (by positivity)
      _ = _ := by ring
  exact add_le_add hData' hForce

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic

end
