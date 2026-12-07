/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.MetricSpace.Pseudo.Basic

/-! Gluing Hölder estimates using distance bounds. -/

@[expose] public section

namespace MathLeanDirichletHeatKernelBounds.Internal

/-- Glue a local Hölder pair estimate to boundary-distance growth on a subset
of a pseudometric space. The local pair estimate is an explicit premise of
this abstract lemma. -/
theorem holder_distance_gluing
    {X : Type*} [PseudoMetricSpace X]
    (S : Set X) (u delta : X → ℝ)
    {s theta A B : ℝ}
    (hs : 0 < s) (htheta : 0 < theta ∧ theta ≤ 1)
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hdelta_nonneg : ∀ x ∈ S, 0 ≤ delta x)
    (hgrowth : ∀ x ∈ S, |u x| ≤ A * delta x ^ s)
    (hdelta_step : ∀ x y, x ∈ S → y ∈ S →
      delta y ≤ delta x + dist x y)
    (hlocal : ∀ x y, x ∈ S → y ∈ S →
      dist x y < theta * delta x → |u x - u y| ≤ B * dist x y ^ s) :
    ∀ x y, x ∈ S → y ∈ S →
      |u x - u y| ≤ (B + 2 * A * (1 + theta⁻¹) ^ s) * dist x y ^ s := by
  intro x y hx hy
  let rho : ℝ := dist x y
  have hrho : 0 ≤ rho := by
    dsimp [rho]
    exact dist_nonneg
  have htheta_nonneg : 0 ≤ theta := le_of_lt htheta.1
  have hinv_nonneg : 0 ≤ theta⁻¹ := inv_nonneg.mpr htheta_nonneg
  have hscale_nonneg : 0 ≤ 1 + theta⁻¹ :=
    add_nonneg zero_le_one hinv_nonneg
  have hscale_rpow_nonneg : 0 ≤ (1 + theta⁻¹) ^ s :=
    Real.rpow_nonneg hscale_nonneg s
  have hscale_amplitude_nonneg : 0 ≤ A * (1 + theta⁻¹) ^ s :=
    mul_nonneg hA hscale_rpow_nonneg
  have hconstant_nonneg : 0 ≤ 2 * A * (1 + theta⁻¹) ^ s := by
    calc
      0 ≤ A * (1 + theta⁻¹) ^ s + A * (1 + theta⁻¹) ^ s :=
        add_nonneg hscale_amplitude_nonneg hscale_amplitude_nonneg
      _ = 2 * (A * (1 + theta⁻¹) ^ s) := by rw [two_mul]
      _ = 2 * A * (1 + theta⁻¹) ^ s := by rw [mul_assoc]
  have hcoefficient_near : B ≤ B + 2 * A * (1 + theta⁻¹) ^ s := by
    calc
      B = B + 0 := (add_zero B).symm
      _ ≤ B + 2 * A * (1 + theta⁻¹) ^ s :=
        add_le_add le_rfl hconstant_nonneg
  have hrpow_nonneg : 0 ≤ rho ^ s := Real.rpow_nonneg hrho s
  by_cases hnear : rho < theta * delta x
  · have hlocal_xy := hlocal x y hx hy hnear
    calc
      |u x - u y| ≤ B * rho ^ s := hlocal_xy
      _ ≤ (B + 2 * A * (1 + theta⁻¹) ^ s) * rho ^ s :=
        mul_le_mul_of_nonneg_right hcoefficient_near hrpow_nonneg
  · have hfar : theta * delta x ≤ rho := le_of_not_gt hnear
    have hdx : delta x ≤ theta⁻¹ * rho := by
      calc
        delta x = theta⁻¹ * (theta * delta x) := by
          rw [← mul_assoc, inv_mul_cancel₀ htheta.1.ne', one_mul]
        _ ≤ theta⁻¹ * rho := mul_le_mul_of_nonneg_left hfar hinv_nonneg
    have hdx_bound : delta x ≤ (1 + theta⁻¹) * rho := by
      calc
        delta x ≤ theta⁻¹ * rho := hdx
        _ = theta⁻¹ * rho + 0 := (add_zero _).symm
        _ ≤ theta⁻¹ * rho + rho := add_le_add le_rfl hrho
        _ = (1 + theta⁻¹) * rho := by
          rw [add_comm (theta⁻¹ * rho) rho, add_mul, one_mul]
    have hdy_bound : delta y ≤ (1 + theta⁻¹) * rho := by
      calc
        delta y ≤ delta x + dist x y := hdelta_step x y hx hy
        _ ≤ theta⁻¹ * rho + rho := add_le_add hdx le_rfl
        _ = (1 + theta⁻¹) * rho := by
          rw [add_comm (theta⁻¹ * rho) rho, add_mul, one_mul]
    have hdelta_x_rpow : delta x ^ s ≤ ((1 + theta⁻¹) * rho) ^ s :=
      Real.rpow_le_rpow (hdelta_nonneg x hx) hdx_bound hs.le
    have hdelta_y_rpow : delta y ^ s ≤ ((1 + theta⁻¹) * rho) ^ s :=
      Real.rpow_le_rpow (hdelta_nonneg y hy) hdy_bound hs.le
    have hbound_x : |u x| ≤ A * (1 + theta⁻¹) ^ s * rho ^ s := by
      calc
        |u x| ≤ A * delta x ^ s := hgrowth x hx
        _ ≤ A * ((1 + theta⁻¹) * rho) ^ s :=
          mul_le_mul_of_nonneg_left hdelta_x_rpow hA
        _ = A * (1 + theta⁻¹) ^ s * rho ^ s := by
          rw [Real.mul_rpow hscale_nonneg hrho, ← mul_assoc]
    have hbound_y : |u y| ≤ A * (1 + theta⁻¹) ^ s * rho ^ s := by
      calc
        |u y| ≤ A * delta y ^ s := hgrowth y hy
        _ ≤ A * ((1 + theta⁻¹) * rho) ^ s :=
          mul_le_mul_of_nonneg_left hdelta_y_rpow hA
        _ = A * (1 + theta⁻¹) ^ s * rho ^ s := by
          rw [Real.mul_rpow hscale_nonneg hrho, ← mul_assoc]
    have htriangle : |u x - u y| ≤ |u x| + |u y| := by
      simpa only [sub_zero, zero_sub, abs_neg] using
        (abs_sub_le (u x) 0 (u y))
    have hcoefficient_far :
        2 * A * (1 + theta⁻¹) ^ s ≤ B + 2 * A * (1 + theta⁻¹) ^ s := by
      calc
        2 * A * (1 + theta⁻¹) ^ s = 0 + 2 * A * (1 + theta⁻¹) ^ s := by simp
        _ ≤ B + 2 * A * (1 + theta⁻¹) ^ s :=
          add_le_add hB le_rfl
    calc
      |u x - u y| ≤ |u x| + |u y| := htriangle
      _ ≤ A * (1 + theta⁻¹) ^ s * rho ^ s +
          A * (1 + theta⁻¹) ^ s * rho ^ s := add_le_add hbound_x hbound_y
      _ = (2 * (A * (1 + theta⁻¹) ^ s)) * rho ^ s := by
        rw [← add_mul, two_mul]
      _ = (2 * A * (1 + theta⁻¹) ^ s) * rho ^ s := by
        rw [← mul_assoc]
      _ ≤ (B + 2 * A * (1 + theta⁻¹) ^ s) * rho ^ s :=
        mul_le_mul_of_nonneg_right hcoefficient_far hrpow_nonneg

end MathLeanDirichletHeatKernelBounds.Internal
