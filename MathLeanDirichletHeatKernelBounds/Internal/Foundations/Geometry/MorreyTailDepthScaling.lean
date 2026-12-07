/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.BoundaryDistance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The exact powers in the weighted annular estimate. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

/-- The maximum of radius and center depth grows at most as the radius. -/
theorem max_depth_le_mul_max_depth {r c D : ℝ} (hc : 1 ≤ c) (hD : 0 ≤ D) :
    max (c * r) D ≤ c * max r D := by
  apply max_le
  · exact mul_le_mul_of_nonneg_left (le_max_left _ _) (zero_le_one.trans hc)
  · exact (le_mul_of_one_le_left hD hc).trans
      (mul_le_mul_of_nonneg_left (le_max_right _ _) (zero_le_one.trans hc))

/-- Absorb the loss of a depth factor into the change of scale. -/
theorem morrey_depth_weight_radius_le {s p r R D : ℝ} (hs : 0 ≤ s)
    (hr : 0 < r) (hR : 0 < R) (hrR : r ≤ R) (hD : 0 ≤ D) :
    (max r D) ^ (-s) * r ^ p ≤ (r / R) ^ (p - s) * ((max R D) ^ (-s) * R ^ p) := by
  let c := R / r
  let U := max r D
  let V := max R D
  have hc : 1 ≤ c := (one_le_div hr).2 hrR
  have hc₀ : 0 < c := zero_lt_one.trans_le hc
  have hU : 0 < U := hr.trans_le (le_max_left _ _)
  have hV : 0 < V := hR.trans_le (le_max_left _ _)
  have hcr : c * r = R := div_mul_cancel₀ _ hr.ne'
  have hVU : V ≤ c * U := by
    simpa only [hcr] using max_depth_le_mul_max_depth (r := r) hc hD
  have hpow := Real.rpow_le_rpow_of_nonpos hV hVU (neg_nonpos.mpr hs)
  have hweight : U ^ (-s) ≤ c ^ s * V ^ (-s) := by
    have he := mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg hc₀.le s)
    rw [Real.mul_rpow hc₀.le hU.le, ← mul_assoc, ← Real.rpow_add hc₀,
      add_neg_cancel, Real.rpow_zero, one_mul] at he
    exact he
  have hScale : c ^ s * r ^ p = (r / R) ^ (p - s) * R ^ p := by
    change (R / r) ^ s * r ^ p = (r / R) ^ (p - s) * R ^ p
    rw [Real.div_rpow hR.le hr.le, Real.div_rpow hr.le hR.le]
    calc
      _ = (r ^ p / r ^ s) * R ^ s := by ring
      _ = r ^ (p - s) * R ^ s := by rw [← Real.rpow_sub hr]
      _ = _ := by
        rw [div_eq_mul_inv, mul_assoc, ← Real.rpow_neg hR.le, ← Real.rpow_add hR,
          show -(p - s) + p = s by ring]
  calc
    U ^ (-s) * r ^ p ≤ (c ^ s * V ^ (-s)) * r ^ p :=
      mul_le_mul_of_nonneg_right hweight (Real.rpow_nonneg hr.le _)
    _ = _ := by
      change (c ^ s * V ^ (-s)) * r ^ p = (r / R) ^ (p - s) * (V ^ (-s) * R ^ p)
      rw [show (c ^ s * V ^ (-s)) * r ^ p = (c ^ s * r ^ p) * V ^ (-s) by ring, hScale]
      ring

/-- The comparison contribution of a ball at a geometric enlargement has
the exact decay exponent used in the modified-tail sum. -/
theorem morrey_homogeneous_annular_coefficient_le
    (d : ℕ) {s σ ε r R c D : ℝ} (hs : 0 ≤ s)
    (hr : 0 < r) (hR : 0 < R) (hc : 1 ≤ c) (hD : 0 ≤ D) :
    let p := (d : ℝ) + 2 * s
    let a := 2 * s - σ
    let b := c * r
    (max r D) ^ (-s) * r ^ p * r ^ a * b ^ (-((d : ℝ) + a)) *
      ((max b D) ^ s * b ^ (-2 * s) * (b / R) ^ (p - ε)) ≤
        (r / R) ^ (p - ε) * c ^ (σ - s - ε) := by
  intro p a b
  have hc₀ : 0 < c := zero_lt_one.trans_le hc
  have hU : 0 < max r D := hr.trans_le (le_max_left _ _)
  have hb : 0 < b := mul_pos hc₀ hr
  have hDepth := Real.rpow_le_rpow (show 0 ≤ max b D from (hb.trans_le (le_max_left _ _)).le)
    (max_depth_le_mul_max_depth (r := r) hc hD) hs
  rw [Real.mul_rpow hc₀.le hU.le] at hDepth
  have hDepth' : (max r D) ^ (-s) * (max b D) ^ s ≤ c ^ s := by
    apply (mul_le_mul_of_nonneg_left hDepth (Real.rpow_nonneg hU.le _)).trans_eq
    rw [show (max r D) ^ (-s) * (c ^ s * (max r D) ^ s) =
      c ^ s * ((max r D) ^ (-s) * (max r D) ^ s) by ring,
      ← Real.rpow_add hU, neg_add_cancel, Real.rpow_zero, mul_one]
  calc
    _ = ((max r D) ^ (-s) * (max b D) ^ s) *
        (r ^ p * r ^ a * b ^ (-((d : ℝ) + a)) * b ^ (-2 * s) * (b / R) ^ (p - ε)) := by ring
    _ ≤ c ^ s * (r ^ p * r ^ a * b ^ (-((d : ℝ) + a)) * b ^ (-2 * s) * (b / R) ^ (p - ε)) :=
      mul_le_mul_of_nonneg_right hDepth' (by positivity)
    _ = _ := by
      rw [show b / R = c * (r / R) from mul_div_assoc ..,
        Real.mul_rpow hc₀.le (div_nonneg hr.le hR.le)]
      change c ^ s * (r ^ p * r ^ a * (c * r) ^ (-((d : ℝ) + a)) *
        (c * r) ^ (-2 * s) * (c ^ (p - ε) * (r / R) ^ (p - ε))) = _
      rw [Real.mul_rpow hc₀.le hr.le, Real.mul_rpow hc₀.le hr.le]
      calc
        _ = (r ^ p * r ^ a * r ^ (-((d : ℝ) + a)) * r ^ (-2 * s)) *
            (c ^ s * c ^ (-((d : ℝ) + a)) * c ^ (-2 * s) * c ^ (p - ε)) *
            (r / R) ^ (p - ε) := by ring
        _ = _ := by
          simp only [← Real.rpow_add hr, ← Real.rpow_add hc₀]
          rw [show p + a + -((d : ℝ) + a) + -2 * s = 0 by dsimp only [p]; ring,
            show s + -((d : ℝ) + a) + -2 * s + (p - ε) = σ - s - ε by
              dsimp only [p, a]; ring, Real.rpow_zero, one_mul, mul_comm]

/-- Move the radius at the inner edge of each annulus to its outer edge. -/
theorem morrey_annulus_inner_radius_factor
    (d : ℕ) {a ρ θ : ℝ} (hρ : 0 < ρ) (hθ : 0 < θ) (j : ℕ) :
    (ρ / θ) ^ a * (θ ^ j * (ρ / θ)) ^ (-((d : ℝ) + a)) =
      θ ^ (d : ℝ) * ρ ^ a * (θ ^ j * ρ) ^ (-((d : ℝ) + a)) := by
  rw [show θ ^ j * (ρ / θ) = (θ ^ j * ρ) / θ from (mul_div_assoc ..).symm,
    Real.div_rpow hρ.le hθ.le, Real.div_rpow (by positivity) hθ.le]
  calc
    _ = (θ ^ (-(d : ℝ) - a) * θ ^ a)⁻¹ * ρ ^ a * (θ ^ j * ρ) ^ (-((d : ℝ) + a)) := by
      rw [show -((d : ℝ) + a) = -(d : ℝ) - a by ring]
      ring
    _ = _ := by
      rw [← Real.rpow_add hθ, show -(d : ℝ) - a + a = -(d : ℝ) by ring,
        Real.rpow_neg hθ.le, inv_inv]

/-- The contribution paid for by the correction section norm is summable
with exponent `-d-2s+σ` after the center depth has been accounted for. -/
theorem morrey_correction_annular_coefficient_le
    (d : ℕ) {s σ r R c D : ℝ} (hs : 0 ≤ s)
    (hr : 0 < r) (hR : 0 < R) (hrR : r ≤ R) (hc : 1 ≤ c) (hD : 0 ≤ D) :
    let p := (d : ℝ) + 2 * s
    let a := 2 * s - σ
    let b := c * r
    (max r D) ^ (-s) * r ^ p * r ^ a * b ^ (-((d : ℝ) + a)) *
      ((max R D) ^ s * R ^ (-2 * s)) ≤ c ^ (-((d : ℝ) + a)) := by
  intro p a b
  have hc₀ : 0 < c := zero_lt_one.trans_le hc
  have hL : 0 < max R D := hR.trans_le (le_max_left _ _)
  have hWeight := morrey_depth_weight_radius_le (p := 2 * s) hs hr hR hrR hD
  have hW : (max r D) ^ (-s) * r ^ (2 * s) ≤ (max R D) ^ (-s) * R ^ (2 * s) :=
    hWeight.trans (mul_le_of_le_one_left (by positivity)
      (Real.rpow_le_one (div_nonneg hr.le hR.le) ((div_le_one hR).2 hrR) (by linarith)))
  have hRad : r ^ p * r ^ a * b ^ (-((d : ℝ) + a)) = r ^ (2 * s) * c ^ (-((d : ℝ) + a)) := by
    change r ^ p * r ^ a * (c * r) ^ (-((d : ℝ) + a)) = _
    rw [Real.mul_rpow hc₀.le hr.le,
      show r ^ p * r ^ a * (c ^ (-((d : ℝ) + a)) * r ^ (-((d : ℝ) + a))) =
        (r ^ p * r ^ a * r ^ (-((d : ℝ) + a))) * c ^ (-((d : ℝ) + a)) by ring,
      ← Real.rpow_add hr, ← Real.rpow_add hr,
      show p + a + -((d : ℝ) + a) = 2 * s by dsimp only [p]; ring]
  calc
    _ = (max r D) ^ (-s) * (r ^ p * r ^ a * b ^ (-((d : ℝ) + a))) *
        ((max R D) ^ s * R ^ (-2 * s)) := by ring
    _ = ((max r D) ^ (-s) * r ^ (2 * s)) *
        ((max R D) ^ s * R ^ (-2 * s)) * c ^ (-((d : ℝ) + a)) := by rw [hRad]; ring
    _ ≤ ((max R D) ^ (-s) * R ^ (2 * s)) *
        ((max R D) ^ s * R ^ (-2 * s)) * c ^ (-((d : ℝ) + a)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hW (by positivity)) (by positivity)
    _ = _ := by
      rw [show ((max R D) ^ (-s) * R ^ (2 * s)) * ((max R D) ^ s * R ^ (-2 * s)) =
        ((max R D) ^ (-s) * (max R D) ^ s) * (R ^ (2 * s) * R ^ (-2 * s)) by ring,
        ← Real.rpow_add hL, ← Real.rpow_add hR, neg_add_cancel,
        show 2 * s + -2 * s = 0 by ring,
        Real.rpow_zero, Real.rpow_zero, one_mul, one_mul]

end MathLeanDirichletHeatKernelBounds.Internal
