/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Interface.Definitions
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum

/-! Elementary point, profile, and penalty normalization
used in the one-phase blowup argument. -/

@[expose] public section

noncomputable section

open Filter Metric
open scoped Topology

namespace MathLeanDirichletHeatKernelBounds.Internal

/-- The points and scale in the one-phase blowup normalization have the stated
distances, a half-unit rescaled point, and the exact affine reconstruction. -/
theorem onePhase_blowup_point_geometry {d : ℕ} (x y : Space d) (hxy : x ≠ y) :
    let r : ℝ := dist x y
    let rho : ℝ := r / 4
    let z : Space d := (1 / 8 : ℝ) • x + (7 / 8 : ℝ) • y
    let zeta : Space d := rho⁻¹ • (z - y)
    0 < rho ∧ dist z y = r / 8 ∧ dist z x = 7 * r / 8 ∧
      ‖zeta‖ = 1 / 2 ∧ y + rho • zeta = z := by
  dsimp only
  let r : ℝ := dist x y
  let rho : ℝ := r / 4
  let z : Space d := (1 / 8 : ℝ) • x + (7 / 8 : ℝ) • y
  let zeta : Space d := rho⁻¹ • (z - y)
  have hr : 0 < r := by
    dsimp [r]
    exact dist_pos.mpr hxy
  have hrho : 0 < rho := by
    dsimp [rho]
    exact div_pos hr (by norm_num)
  have hzY : z - y = (1 / 8 : ℝ) • (x - y) := by
    dsimp [z]
    module
  have hzX : z - x = (7 / 8 : ℝ) • (y - x) := by
    dsimp [z]
    module
  have hdistZY : dist z y = r / 8 := by
    calc
      dist z y = ‖z - y‖ := dist_eq_norm _ _
      _ = ‖(1 / 8 : ℝ) • (x - y)‖ := by rw [hzY]
      _ = (1 / 8 : ℝ) * ‖x - y‖ := by
        rw [norm_smul, Real.norm_eq_abs]
        norm_num
      _ = r / 8 := by
        dsimp [r]
        rw [dist_eq_norm]
        ring
  have hdistZX : dist z x = 7 * r / 8 := by
    calc
      dist z x = ‖z - x‖ := dist_eq_norm _ _
      _ = ‖(7 / 8 : ℝ) • (y - x)‖ := by rw [hzX]
      _ = (7 / 8 : ℝ) * ‖y - x‖ := by
        rw [norm_smul, Real.norm_eq_abs]
        norm_num
      _ = (7 / 8 : ℝ) * dist x y := by
        rw [← dist_eq_norm y x, dist_comm]
      _ = 7 * r / 8 := by
        dsimp [r]
        ring
  have hnormZY : ‖z - y‖ = rho / 2 := by
    rw [← dist_eq_norm, hdistZY]
    dsimp [rho, r]
    ring
  have hnormZeta : ‖zeta‖ = 1 / 2 := by
    calc
      ‖zeta‖ = ‖rho⁻¹‖ * ‖z - y‖ := by
        dsimp [zeta]
        rw [norm_smul, Real.norm_eq_abs]
      _ = rho⁻¹ * (rho / 2) := by
        have hinvNorm : ‖rho⁻¹‖ = rho⁻¹ := by
          rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hrho)]
        rw [hinvNorm, hnormZY]
      _ = (rho⁻¹ * rho) / 2 := by ring
      _ = 1 / 2 := by rw [inv_mul_cancel₀ hrho.ne']
  have hrhoZeta : rho • zeta = z - y := by
    dsimp [zeta]
    rw [smul_smul, mul_inv_cancel₀ hrho.ne', one_smul]
  have haffine : y + rho • zeta = z := by
    rw [hrhoZeta]
    simp
  exact ⟨hrho, hdistZY, hdistZX, hnormZeta, haffine⟩

/-- The actual rescaled profile inherits its unit value and its local supremum
bound from the physical local bound and the explicit lower-value input. -/
theorem onePhase_blowup_normalized_profile_bounds {d : ℕ}
    (u : Space d → ℝ) (y z : Space d) (rho S c : ℝ)
    (hy : u y = 0) (hrho : 0 < rho) (hc : 0 < c) (hS : 0 < S)
    (hlocal : ∀ q ∈ ball y (2 * rho), 0 ≤ u q ∧ u q ≤ S)
    (hlower : c * S ≤ u z) :
    let v : Space d → ℝ := fun x => (u z)⁻¹ * u (y + rho • x)
    let zeta : Space d := rho⁻¹ • (z - y)
    v 0 = 0 ∧ v zeta = 1 ∧
      ∀ x ∈ ball (0 : Space d) 2, 0 ≤ v x ∧ v x ≤ c⁻¹ := by
  let v : Space d → ℝ := fun x => (u z)⁻¹ * u (y + rho • x)
  let zeta : Space d := rho⁻¹ • (z - y)
  change v 0 = 0 ∧ v zeta = 1 ∧
    ∀ x ∈ ball (0 : Space d) 2, 0 ≤ v x ∧ v x ≤ c⁻¹
  have hball {x : Space d} (hx : x ∈ ball (0 : Space d) 2) :
      y + rho • x ∈ ball y (2 * rho) := by
    have hxnorm : ‖x‖ < 2 := by
      simpa only [Metric.mem_ball, dist_zero_right] using hx
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_eq_abs, abs_of_pos hrho]
    exact (mul_lt_mul_of_pos_left hxnorm hrho).trans_eq (by ring)
  have hscale : (u z)⁻¹ * S ≤ c⁻¹ := by
    calc
      (u z)⁻¹ * S = S / (u z) := by
        rw [div_eq_mul_inv]
        ring
      _ ≤ 1 / c := (div_le_div_iff₀ (show 0 < u z by
          exact lt_of_lt_of_le (mul_pos hc hS) hlower) hc).2 (by
            nlinarith [hlower])
      _ = c⁻¹ := by rw [one_div]
  refine ⟨?_, ?_, ?_⟩
  · change (u z)⁻¹ * u (y + rho • (0 : Space d)) = 0
    simp [hy]
  · change (u z)⁻¹ * u (y + rho • zeta) = 1
    have hzeta : rho • zeta = z - y := by
      dsimp [zeta]
      rw [smul_smul, mul_inv_cancel₀ hrho.ne', one_smul]
    have hrec : y + rho • zeta = z := by
      rw [hzeta]
      module
    rw [hrec]
    exact inv_mul_cancel₀ (ne_of_gt (lt_of_lt_of_le (mul_pos hc hS) hlower))
  · intro x hx
    obtain ⟨hu0, huS⟩ := hlocal (y + rho • x) (hball hx)
    constructor
    · exact mul_nonneg (inv_nonneg.mpr
        (le_of_lt (lt_of_lt_of_le (mul_pos hc hS) hlower))) hu0
    · calc
        v x ≤ (u z)⁻¹ * S := mul_le_mul_of_nonneg_left huS
          (inv_nonneg.mpr (le_of_lt
            (lt_of_lt_of_le (mul_pos hc hS) hlower)))
        _ ≤ c⁻¹ := hscale

/-- The normalized one-phase penalty tends to zero when its physical height
diverges and the radius lies in `(0,1]`; the vanishing factor is derived from
the height lower bound. -/
theorem onePhase_blowup_penalty_vanishes
    {s M c : ℝ} (hs : 0 ≤ s) (hM : 0 ≤ M) (hc : 0 < c)
    (rho S h : ℕ → ℝ)
    (hrho : ∀ n, 0 < rho n) (hrho_le : ∀ n, rho n ≤ 1)
    (hS : ∀ n, 0 < S n) (hS_atTop : Tendsto S atTop atTop)
    (hlower : ∀ n, c * S n ≤ h n) :
    (∀ n, 0 ≤ M * ((h n)⁻¹) ^ 2 * (rho n) ^ (2 * s)) ∧
      Tendsto (fun n => M * ((h n)⁻¹) ^ 2 * (rho n) ^ (2 * s))
        atTop (𝓝 0) := by
  have hcs : Tendsto (fun n => c * S n) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos hc).2 hS_atTop
  have hhat : Tendsto h atTop atTop :=
    tendsto_atTop_mono' atTop (Eventually.of_forall hlower) hcs
  have hhpos (n : ℕ) : 0 < h n :=
    lt_of_lt_of_le (mul_pos hc (hS n)) (hlower n)
  have hinv_nonneg (n : ℕ) : 0 ≤ (h n)⁻¹ := (inv_pos.mpr (hhpos n)).le
  have hinv_sq_nonneg (n : ℕ) : 0 ≤ ((h n)⁻¹) ^ 2 := by
    rw [pow_two]
    exact mul_nonneg (hinv_nonneg n) (hinv_nonneg n)
  have hInv : Tendsto (fun n => (h n)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hhat
  have hInvSq : Tendsto (fun n => ((h n)⁻¹) ^ 2) atTop (𝓝 0) := by
    simpa only [pow_two, mul_zero] using hInv.mul hInv
  have hsmall : Tendsto (fun n => M * ((h n)⁻¹) ^ 2) atTop (𝓝 0) := by
    simpa only [mul_zero] using hInvSq.const_mul M
  have hpower_le_one (n : ℕ) : (rho n) ^ (2 * s) ≤ 1 :=
    Real.rpow_le_one (le_of_lt (hrho n)) (hrho_le n) (by nlinarith [hs])
  have hcoeff_nonneg (n : ℕ) :
      0 ≤ M * ((h n)⁻¹) ^ 2 * (rho n) ^ (2 * s) :=
    mul_nonneg (mul_nonneg hM (hinv_sq_nonneg n))
      (Real.rpow_nonneg (le_of_lt (hrho n)) _)
  have hcoeff_le (n : ℕ) :
      M * ((h n)⁻¹) ^ 2 * (rho n) ^ (2 * s) ≤ M * ((h n)⁻¹) ^ 2 := by
    calc
      M * ((h n)⁻¹) ^ 2 * (rho n) ^ (2 * s) =
          (M * ((h n)⁻¹) ^ 2) * (rho n) ^ (2 * s) := rfl
      _ ≤ (M * ((h n)⁻¹) ^ 2) * 1 :=
        mul_le_mul_of_nonneg_left (hpower_le_one n)
          (mul_nonneg hM (hinv_sq_nonneg n))
      _ = M * ((h n)⁻¹) ^ 2 := by ring
  exact ⟨hcoeff_nonneg, squeeze_zero hcoeff_nonneg hcoeff_le hsmall⟩

end MathLeanDirichletHeatKernelBounds.Internal
