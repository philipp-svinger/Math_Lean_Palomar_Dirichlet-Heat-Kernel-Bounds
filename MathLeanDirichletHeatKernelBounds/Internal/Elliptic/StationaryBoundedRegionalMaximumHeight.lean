/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.StationaryBoundedRegionalMaximum
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.Tactic.Ring

/-! The regional maximum principle at an arbitrary positive height, with the
normalization performed on the actual function and energy pairings. -/

@[expose] public section
noncomputable section
namespace MathLeanDirichletHeatKernelBounds.Internal
open MeasureTheory Metric Set Variational
open scoped ENNReal

/-- Scalar normalization preserves the regional carrier and the homogeneous
pairing equation; a positive global upper bound attained inside is constant. -/
theorem stationary_bounded_regional_maximum_at_height
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ}
    (hs : 0 < s) (hs1 : s < 1) (hlower : 0 < lower) (hupper : lower ≤ upper)
    (K : Space d → Space d → ℝ≥0∞)
    (hK : IsEllipticKernel s lower upper (fun _ : ℝ => K))
    (x₀ : Space d) (R : ℝ) (hR : 0 < R) (H : ℝ) (hH : 0 < H)
    (v : Space d → ℝ) (hv : Continuous v)
    (hrange : ∀ x, 0 ≤ v x ∧ v x ≤ H) (hcenter : v x₀ = H)
    (hlocal : MemLocalEnergy s (ball x₀ R) (ball x₀ (2 * R)) v)
    (hform : ∀ p : HsZero d s (ball x₀ R),
      energyForm (fun _ : ℝ => K) 0 v (Hs.toL2 s (p : Hs d s)) = 0) :
    ∀ x, v x = H := by
  let u : Space d → ℝ := fun x => H⁻¹ * v x
  have hu : Continuous u := continuous_const.mul hv
  have hurange (x : Space d) : 0 ≤ u x ∧ u x ≤ 1 := by
    refine ⟨mul_nonneg (inv_nonneg.mpr hH.le) (hrange x).1, ?_⟩
    calc
      u x ≤ H⁻¹ * H := mul_le_mul_of_nonneg_left (hrange x).2 (inv_nonneg.mpr hH.le)
      _ = 1 := inv_mul_cancel₀ hH.ne'
  have hucenter : u x₀ = 1 := by
    dsimp [u]
    rw [hcenter, inv_mul_cancel₀ hH.ne']
  have hulocal : MemLocalEnergy s (ball x₀ R) (ball x₀ (2 * R)) u := by
    refine ⟨hu.aemeasurable, hlocal.2.1.const_mul H⁻¹, ?_⟩
    change fractionalEnergy s (ball x₀ R) (ball x₀ (2 * R)) (fun x => H⁻¹ * v x) < ⊤
    rw [fractionalEnergy_smul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hlocal.2.2
  have huscale (p : Space d → ℝ) :
      energyForm (fun _ : ℝ => K) 0 u p =
        H⁻¹ * energyForm (fun _ : ℝ => K) 0 v p := by
    have hi (x y : Space d) :
        (u x - u y) * (p x - p y) * (K x y).toReal =
          H⁻¹ * ((v x - v y) * (p x - p y) * (K x y).toReal) := by
      dsimp [u]
      ring
    unfold energyForm
    simp_rw [hi, integral_const_mul]
    ring
  have huform (p : HsZero d s (ball x₀ R)) :
      energyForm (fun _ : ℝ => K) 0 u (Hs.toL2 s (p : Hs d s)) = 0 := by
    rw [huscale, hform, mul_zero]
  have hmax := stationary_bounded_regional_maximum hd hs hs1 hlower hupper
    K hK x₀ R hR u hu hurange hucenter hulocal huform
  intro x
  have hx := congrArg (fun z : ℝ => H * z) (hmax x)
  simpa only [u, ← mul_assoc, mul_inv_cancel₀ hH.ne', one_mul, mul_one] using hx

end MathLeanDirichletHeatKernelBounds.Internal
