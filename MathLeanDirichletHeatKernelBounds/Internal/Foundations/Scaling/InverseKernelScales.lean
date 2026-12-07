/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.KernelScaling
import Mathlib.Tactic.Ring

/-! Inverse choice of an elliptic kernel before two actual spatial rescalings. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open scoped ENNReal

/-- An inverse-scaled kernel, chosen before the translation center, returns
exactly the prescribed kernel after the two spatial scales. The equality is
in ENNReal, including the diagonal, and uses no homogeneity assumption. -/
theorem exists_ellipticKernel_inverse_two_spatial_scales
    {d : ℕ} {s lower upper : ℝ}
    (K0 : Space d → Space d → ℝ≥0∞)
    (hK : IsEllipticKernel s lower upper (fun _ : ℝ => K0))
    (htrans : ∀ x y c : Space d, K0 (x + c) (y + c) = K0 x y)
    (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    ∃ L : Space d → Space d → ℝ≥0∞,
      IsEllipticKernel s lower upper (fun _ : ℝ => L) ∧
      (∀ x y c : Space d, L (x + c) (y + c) = L x y) ∧
      ∀ x₀ : Space d, ∀ t : ℝ, ∀ x y : Space d,
        rescaleKernel
          (rescaleKernel (fun _ : ℝ => L) s 0 x₀ a ha
            (LinearIsometryEquiv.refl ℝ (Space d)))
          s 0 (0 : Space d) b hb (LinearIsometryEquiv.refl ℝ (Space d)) t x y =
            K0 x y := by
  let p : ℝ := (d : ℝ) + 2 * s
  let q : ℝ := (a * b)⁻¹
  have hab : 0 < a * b := mul_pos ha hb
  have hq : 0 < q := inv_pos.mpr hab
  let L : Space d → Space d → ℝ≥0∞ := fun x y =>
    ENNReal.ofReal (q ^ p) * K0 (q • x) (q • y)
  have hLkernel : (fun _ : ℝ => L) =
      rescaleKernel (fun _ : ℝ => K0) s 0 (0 : Space d) q hq
        (LinearIsometryEquiv.refl ℝ (Space d)) := by
    funext t x y
    simp only [rescaleKernel, spatialAffine_apply, LinearIsometryEquiv.coe_refl,
      id_eq, zero_add]
    rfl
  have hL : IsEllipticKernel s lower upper (fun _ : ℝ => L) := by
    rw [hLkernel]
    exact IsEllipticKernel.rescale hK 0 (0 : Space d) q hq
      (LinearIsometryEquiv.refl ℝ (Space d))
  have hLtrans : ∀ x y c : Space d, L (x + c) (y + c) = L x y := by
    intro x y c
    dsimp only [L]
    rw [smul_add, smul_add, htrans (q • x) (q • y) (q • c)]
  have hcoeff : b ^ p * (a ^ p * q ^ p) = 1 := by
    dsimp only [q]
    rw [Real.inv_rpow hab.le]
    calc
      _ = (a * b) ^ p * ((a * b) ^ p)⁻¹ := by
        rw [Real.mul_rpow ha.le hb.le]
        ring
      _ = 1 := mul_inv_cancel₀ (Real.rpow_pos_of_pos hab p).ne'
  have hcoeffE : ENNReal.ofReal (b ^ p) *
      (ENNReal.ofReal (a ^ p) * ENNReal.ofReal (q ^ p)) = 1 := by
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg ha.le p),
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hb.le p), hcoeff, ENNReal.ofReal_one]
  refine ⟨L, hL, hLtrans, ?_⟩
  intro x₀ t x y
  have harg (z : Space d) : q • (x₀ + a • (b • z)) = q • x₀ + z := by
    calc
      _ = q • x₀ + (q * (a * b)) • z := by
        simp only [smul_add, smul_smul]
      _ = q • x₀ + z := by
        rw [show q * (a * b) = 1 from inv_mul_cancel₀ hab.ne', one_smul]
  simp only [rescaleKernel, spatialAffine_apply, LinearIsometryEquiv.coe_refl,
    id_eq, zero_add]
  change ENNReal.ofReal (b ^ p) * (ENNReal.ofReal (a ^ p) *
    (ENNReal.ofReal (q ^ p) * K0 (q • (x₀ + a • (b • x)))
      (q • (x₀ + a • (b • y))))) = K0 x y
  rw [harg x, harg y, add_comm (q • x₀) x, add_comm (q • x₀) y,
    htrans x y (q • x₀)]
  calc
    _ = (ENNReal.ofReal (b ^ p) *
        (ENNReal.ofReal (a ^ p) * ENNReal.ofReal (q ^ p))) * K0 x y := by
      ac_rfl
    _ = K0 x y := by rw [hcoeffE, one_mul]

end MathLeanDirichletHeatKernelBounds.Internal
