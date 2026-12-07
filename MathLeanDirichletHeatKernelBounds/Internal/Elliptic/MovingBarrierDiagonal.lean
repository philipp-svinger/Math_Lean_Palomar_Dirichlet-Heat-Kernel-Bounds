/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.ParabolicCampanato

/-! The diagonal evaluation of the moving stationary barrier is continuous. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Set

/-- The spatial modulus of each barrier and the variation of barriers at
a fixed point control the diagonal moving denominator. -/
theorem moving_barrier_diagonal_continuousOn
    {d : ℕ} {s σ γ H B : ℝ} (hs : 0 < s) (hσ : 0 < σ) (hσs : σ ≤ s)
    (hγ : 0 ≤ γ) (hH : 0 ≤ H) (hB : 0 ≤ B) (Ω : Set (Space d)) (A : Set (SpaceTime d))
    (ψ : SpaceTime d → Space d → ℝ)
    (hSpace : ∀ z ∈ A, ∀ w ∈ A, ‖z.2 - w.2‖ ≤ 1)
    (hDepth : ∀ z ∈ A, boundaryDistance Ω z.2 ≤ 1)
    (hHold : ∀ z ∈ A, ∀ x y, |ψ z x - ψ z y| ≤ H * ‖x - y‖ ^ s)
    (hVar : ∀ z ∈ A, ∀ w ∈ A, |ψ z z.2 - ψ w z.2| ≤
      B * (‖z.2 - w.2‖ ^ σ + |z.1 - w.1| ^ (σ / (2 * s))) * boundaryDistance Ω z.2 ^ γ) :
    ContinuousOn (fun z => ψ z z.2) A := by
  apply continuousOn_of_parabolicHolder_bound s σ hs hσ A (fun z => ψ z z.2) (H + B)
    (add_nonneg hH hB)
  intro z hz w hw
  let a := ‖z.2 - w.2‖ ^ σ
  let b := |z.1 - w.1| ^ (σ / (2 * s))
  have ha : 0 ≤ a := Real.rpow_nonneg (norm_nonneg _) _
  have hb : 0 ≤ b := Real.rpow_nonneg (abs_nonneg _) _
  have hRatio : boundaryDistance Ω z.2 ^ γ ≤ 1 :=
    Real.rpow_le_one (boundaryDistance_nonneg _ _) (hDepth z hz) hγ
  have hSpacePow : ‖z.2 - w.2‖ ^ s ≤ a :=
    Real.rpow_le_rpow_of_exponent_ge' (norm_nonneg _) (hSpace z hz w hw) hσ.le hσs
  calc
    _ ≤ |ψ z z.2 - ψ w z.2| + |ψ w z.2 - ψ w w.2| := abs_sub_le _ _ _
    _ ≤ B * (a + b) * boundaryDistance Ω z.2 ^ γ + H * ‖z.2 - w.2‖ ^ s :=
      add_le_add (hVar z hz w hw) (hHold w hw z.2 w.2)
    _ ≤ B * (a + b) + H * (a + b) :=
      add_le_add (mul_le_of_le_one_right (mul_nonneg hB (add_nonneg ha hb)) hRatio)
        (mul_le_mul_of_nonneg_left (hSpacePow.trans (le_add_of_nonneg_right hb)) hH)
    _ = (H + B) * (b + a) := by ring

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic

end
