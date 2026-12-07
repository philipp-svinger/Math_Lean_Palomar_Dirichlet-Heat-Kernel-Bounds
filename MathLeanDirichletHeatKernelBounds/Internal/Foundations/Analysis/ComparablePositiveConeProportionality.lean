/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import Mathlib.Algebra.Module.Pi
public import Mathlib.Algebra.Module.Submodule.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.Ring

/-! The order and linear-algebra endgame of the positive-solution uniqueness
argument. Global comparability of every nonzero nonnegative pair in the
submodule is an explicit hypothesis; no PDE comparison result is proved here. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

/-- If every pair of nonzero nonnegative functions in a real submodule is
globally comparable, every nonnegative member is a nonnegative multiple of
any fixed nonzero nonnegative member. No topology on the function carrier or
finite-dimensionality of the submodule is required. -/
theorem exists_nonneg_smul_eq_of_comparable_nonnegative_submodule
    {X : Type*} (V : Submodule ℝ (X → ℝ))
    (hcompare : ∀ f g : X → ℝ, f ∈ V → g ∈ V →
      (∀ x, 0 ≤ f x) → (∀ x, 0 ≤ g x) → f ≠ 0 → g ≠ 0 →
        ∃ M : ℝ, 0 < M ∧ (∀ x, f x ≤ M * g x) ∧ (∀ x, g x ≤ M * f x))
    (u v : X → ℝ) (hu : u ∈ V) (hv : v ∈ V)
    (hu_nonneg : ∀ x, 0 ≤ u x) (hv_nonneg : ∀ x, 0 ≤ v x)
    (hv_ne : v ≠ 0) :
    ∃ κ : ℝ, 0 ≤ κ ∧ u = κ • v := by
  classical
  have hv_positive : ∃ x : X, 0 < v x := by
    by_contra hnone
    apply hv_ne
    funext x
    change v x = 0
    exact le_antisymm (le_of_not_gt (fun hx => hnone ⟨x, hx⟩)) (hv_nonneg x)
  obtain ⟨x₀, hx₀⟩ := hv_positive
  let A : Set ℝ := {k | 0 ≤ k ∧ ∀ x, k * v x ≤ u x}
  have hzero : (0 : ℝ) ∈ A := by
    refine ⟨le_refl 0, ?_⟩
    intro x
    simpa only [zero_mul] using hu_nonneg x
  have hA_nonempty : A.Nonempty := ⟨0, hzero⟩
  have hA_bdd : BddAbove A := by
    refine ⟨u x₀ / v x₀, ?_⟩
    intro k hk
    exact (le_div_iff₀ hx₀).2 (hk.2 x₀)
  let κ : ℝ := sSup A
  have hκ_nonneg : 0 ≤ κ := le_csSup hA_bdd hzero
  have hκ_le (x : X) : κ * v x ≤ u x := by
    by_cases hx : v x = 0
    · simpa only [hx, mul_zero] using hu_nonneg x
    · have hx_pos : 0 < v x := lt_of_le_of_ne (hv_nonneg x) (Ne.symm hx)
      have hsup : κ ≤ u x / v x := by
        apply csSup_le hA_nonempty
        intro k hk
        exact (le_div_iff₀ hx_pos).2 (hk.2 x)
      exact (le_div_iff₀ hx_pos).1 hsup
  let w : X → ℝ := u - κ • v
  have hw_mem : w ∈ V := V.sub_mem hu (V.smul_mem κ hv)
  have hw_nonneg (x : X) : 0 ≤ w x := by
    change 0 ≤ u x - κ * v x
    exact sub_nonneg.mpr (hκ_le x)
  by_cases hw_zero : w = 0
  · refine ⟨κ, hκ_nonneg, ?_⟩
    funext x
    have hpoint := congrFun hw_zero x
    change u x - κ * v x = 0 at hpoint
    change u x = κ * v x
    exact sub_eq_zero.mp hpoint
  · obtain ⟨N, hN, _hfirst, hsecond⟩ :=
      hcompare w v hw_mem hv hw_nonneg hv_nonneg hw_zero hv_ne
    have hsmall (x : X) : N⁻¹ * v x ≤ w x := by
      calc
        N⁻¹ * v x ≤ N⁻¹ * (N * w x) :=
          mul_le_mul_of_nonneg_left (hsecond x) (inv_nonneg.mpr hN.le)
        _ = w x := by rw [← mul_assoc, inv_mul_cancel₀ hN.ne', one_mul]
    have hnew : κ + N⁻¹ ∈ A := by
      refine ⟨add_nonneg hκ_nonneg (inv_nonneg.mpr hN.le), ?_⟩
      intro x
      have hx := hsmall x
      change N⁻¹ * v x ≤ u x - κ * v x at hx
      calc
        (κ + N⁻¹) * v x = κ * v x + N⁻¹ * v x := add_mul _ _ _
        _ ≤ κ * v x + (u x - κ * v x) := add_le_add (le_refl (κ * v x)) hx
        _ = u x := by ring
    have hle : κ + N⁻¹ ≤ κ := le_csSup hA_bdd hnew
    have hlt : κ < κ + N⁻¹ := lt_add_of_pos_right κ (inv_pos.mpr hN)
    exact (not_le_of_gt hlt hle).elim

end MathLeanDirichletHeatKernelBounds.Internal
