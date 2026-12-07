/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Scalar limits of almost-minimizing quadratic perturbations. The forcing
coefficient stays explicit, so this lemma cannot hide an energy normalization. -/

@[expose] public section

open Filter
open scoped Topology

namespace MathLeanDirichletHeatKernelBounds.Internal

/-- A vanishing perturbation error and an upper bound on the quadratic term
force the limiting linear coefficient to vanish. No strict positivity of the
errors, square-root choice, or convergence of the quadratic coefficients is
required. -/
theorem linear_coefficient_eq_zero_of_quadratic_perturbations
    (a b ε : ℕ → ℝ) (A C : ℝ) (hC : 0 ≤ C)
    (ha : Tendsto a atTop (𝓝 A)) (hε : Tendsto ε atTop (𝓝 0))
    (hb : ∀ n, b n ≤ C)
    (hvariation : ∀ n t, 0 ≤ t * a n + t ^ 2 * b n + ε n) : A = 0 := by
  have hlimit (t : ℝ) : 0 ≤ t * A + t ^ 2 * C := by
    have ht := ((ha.const_mul t).add_const (t ^ 2 * C)).add hε
    have hnonneg : ∀ n, 0 ≤ t * a n + t ^ 2 * C + ε n := by
      intro n
      exact (hvariation n t).trans
        (add_le_add (add_le_add le_rfl
          (mul_le_mul_of_nonneg_left (hb n) (sq_nonneg t))) le_rfl)
    simpa only [add_zero] using ge_of_tendsto ht (Eventually.of_forall hnonneg)
  let t : ℝ := -A / (C + 1)
  have hden : C + 1 ≠ 0 := ne_of_gt (by linarith)
  have ht : t * (C + 1) = -A := by
    dsimp [t]
    exact div_mul_cancel₀ (-A) hden
  have hmul := congrArg (fun z : ℝ => t * z) ht
  have hsq : t ^ 2 = 0 := by
    nlinarith [hlimit t, sq_nonneg t]
  have htzero : t = 0 := sq_eq_zero_iff.mp hsq
  rw [htzero, zero_mul] at ht
  linarith

/-- In the limit of the quadratic first variation, the unhalved energy contributes `2 * A`. A
forcing coefficient of one gives `2 * A = F`, while a coefficient of two gives `A = F`. -/
theorem quadratic_firstVariation_limit
    (a b f ε : ℕ → ℝ) (A F C κ : ℝ) (hC : 0 ≤ C)
    (ha : Tendsto a atTop (𝓝 A)) (hf : Tendsto f atTop (𝓝 F))
    (hε : Tendsto ε atTop (𝓝 0)) (hb : ∀ n, b n ≤ C)
    (hvariation : ∀ n t, 0 ≤ 2 * t * a n + t ^ 2 * b n - κ * t * f n + ε n) :
    2 * A = κ * F := by
  have h := linear_coefficient_eq_zero_of_quadratic_perturbations
    (fun n => 2 * a n - κ * f n) b ε (2 * A - κ * F) C hC
    ((ha.const_mul 2).sub (hf.const_mul κ)) hε hb (by
      intro n t
      convert hvariation n t using 1
      ring)
  exact sub_eq_zero.mp h

end MathLeanDirichletHeatKernelBounds.Internal
