/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A uniform numerical threshold for the measure-shrinking positivity step. -/

@[expose] public section

namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

/-- Choose a scale factor, uniformly in the measure-shrinking parameters,
so that the numerical smallness required by the positivity step holds. -/
theorem positivity_threshold_parameters
    (C omega c nu : ℝ)
    (hC : 0 < C) (homega : 0 < omega) (hc : 0 < c)
    (hnu : 0 < nu) (hnu1 : nu < 1) :
    ∃ kappa beta : ℝ,
      0 < kappa ∧ kappa ≤ 1 / 2 ∧ 2 < beta ∧ beta = 1 + 1 / nu ∧
      ∀ (delta : ℝ), 0 < delta → delta ≤ 1 →
        ∀ (alpha : ℝ), 0 < alpha → alpha ≤ 1 →
          let sigma : ℝ := kappa * alpha * delta ^ beta
          0 < sigma ∧ sigma ≤ 1 / 2 ∧
            C * sigma / (delta * alpha) * omega ≤ c * delta ^ (1 / nu) := by
  let beta : ℝ := 1 + 1 / nu
  let kappa : ℝ := min (1 / 2) (c / (C * omega))
  have hInv : 1 < 1 / nu := by
    simpa [one_div] using (one_lt_inv₀ hnu).2 hnu1
  have hbetaEq : beta = 1 + 1 / nu := rfl
  have hbeta2 : 2 < beta := by
    dsimp [beta]
    linarith
  have hratioPos : 0 < c / (C * omega) :=
    div_pos hc (mul_pos hC homega)
  have hkappaPos : 0 < kappa := by
    dsimp [kappa]
    exact lt_min (by positivity) hratioPos
  have hkappaHalf : kappa ≤ 1 / 2 := by
    dsimp [kappa]
    exact min_le_left _ _
  have hkappaRatio : kappa ≤ c / (C * omega) := by
    dsimp [kappa]
    exact min_le_right _ _
  have hcoefficient : C * omega * kappa ≤ c := by
    calc
      C * omega * kappa ≤ C * omega * (c / (C * omega)) :=
        mul_le_mul_of_nonneg_left hkappaRatio (mul_nonneg hC.le homega.le)
      _ = c := by
        field_simp [ne_of_gt (mul_pos hC homega)]
  refine ⟨kappa, beta, hkappaPos, hkappaHalf, hbeta2, hbetaEq, ?_⟩
  intro delta hdelta hdelta1 alpha halpha halpha1
  change
    0 < kappa * alpha * delta ^ beta ∧
      kappa * alpha * delta ^ beta ≤ 1 / 2 ∧
      C * (kappa * alpha * delta ^ beta) / (delta * alpha) * omega ≤
        c * delta ^ (1 / nu)
  have hpowLe : delta ^ beta ≤ 1 :=
    Real.rpow_le_one hdelta.le hdelta1 (by linarith)
  have hsigmaPos : 0 < kappa * alpha * delta ^ beta := by
    positivity
  have hsigmaHalf : kappa * alpha * delta ^ beta ≤ 1 / 2 := by
    calc
      kappa * alpha * delta ^ beta ≤ kappa * alpha * 1 :=
        mul_le_mul_of_nonneg_left hpowLe (mul_nonneg hkappaPos.le halpha.le)
      _ = kappa * alpha := by ring
      _ ≤ kappa * 1 := mul_le_mul_of_nonneg_left halpha1 hkappaPos.le
      _ = kappa := by ring
      _ ≤ 1 / 2 := hkappaHalf
  have hfactor :
      C * (kappa * alpha * delta ^ beta) / (delta * alpha) * omega =
        (C * omega * kappa) * delta ^ (1 / nu) := by
    rw [hbetaEq, Real.rpow_add hdelta, Real.rpow_one]
    field_simp [ne_of_gt hdelta, ne_of_gt halpha]
  refine ⟨hsigmaPos, hsigmaHalf, ?_⟩
  calc
    C * (kappa * alpha * delta ^ beta) / (delta * alpha) * omega =
        (C * omega * kappa) * delta ^ (1 / nu) := hfactor
    _ ≤ c * delta ^ (1 / nu) :=
      mul_le_mul_of_nonneg_right hcoefficient (by positivity)

end MathLeanDirichletHeatKernelBounds.Internal.Interior
