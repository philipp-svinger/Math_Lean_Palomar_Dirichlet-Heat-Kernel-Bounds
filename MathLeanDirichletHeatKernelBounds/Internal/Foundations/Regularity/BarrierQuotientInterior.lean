/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Quotient oscillation at interior distance greater than the parent radius. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

/-- The quotient loses one power of depth. The sharper spatial order of the
denominator controls its inverse at the target child exponent uniformly when
the parent radius lies below the depth. -/
theorem deep_barrier_quotient_sub_center_le
    {s ε depth R ρ L H M u u₀ ψ ψ₀ : ℝ}
    (hs : 0 < s) (hεs : ε ≤ s) (hρ : 0 < ρ) (hρR : ρ ≤ R) (hRdepth : R ≤ depth)
    (hL : 0 < L) (hH : 0 ≤ H) (hM : 0 ≤ M)
    (hψ : L * depth ^ s ≤ ψ) (hψ₀ : L * depth ^ s ≤ ψ₀)
    (hψDiff : |ψ - ψ₀| ≤ H * ρ ^ s)
    (hu : |u - u₀| ≤ M * (ρ / R) ^ ε) (hu₀ : |u₀| ≤ M) :
    |u / ψ - u₀ / ψ₀| ≤
      (L⁻¹ + H * L⁻¹ ^ (2 : ℕ)) * M * depth ^ (-s) * (ρ / R) ^ ε := by
  have hR : 0 < R := hρ.trans_le hρR
  have hdepth : 0 < depth := hR.trans_le hRdepth
  let D := depth ^ s
  let η := (ρ / R) ^ ε
  have hD : 0 < D := by dsimp only [D]; positivity
  have hη : 0 < η := by dsimp only [η]; positivity
  have hLD : 0 < L * D := mul_pos hL hD
  have hψ' : 0 < ψ := hLD.trans_le hψ
  have hψ₀' : 0 < ψ₀ := hLD.trans_le hψ₀
  have hScale : ρ ^ s ≤ D * η := by
    have hPower : (ρ / R) ^ s ≤ η :=
      Real.rpow_le_rpow_of_exponent_ge (div_pos hρ hR) ((div_le_one hR).2 hρR) hεs
    calc
      _ = R ^ s * (ρ / R) ^ s := by
        rw [← Real.mul_rpow hR.le (div_nonneg hρ.le hR.le)]
        rw [mul_div_cancel₀ _ hR.ne']
      _ ≤ D * η := mul_le_mul (Real.rpow_le_rpow hR.le hRdepth hs.le) hPower
        (by positivity) hD.le
  have hFirst : |(u - u₀) / ψ| ≤ (M * η) / (L * D) := by
    rw [abs_div, abs_of_pos hψ']
    exact div_le_div_of_nonneg_right hu hψ'.le |>.trans
      (div_le_div_of_nonneg_left (mul_nonneg hM hη.le) hLD hψ)
  have hProduct : (L * D) * (L * D) ≤ ψ * ψ₀ :=
    mul_le_mul hψ hψ₀ hLD.le hψ'.le
  have hSecond : |u₀ * (ψ₀ - ψ) / (ψ * ψ₀)| ≤ M * (H * (D * η)) / (L * D * (L * D)) := by
    rw [abs_div, abs_mul, abs_of_pos (mul_pos hψ' hψ₀'), abs_sub_comm ψ₀ ψ]
    have hCost : |u₀| * |ψ - ψ₀| ≤ M * (H * (D * η)) :=
      mul_le_mul hu₀ (hψDiff.trans (mul_le_mul_of_nonneg_left hScale hH))
        (abs_nonneg _) hM
    exact (div_le_div_of_nonneg_right hCost (mul_nonneg hψ'.le hψ₀'.le)).trans
      (div_le_div_of_nonneg_left (by positivity) (mul_pos hLD hLD) hProduct)
  have hSplit : u / ψ - u₀ / ψ₀ = (u - u₀) / ψ + u₀ * (ψ₀ - ψ) / (ψ * ψ₀) := by
    field_simp [hψ'.ne', hψ₀'.ne']
    ring
  rw [hSplit]
  refine (abs_add_le _ _).trans ((add_le_add hFirst hSecond).trans_eq ?_)
  rw [Real.rpow_neg hdepth.le]
  change M * η / (L * D) + M * (H * (D * η)) / (L * D * (L * D)) =
    (L⁻¹ + H * L⁻¹ ^ (2 : ℕ)) * M * D⁻¹ * η
  field_simp [hL.ne', hD.ne']

end MathLeanDirichletHeatKernelBounds.Internal
