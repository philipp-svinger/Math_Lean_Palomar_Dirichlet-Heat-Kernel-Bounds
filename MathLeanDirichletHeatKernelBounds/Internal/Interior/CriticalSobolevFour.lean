/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.EnergyLowerOrder
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-! A fixed L⁴ specialization for the high-order, low-dimensional branch.

Liao's Sobolev-1 prose says W^{s̄,p} ⊆ W^{s,p} for s̄ ≤ s, but the next
displayed kernel comparison bounds the s̄-seminorm by the s-seminorm and an
Lᵖ term, which gives the reverse inclusion used in the argument. This lemma
follows that displayed inequality and does not silently change the source text. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open MeasureTheory
open scoped ENNReal

/-- If the dimension is at most twice the fractional order, every global Hˢ
function has a finite spatial L⁴ norm controlled by its Hˢ energy and L² mass.
The constant is chosen before the function. -/
theorem lower_order_sobolev_four_of_dim_le_two_s {d : ℕ}
    (hd : 0 < d) (s : ℝ) (hs0 : 0 < s) (hs1 : s < 1)
    (hds : (d : ℝ) ≤ 2 * s) :
    ∃ C : ℝ, 0 < C ∧ ∀ v : Space d → ℝ, MemHs s v →
      MemLp v (ENNReal.ofReal 4) volume ∧
      eLpNorm v (ENNReal.ofReal 4) volume < ∞ ∧
      (eLpNorm v (ENNReal.ofReal 4) volume).toReal ^ 2 ≤
        C * ((fractionalEnergy s Set.univ Set.univ v).toReal +
          ∫ x : Space d, (v x) ^ 2) := by
  have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have htheta : 0 < (d : ℝ) / 4 := by positivity
  have htheta_s : (d : ℝ) / 4 < s := by linarith
  have htheta_dim : 2 * ((d : ℝ) / 4) < (d : ℝ) := by linarith
  obtain ⟨C, hC, hSob⟩ :=
    MathLeanDirichletHeatKernelBounds.Internal.lowerOrder_sobolev
      hd s ((d : ℝ) / 4) htheta htheta_s hs1 htheta_dim
  refine ⟨C, hC, ?_⟩
  intro v hv
  have hden : (d : ℝ) - 2 * ((d : ℝ) / 4) = (d : ℝ) / 2 := by ring
  have hformula :
      2 * (d : ℝ) / ((d : ℝ) - 2 * ((d : ℝ) / 4)) = 4 := by
    rw [hden]
    have hden_ne : (d : ℝ) / 2 ≠ 0 :=
      ne_of_gt (div_pos hdR (by norm_num : (0 : ℝ) < 2))
    field_simp [hden_ne]
    ring
  have hExponent :
      ENNReal.ofReal (2 * (d : ℝ) / ((d : ℝ) - 2 * ((d : ℝ) / 4))) =
        ENNReal.ofReal 4 := congrArg ENNReal.ofReal hformula
  have hresult := hSob v hv
  have hresult_four :
      MemLp v (ENNReal.ofReal 4) volume ∧
      (eLpNorm v (ENNReal.ofReal 4) volume).toReal ^ 2 ≤
        C * ((fractionalEnergy s Set.univ Set.univ v).toReal +
          ∫ x : Space d, (v x) ^ 2) := by
    simpa only [hExponent] using hresult
  rcases hresult_four with ⟨hmem, hbound⟩
  exact ⟨hmem, hmem.eLpNorm_lt_top, hbound⟩

end MathLeanDirichletHeatKernelBounds.Internal.Interior
