/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Interior.ParabolicDiagonalGain
import Mathlib.Tactic.Linarith

/-! Quantitative diagonal gain from one common quadratic energy bound. -/

@[expose] public section
noncomputable section
namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open MeasureTheory
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ENNReal

/-- A common upper bound for the two squared mixed norms and extended global
energy yields a joint q-power estimate, with q and C fixed before I,u,A.
These are analytic energy inputs; the PDE application must produce them. -/
theorem parabolic_diagonal_common_energy_bound_exists {d : ℕ}
    (hd : 0 < d) (s : ℝ) (hs0 : 0 < s) (hs1 : s < 1) :
    ∃ q C : ℝ, 2 < q ∧ q < 4 ∧ 0 < C ∧
      ∀ (I : Set ℝ) (u : SpaceTime d → ℝ) (A : ℝ),
        AEStronglyMeasurable u
          ((volume : Measure (SpaceTime d)).restrict (I ×ˢ Set.univ)) →
        (mixedLpNorm ∞ 2 I Set.univ u) ^ (2 : ℕ) ≤ ENNReal.ofReal A →
        (mixedLpNorm 2 2 I Set.univ u) ^ (2 : ℕ) ≤ ENNReal.ofReal A →
        (∫⁻ t in I, fractionalEnergy s Set.univ Set.univ
          (fun x => u (t, x))) ≤ ENNReal.ofReal A →
        eLpNorm u (ENNReal.ofReal q)
          ((volume : Measure (SpaceTime d)).restrict (I ×ˢ Set.univ)) < ∞ ∧
        (eLpNorm u (ENNReal.ofReal q)
          ((volume : Measure (SpaceTime d)).restrict (I ×ˢ Set.univ))) ^ q ≤
            ENNReal.ofReal C * (ENNReal.ofReal A) ^ (q / 2) := by
  obtain ⟨q, K, hq2, hq4, hK, hGain⟩ :=
    parabolic_diagonal_gain_exists hd s hs0 hs1
  refine ⟨q, 2 * K, hq2, hq4, by positivity, ?_⟩
  intro I u A hu hN hL hE
  have hNfin : mixedLpNorm ∞ 2 I Set.univ u < ∞ := by
    apply (ENNReal.rpow_lt_top_iff_of_pos (by norm_num : (0 : ℝ) < 2)).1
    simpa only [ENNReal.rpow_two] using hN.trans_lt ENNReal.ofReal_lt_top
  have hLfin : mixedLpNorm 2 2 I Set.univ u < ∞ := by
    apply (ENNReal.rpow_lt_top_iff_of_pos (by norm_num : (0 : ℝ) < 2)).1
    simpa only [ENNReal.rpow_two] using hL.trans_lt ENNReal.ofReal_lt_top
  have hEfin := hE.trans_lt ENNReal.ofReal_lt_top
  obtain ⟨_, hJoint, _, hBound⟩ := hGain I u hu hNfin hLfin hEfin
  refine ⟨hJoint, ?_⟩
  have hnu : 0 ≤ (q - 2) / 2 := by linarith
  have hNpow : (mixedLpNorm ∞ 2 I Set.univ u) ^ (q - 2) ≤
      (ENNReal.ofReal A) ^ ((q - 2) / 2) := by
    have h := ENNReal.rpow_le_rpow hN hnu
    have hmul : (2 : ℝ) * ((q - 2) / 2) = q - 2 := by ring
    simpa only [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, Nat.cast_ofNat, hmul] using h
  calc
    _ ≤ ENNReal.ofReal K * (mixedLpNorm ∞ 2 I Set.univ u) ^ (q - 2) *
          ((∫⁻ t in I, fractionalEnergy s Set.univ Set.univ
            (fun x => u (t, x))) + (mixedLpNorm 2 2 I Set.univ u) ^ (2 : ℕ)) := hBound
    _ ≤ ENNReal.ofReal K * (ENNReal.ofReal A) ^ ((q - 2) / 2) *
          (ENNReal.ofReal A + ENNReal.ofReal A) :=
        mul_le_mul' (mul_le_mul' le_rfl hNpow) (add_le_add hE hL)
    _ = ENNReal.ofReal (2 * K) * (ENNReal.ofReal A) ^ (q / 2) := by
      rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
      have hcombine : (ENNReal.ofReal A) ^ ((q - 2) / 2) * ENNReal.ofReal A =
          (ENNReal.ofReal A) ^ (q / 2) := by
        calc
          _ = (ENNReal.ofReal A) ^ ((q - 2) / 2) *
              (ENNReal.ofReal A) ^ (1 : ℝ) := by rw [ENNReal.rpow_one]
          _ = (ENNReal.ofReal A) ^ ((q - 2) / 2 + 1) :=
            (ENNReal.rpow_add_of_nonneg _ _ hnu zero_le_one).symm
          _ = _ := by congr 1; ring
      calc
        _ = (2 * ENNReal.ofReal K) *
            ((ENNReal.ofReal A) ^ ((q - 2) / 2) * ENNReal.ofReal A) := by ring
        _ = _ := by rw [hcombine]

end MathLeanDirichletHeatKernelBounds.Internal.Interior
