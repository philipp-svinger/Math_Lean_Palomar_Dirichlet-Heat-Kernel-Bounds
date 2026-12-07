/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.AllDimensionParabolicGain
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.MeasureBasics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Squared diagonal energy interpolation without a dimension restriction. -/

@[expose] public section
noncomputable section
namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open MeasureTheory Set Filter
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ENNReal NNReal

private theorem allDimensionDiagonal_square (p C : ℝ) (hp : 2 < p) (hC : 0 < C)
    (N A E : ℝ≥0∞)
    (h : N ^ p ≤ ENNReal.ofReal C * A ^ (p - 2) * E) :
    N ^ 2 ≤ ENNReal.ofReal (C ^ (2 / p)) * (A ^ 2 + E) := by
  have hp0 : 0 < p := lt_trans zero_lt_two hp
  have hnu : 0 ≤ (p - 2) / 2 := by linarith only [hp]
  have hA : A ^ (p - 2) ≤ (A ^ 2 + E) ^ ((p - 2) / 2) := by
    have hbase : A ^ 2 ≤ A ^ 2 + E := le_self_add
    have hh := ENNReal.rpow_le_rpow hbase hnu
    have hm : (2 : ℝ) * ((p - 2) / 2) = p - 2 := by ring
    simpa only [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, Nat.cast_ofNat, hm] using hh
  have hcombined : N ^ p ≤ ENNReal.ofReal C * (A ^ 2 + E) ^ (p / 2) := by
    calc
      _ ≤ ENNReal.ofReal C * (A ^ 2 + E) ^ ((p - 2) / 2) * (A ^ 2 + E) :=
        h.trans (mul_le_mul' (mul_le_mul' le_rfl hA) le_add_self)
      _ = _ := by
        rw [mul_assoc]
        have hc : (A ^ 2 + E) ^ ((p - 2) / 2) * (A ^ 2 + E) =
            (A ^ 2 + E) ^ (p / 2) := by
          calc
            _ = (A ^ 2 + E) ^ ((p - 2) / 2 + 1) := by
              rw [ENNReal.rpow_add_of_nonneg _ _ hnu zero_le_one, ENNReal.rpow_one]
            _ = _ := by congr 1; ring
        rw [hc]
  have hraised := ENNReal.rpow_le_rpow hcombined ((show 0 ≤ (2 : ℝ) / p from
    div_nonneg (by norm_num) hp0.le))
  have hp_mul : p * (2 / p) = 2 := by field_simp [hp0.ne']
  have hp_half : p / 2 * (2 / p) = 1 := by field_simp [hp0.ne']
  rw [← ENNReal.rpow_mul, hp_mul, ENNReal.rpow_two,
    ENNReal.mul_rpow_of_nonneg _ _ ((show 0 ≤ (2 : ℝ) / p from div_nonneg (by norm_num) hp0.le)),
    ← ENNReal.rpow_mul, hp_half, ENNReal.rpow_one,
    ENNReal.ofReal_rpow_of_nonneg hC.le ((show 0 ≤ (2 : ℝ) / p from div_nonneg (by norm_num)
      hp0.le))] at hraised
  exact hraised

/-- The actual diagonal norm is bounded by the sum of the actual quadratic
infinity-time L² norm and global fractional energy in every positive dimension.
The coefficient is fixed before the time set and function. -/
theorem all_dimension_parabolic_diagonal_energy_squared_exists
    {d : ℕ} (hd : 0 < d) (s : ℝ) (hs0 : 0 < s) (hs1 : s < 1) :
    let p : ℝ := 2 * (1 + 2 * s / (d : ℝ))
    ∃ C : ℝ, 0 < C ∧ ∀ (I : Set ℝ) (w : SpaceTime d → ℝ),
      AEStronglyMeasurable w (volume.restrict (I ×ˢ univ)) →
      mixedLpNorm ∞ 2 I univ w < ∞ →
      (∫⁻ t in I, fractionalEnergy s univ univ (fun x => w (t, x))) < ∞ →
      mixedLpNorm (ENNReal.ofReal p) (ENNReal.ofReal p) I univ w < ∞ ∧
      mixedLpNorm (ENNReal.ofReal p) (ENNReal.ofReal p) I univ w ^ 2 ≤
        ENNReal.ofReal C * (mixedLpNorm ∞ 2 I univ w ^ 2 +
          ∫⁻ t in I, fractionalEnergy s univ univ (fun x => w (t, x))) := by
  intro p
  have hdR : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hp : 2 < p := by dsimp [p]; linarith only [div_pos (mul_pos zero_lt_two hs0) hdR]
  obtain ⟨K, hK, hGain⟩ := all_dimension_parabolic_gain_exists hd s hs0 hs1
  refine ⟨K ^ (2 / p), Real.rpow_pos_of_pos hK _, ?_⟩
  intro I w hw hA hE
  let wm : SpaceTime d → ℝ := hw.mk w
  have hwm : Measurable wm := hw.measurable_mk
  have hNorm : ∀ q r, mixedLpNorm q r I univ w = mixedLpNorm q r I univ wm :=
    fun q r => mixedLpNorm_congr_ae q r I univ hw.ae_eq_mk
  have hsections : ∀ᵐ t ∂volume.restrict I,
      (fun x => w (t, x)) =ᵐ[volume] (fun x => wm (t, x)) := by
    simpa only [Measure.restrict_univ, EventuallyEq] using
      ae_slices_of_ae_spacetime_restrict hw.ae_eq_mk
  have hEnergy : (∫⁻ t in I, fractionalEnergy s univ univ (fun x => wm (t, x))) =
      ∫⁻ t in I, fractionalEnergy s univ univ (fun x => w (t, x)) := by
    apply lintegral_congr_ae
    filter_upwards [hsections] with t ht
    exact fractionalEnergy_congr_ae s univ univ ht.symm
  have hg := hGain I wm hwm ((hNorm ∞ 2) ▸ hA) (hEnergy.symm ▸ hE)
  change mixedLpNorm (ENNReal.ofReal p) (ENNReal.ofReal p) I univ wm < ∞ ∧
    mixedLpNorm (ENNReal.ofReal p) (ENNReal.ofReal p) I univ wm ^ p ≤
      ENNReal.ofReal K * mixedLpNorm ∞ 2 I univ wm ^ (p - 2) *
        (∫⁻ t in I, fractionalEnergy s univ univ (fun x => wm (t, x))) at hg
  rw [← hNorm (ENNReal.ofReal p) (ENNReal.ofReal p), ← hNorm ∞ 2, hEnergy] at hg
  exact ⟨hg.1, allDimensionDiagonal_square p K hp hK _ _ _ hg.2⟩

end MathLeanDirichletHeatKernelBounds.Internal.Interior
