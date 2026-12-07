/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Interior.IndicatorMeasureEmbedding
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.EnergyTruncation
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Tactic.Linarith

/-! Initial mixed-norm smallness from a strict superlevel set and the actual
lower-level positive-part square mass. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open MeasureTheory
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ENNReal

/-- The mixed norm of an actual strict superlevel indicator is bounded by the
finite-cylinder volume factors and the lower-level positive-part square mass. -/
theorem mixedLpNorm_superlevel_indicator_le_level_mass {d : ℕ}
    (Q P m : ℝ≥0∞)
    (hQ1 : 1 ≤ Q) (hP1 : 1 ≤ P)
    (hmTop : m < ∞) (hQm : Q ≤ m) (hPm : P ≤ m)
    (I : Set ℝ) (D : Set (Space d))
    (hI : volume I < ∞) (hD : volume D < ∞)
    (u : SpaceTime d → ℝ) (a k : ℝ) (hak : a < k)
    (hu : AEStronglyMeasurable u
      ((volume : Measure (SpaceTime d)).restrict (I ×ˢ D))) :
    mixedLpNorm Q P I D (fun z => if k < u z then (1 : ℝ) else 0) ≤
      volume D ^ (1 / P.toReal - 1 / m.toReal) *
        volume I ^ (1 / Q.toReal - 1 / m.toReal) *
          (((ENNReal.ofReal (k - a)) ^ (2 : ℕ))⁻¹ *
            (∫⁻ z in I ×ˢ D,
              ENNReal.ofReal (levelPositivePart a (u z) ^ 2))) ^
                (1 / m.toReal) := by
  let μ : Measure (SpaceTime d) :=
    (volume : Measure (SpaceTime d)).restrict (I ×ˢ D)
  let um : SpaceTime d → ℝ := hu.mk u
  let S : Set (SpaceTime d) := {z | k < um z}
  let χ : SpaceTime d → ℝ := fun z => if k < u z then (1 : ℝ) else 0
  let c : ℝ≥0∞ := (ENNReal.ofReal (k - a)) ^ (2 : ℕ)
  let f : SpaceTime d → ℝ≥0∞ := fun z =>
    ENNReal.ofReal (levelPositivePart a (um z) ^ 2)
  have hum : Measurable um := by
    dsimp [um]
    exact hu.measurable_mk
  have hrep : u =ᵐ[μ] um := hu.ae_eq_mk
  have hS : MeasurableSet S := by
    dsimp [S]
    exact hum measurableSet_Ioi
  have hmassAEMeas : AEMeasurable f μ := by
    have houter : Measurable (fun x : ℝ =>
        ENNReal.ofReal (levelPositivePart a x ^ 2)) := by
      unfold levelPositivePart
      fun_prop
    exact (houter.comp hum).aemeasurable
  have hchi : χ =ᵐ[μ] S.indicator (fun _ => (1 : ℝ)) := by
    filter_upwards [hrep] with z hz
    simp [χ, S, Set.indicator_apply, hz]
  have hmassAE : f =ᵐ[μ]
      (fun z => ENNReal.ofReal (levelPositivePart a (u z) ^ 2)) := by
    filter_upwards [hrep] with z hz
    simp [f, hz]
  have hmassEq : (∫⁻ z in I ×ˢ D, f z) =
      ∫⁻ z in I ×ˢ D, ENNReal.ofReal (levelPositivePart a (u z) ^ 2) :=
    lintegral_congr_ae hmassAE
  have hgap : 0 < k - a := sub_pos.mpr hak
  have hgapNonneg : 0 ≤ k - a := hgap.le
  have hcEq : c = ENNReal.ofReal ((k - a) ^ 2) := by
    dsimp [c]
    rw [ENNReal.ofReal_pow hgapNonneg 2]
  have hcTop : c ≠ ∞ := by
    rw [hcEq]
    exact ENNReal.ofReal_ne_top
  have hcZero : c ≠ 0 := by
    dsimp [c]
    exact pow_ne_zero 2 (ne_of_gt (ENNReal.ofReal_pos.mpr hgap))
  have hpointMass : ∀ z, c * S.indicator (fun _ => (1 : ℝ≥0∞)) z ≤ f z := by
    intro z
    by_cases hz : z ∈ S
    · change k < um z at hz
      have hkz : k < um z := hz
      have hxa : 0 ≤ um z - a := by linarith
      have hpart : levelPositivePart a (um z) = um z - a := by
        unfold levelPositivePart
        exact max_eq_left hxa
      have hgapLe : k - a ≤ um z - a := by linarith
      have hsq : (k - a) ^ 2 ≤ levelPositivePart a (um z) ^ 2 := by
        rw [hpart]
        exact sq_le_sq' (by linarith) hgapLe
      have hENN : c ≤ ENNReal.ofReal (levelPositivePart a (um z) ^ 2) := by
        rw [hcEq]
        exact ENNReal.ofReal_le_ofReal hsq
      simpa [S, hz, f] using hENN
    · simp [S, hz, f]
  have hSsubset : S ⊆ {z | c ≤ f z} := by
    intro z hz
    have h := hpointMass z
    simpa [S, hz] using h
  have hmassBound : c * μ S ≤ ∫⁻ z in I ×ˢ D, f z := by
    calc
      c * μ S ≤ c * μ {z | c ≤ f z} :=
        mul_le_mul_right (measure_mono hSsubset) c
      _ ≤ ∫⁻ z in I ×ˢ D, f z := mul_meas_ge_le_lintegral₀ hmassAEMeas c
  have hmeasure : μ S ≤ c⁻¹ * (∫⁻ z in I ×ˢ D, f z) := by
    calc
      μ S = 1 * μ S := by simp
      _ = (c⁻¹ * c) * μ S := by rw [ENNReal.inv_mul_cancel hcZero hcTop]
      _ = c⁻¹ * (c * μ S) := by rw [mul_assoc]
      _ ≤ c⁻¹ * (∫⁻ z in I ×ˢ D, f z) := mul_le_mul_right hmassBound c⁻¹
  have hpower : (μ S) ^ (1 / m.toReal) ≤
      (c⁻¹ * (∫⁻ z in I ×ˢ D, f z)) ^ (1 / m.toReal) :=
    ENNReal.rpow_le_rpow hmeasure
      (div_nonneg zero_le_one ENNReal.toReal_nonneg)
  have hEmbedding := mixedLpNorm_indicator_le_measure_power Q P m
    hQ1 hP1 hmTop hQm hPm I D hI hD S hS
  have hnormEq := mixedLpNorm_congr_ae Q P I D hchi
  calc
    mixedLpNorm Q P I D χ = mixedLpNorm Q P I D
        (S.indicator (fun _ => (1 : ℝ))) := hnormEq
    _ ≤ volume D ^ (1 / P.toReal - 1 / m.toReal) *
        volume I ^ (1 / Q.toReal - 1 / m.toReal) * (μ S) ^
          (1 / m.toReal) := hEmbedding
    _ ≤ volume D ^ (1 / P.toReal - 1 / m.toReal) *
        volume I ^ (1 / Q.toReal - 1 / m.toReal) *
          ((c⁻¹ * (∫⁻ z in I ×ˢ D, f z)) ^ (1 / m.toReal)) := by
        exact mul_le_mul_right hpower _
    _ = _ := by
      rw [← hmassEq]

end MathLeanDirichletHeatKernelBounds.Internal.Interior
