/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Interface.Definitions
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.MeasureBasics
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.EnergyTruncation
import Mathlib.Tactic.Linarith

/-! A height bound on the actual ordinary tail controls the tail-weighted
positive-level mass by its squared mass and active-set measure. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open MeasureTheory
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ENNReal

/-- The actual ordinary tail, when bounded by the level height almost
 everywhere in time, contributes at most the positive-level square mass plus
 the squared height times the active-set measure on the cylinder. -/
theorem ordinaryTail_height_level_mass_lintegral_le {d : ℕ}
    (s R : ℝ) (x₀ : Space d) (I : Set ℝ) (D : Set (Space d))
    (u : SpaceTime d → ℝ) (k : ℝ) (hk : 0 ≤ k)
    (hheight : ∀ᵐ t ∂(volume : Measure ℝ).restrict I,
      tail s R x₀ u t ≤ ENNReal.ofReal k)
    (hu : AEStronglyMeasurable u
      ((volume : Measure (SpaceTime d)).restrict (I ×ˢ D))) :
    (∫⁻ z in I ×ˢ D,
      ENNReal.ofReal ((tail s R x₀ u z.1).toReal *
        |levelPositivePart k (u z)|)) ≤
      (∫⁻ z in I ×ˢ D,
        ENNReal.ofReal (levelPositivePart k (u z) ^ 2)) +
      ENNReal.ofReal (k ^ 2) *
        (∫⁻ z in I ×ˢ D,
          if k < u z then (1 : ℝ≥0∞) else 0) := by
  let μ : Measure (SpaceTime d) :=
    (volume : Measure (SpaceTime d)).restrict (I ×ˢ D)
  have hheightProd : ∀ᵐ z ∂((volume : Measure ℝ).restrict I).prod
      ((volume : Measure (Space d)).restrict D),
      tail s R x₀ u z.1 ≤ ENNReal.ofReal k := by
    exact (Measure.quasiMeasurePreserving_fst
      (μ := (volume : Measure ℝ).restrict I)
      (ν := (volume : Measure (Space d)).restrict D)).ae hheight
  have hheightCylinder : ∀ᵐ z ∂μ, tail s R x₀ u z.1 ≤ ENNReal.ofReal k := by
    dsimp [μ]
    rw [spacetime_restrict_eq_prod I D]
    exact hheightProd
  have hmassMeas : AEMeasurable
      (fun z : SpaceTime d => ENNReal.ofReal (levelPositivePart k (u z) ^ 2)) μ := by
    have houter : Measurable (fun a : ℝ =>
        ENNReal.ofReal (levelPositivePart k a ^ 2)) := by
      unfold levelPositivePart
      fun_prop
    exact houter.comp_aemeasurable hu.aemeasurable
  have hpoint : ∀ᵐ z ∂μ,
      ENNReal.ofReal ((tail s R x₀ u z.1).toReal *
        |levelPositivePart k (u z)|) ≤
        ENNReal.ofReal (levelPositivePart k (u z) ^ 2) +
          ENNReal.ofReal (k ^ 2) * (if k < u z then (1 : ℝ≥0∞) else 0) := by
    filter_upwards [hheightCylinder] with z htail
    have htailFinite : tail s R x₀ u z.1 < ∞ :=
      lt_of_le_of_lt htail ENNReal.ofReal_lt_top
    have htailReal : (tail s R x₀ u z.1).toReal ≤ k := by
      calc
        (tail s R x₀ u z.1).toReal ≤ (ENNReal.ofReal k).toReal :=
          (ENNReal.toReal_le_toReal htailFinite.ne ENNReal.ofReal_ne_top).2 htail
        _ = k := ENNReal.toReal_ofReal hk
    have hvnonneg : 0 ≤ levelPositivePart k (u z) := by
      unfold levelPositivePart
      exact le_max_right _ _
    by_cases hlevel : k < u z
    · have hv : levelPositivePart k (u z) = u z - k := by
        unfold levelPositivePart
        exact max_eq_left (sub_nonneg.mpr (le_of_lt hlevel))
      have hreal : (tail s R x₀ u z.1).toReal *
          |levelPositivePart k (u z)| ≤ levelPositivePart k (u z) ^ 2 + k ^ 2 := by
        rw [abs_of_nonneg hvnonneg, hv]
        calc
          (tail s R x₀ u z.1).toReal * (u z - k) ≤ k * (u z - k) :=
            mul_le_mul_of_nonneg_right htailReal (sub_nonneg.mpr (le_of_lt hlevel))
          _ ≤ (u z - k) ^ 2 + k ^ 2 := by
            nlinarith [sq_nonneg ((u z - k) - k / 2), sq_nonneg k]
      have hrealENN := ENNReal.ofReal_le_ofReal hreal
      rw [ENNReal.ofReal_add (sq_nonneg (levelPositivePart k (u z))) (sq_nonneg k)]
        at hrealENN
      simpa [hlevel] using hrealENN
    · have hv : levelPositivePart k (u z) = 0 := by
        unfold levelPositivePart
        exact max_eq_right (sub_nonpos.mpr (le_of_not_gt hlevel))
      simp [hv, hlevel]
  change (∫⁻ z in I ×ˢ D, ENNReal.ofReal ((tail s R x₀ u z.1).toReal *
      |levelPositivePart k (u z)|)) ≤
    (∫⁻ z in I ×ˢ D, ENNReal.ofReal (levelPositivePart k (u z) ^ 2)) +
      ENNReal.ofReal (k ^ 2) *
        (∫⁻ z in I ×ˢ D, if k < u z then (1 : ℝ≥0∞) else 0)
  calc
    _ ≤ ∫⁻ z in I ×ˢ D, ENNReal.ofReal (levelPositivePart k (u z) ^ 2) +
        ENNReal.ofReal (k ^ 2) * (if k < u z then (1 : ℝ≥0∞) else 0) :=
      lintegral_mono_ae hpoint
    _ = _ := by
      rw [lintegral_add_left' hmassMeas,
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

end MathLeanDirichletHeatKernelBounds.Internal.Interior
