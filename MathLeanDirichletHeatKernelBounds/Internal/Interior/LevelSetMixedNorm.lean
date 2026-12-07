/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.MixedNorms
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.EnergyTruncation
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator

/-! Numerical identities and comparisons for mixed norms of level sets. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open MeasureTheory Set
open scoped ENNReal

variable {d : ℕ}

/-- The mixed norm of a strict superlevel indicator is the outer norm of the
spatial superlevel measure raised to the reciprocal spatial exponent. -/
theorem mixedLpNorm_superlevel_indicator (q r : ℝ≥0∞) (hr0 : r ≠ 0)
    (hrtop : r ≠ ∞) (I : Set ℝ) (D : Set (Space d))
    (u : SpaceTime d → ℝ) (a : ℝ) (hu : Measurable u) :
    mixedLpNorm q r I D (fun z => if a < u z then (1 : ℝ) else 0) =
      eLpNorm (fun t : ℝ =>
        ((volume : Measure (Space d)).restrict D)
          {x : Space d | a < u (t, x)} ^ (1 / r.toReal)) q
        ((volume : Measure ℝ).restrict I) := by
  unfold mixedLpNorm
  apply eLpNorm_congr_ae
  filter_upwards with t
  let E : Set (Space d) := {x | a < u (t, x)}
  have hu_t : Measurable (fun x : Space d => u (t, x)) :=
    hu.comp (Measurable.prodMk measurable_const measurable_id)
  have hE : MeasurableSet E := hu_t measurableSet_Ioi
  have hindicator :
      (fun x : Space d => if a < u (t, x) then (1 : ℝ) else 0) =
        E.indicator (fun _ : Space d => (1 : ℝ)) := by
    funext x
    by_cases hx : a < u (t, x) <;> simp [E, hx]
  calc
    eLpNorm (fun x : Space d => if a < u (t, x) then (1 : ℝ) else 0) r
        (volume.restrict D) =
      eLpNorm (E.indicator (fun _ : Space d => (1 : ℝ))) r
        (volume.restrict D) := by rw [hindicator]
    _ = ‖(1 : ℝ)‖ₑ * ((volume : Measure (Space d)).restrict D) E ^
        (1 / r.toReal) :=
      eLpNorm_indicator_const hE.nullMeasurableSet hr0 hrtop
    _ = ((volume : Measure (Space d)).restrict D) E ^ (1 / r.toReal) := by simp

/-- The gap between two levels times the mixed norm of the upper-level
indicator is bounded by the mixed norm of the lower-level positive part. -/
theorem mixedLpNorm_superlevel_gap_mul_le_positivePart
    (q r : ℝ≥0∞) (I : Set ℝ) (D : Set (Space d))
    (u : SpaceTime d → ℝ) (α β : ℝ) (hαβ : α < β)
    (hu : Measurable u) :
    ENNReal.ofReal (β - α) *
      mixedLpNorm q r I D (fun z => if β < u z then (1 : ℝ) else 0) ≤
        mixedLpNorm q r I D (fun z => levelPositivePart α (u z)) := by
  let c : ℝ := β - α
  let S : Set (SpaceTime d) := {z | β < u z}
  let χ : SpaceTime d → ℝ := fun z => if β < u z then 1 else 0
  have hc : 0 ≤ c := by
    dsimp [c]
    linarith
  have hS : MeasurableSet S := hu measurableSet_Ioi
  have hχeq : χ = S.indicator (fun _ : SpaceTime d => (1 : ℝ)) := by
    funext z
    by_cases hz : β < u z <;> simp [χ, S, hz]
  have hχ : Measurable χ := by
    rw [hχeq]
    exact measurable_const.indicator hS
  have hscaled : Measurable (fun z => c * χ z) := measurable_const.mul hχ
  have hinner (t : ℝ) :
      eLpNorm (fun x : Space d => c * χ (t, x)) r (volume.restrict D) ≤
        eLpNorm (fun x : Space d => levelPositivePart α (u (t, x))) r
          (volume.restrict D) := by
    apply eLpNorm_mono_real
    · exact (hscaled.comp
        (Measurable.prodMk measurable_const measurable_id)).aestronglyMeasurable
    · intro x
      rw [Real.norm_eq_abs]
      change |c * (if β < u (t, x) then (1 : ℝ) else 0)| ≤
        max (u (t, x) - α) 0
      by_cases hx : β < u (t, x)
      · calc
          |c * (if β < u (t, x) then (1 : ℝ) else 0)| = c := by
            simp [hx, abs_of_nonneg hc]
          _ ≤ max (u (t, x) - α) 0 := by
            have hgap : c ≤ u (t, x) - α := by
              dsimp [c]
              linarith
            exact hgap.trans (le_max_left _ _)
      · calc
          |c * (if β < u (t, x) then (1 : ℝ) else 0)| = 0 := by simp [hx]
          _ ≤ max (u (t, x) - α) 0 := le_max_right _ _
  have houter :
      eLpNorm (fun t : ℝ =>
        eLpNorm (fun x : Space d => c * χ (t, x)) r (volume.restrict D)) q
          (volume.restrict I) ≤
        eLpNorm (fun t : ℝ =>
          eLpNorm (fun x : Space d => levelPositivePart α (u (t, x))) r
            (volume.restrict D)) q (volume.restrict I) := by
    apply eLpNorm_mono_eNorm
      (measurable_spatial_eLpNorm r D (fun z => c * χ z) hscaled).aestronglyMeasurable
    intro t
    simpa only [eNorm_eq_self] using hinner t
  have houter_mixed :
      mixedLpNorm q r I D (fun z => c * χ z) ≤
        mixedLpNorm q r I D (fun z => levelPositivePart α (u z)) := houter
  change ENNReal.ofReal c * mixedLpNorm q r I D χ ≤
    mixedLpNorm q r I D (fun z => levelPositivePart α (u z))
  calc
    ENNReal.ofReal c * mixedLpNorm q r I D χ =
        ‖c‖ₑ * mixedLpNorm q r I D χ := by
      rw [← Real.eNorm_eq_ofReal hc]
    _ = mixedLpNorm q r I D (fun z => c * χ z) := by
      symm
      exact mixedLpNorm_smul q r I D c χ hχ
    _ ≤ mixedLpNorm q r I D (fun z => levelPositivePart α (u z)) := houter_mixed

end MathLeanDirichletHeatKernelBounds.Internal.Interior
