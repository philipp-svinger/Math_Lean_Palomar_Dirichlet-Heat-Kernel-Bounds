/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.MixedNorms
import MathLeanDirichletHeatKernelBounds.Internal.Interior.ActiveSetMeasure
import MathLeanDirichletHeatKernelBounds.Internal.Interior.ActiveSetPowers
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

/-! Finite-cylinder mass bounds from mixed norms of active-set indicators. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open MeasureTheory Set
open scoped ENNReal

/-- The constant-one mixed norm on a finite cylinder is bounded by the
corresponding volume powers and is finite, including exponent endpoints. -/
theorem mixedLpNorm_const_one_bound {d : ℕ}
    (q r : ℝ≥0∞) (I : Set ℝ) (D : Set (Space d))
    (hI : volume I < ∞) (hD : volume D < ∞) :
    mixedLpNorm q r I D (fun _ => (1 : ℝ)) ≤
        volume D ^ (1 / r.toReal) * volume I ^ (1 / q.toReal) ∧
      mixedLpNorm q r I D (fun _ => (1 : ℝ)) < ∞ := by
  have hslice :
      eLpNorm (fun _ : Space d => (1 : ℝ)) r (volume.restrict D) ≤
        volume D ^ (1 / r.toReal) := by
    have h := eLpNorm_le_of_ae_eNorm_bound
      (f := fun _ : Space d => (1 : ℝ)) (p := r) (μ := volume.restrict D)
      (C := (1 : ℝ≥0∞)) aestronglyMeasurable_const
      (Filter.Eventually.of_forall fun _ => by simp)
    simpa [one_div, Measure.restrict_apply_univ, smul_eq_mul] using h
  have houter :
      eLpNorm (fun _ : ℝ => eLpNorm (fun _ : Space d => (1 : ℝ)) r
        (volume.restrict D)) q (volume.restrict I) ≤
          volume D ^ (1 / r.toReal) * volume I ^ (1 / q.toReal) := by
    have h := eLpNorm_le_of_ae_eNorm_bound
      (f := fun _ : ℝ => eLpNorm (fun _ : Space d => (1 : ℝ)) r
        (volume.restrict D)) (p := q) (μ := volume.restrict I)
      (C := volume D ^ (1 / r.toReal)) aestronglyMeasurable_const
      (Filter.Eventually.of_forall fun _ => by
        simpa only [eNorm_eq_self] using hslice)
    simpa [one_div, Measure.restrict_apply_univ, smul_eq_mul] using h
  have hbound :
      mixedLpNorm q r I D (fun _ => (1 : ℝ)) ≤
        volume D ^ (1 / r.toReal) * volume I ^ (1 / q.toReal) := by
    change eLpNorm (fun _ : ℝ => eLpNorm (fun _ : Space d => (1 : ℝ)) r
      (volume.restrict D)) q (volume.restrict I) ≤ _
    exact houter
  have hDpow : volume D ^ (1 / r.toReal) < ∞ :=
    ENNReal.rpow_lt_top_of_nonneg
      (div_nonneg zero_le_one ENNReal.toReal_nonneg) hD.ne
  have hIpow : volume I ^ (1 / q.toReal) < ∞ :=
    ENNReal.rpow_lt_top_of_nonneg
      (div_nonneg zero_le_one ENNReal.toReal_nonneg) hI.ne
  have hRHS :
      volume D ^ (1 / r.toReal) * volume I ^ (1 / q.toReal) < ∞ :=
    ENNReal.mul_lt_top hDpow hIpow
  exact ⟨hbound, hbound.trans_lt hRHS⟩

/-- Active-set measure is controlled by the mixed indicator norm raised to
the exponent used in the level-set mass reduction. -/
theorem measure_active_set_le_mixed_indicator_power {d : ℕ}
    (q r q' r' : ℝ≥0∞)
    [ENNReal.HolderConjugate q q'] [ENNReal.HolderConjugate r r']
    (hq'0 : q' ≠ 0) (hq'top : q' ≠ ∞)
    (hr'0 : r' ≠ 0) (hr'top : r' ≠ ∞)
    (a : ℝ) (ha : 0 < a)
    (I : Set ℝ) (D : Set (Space d))
    (hI : volume I < ∞) (hD : volume D < ∞)
    (S : Set (SpaceTime d)) (hS : MeasurableSet S) :
    ((volume : Measure (SpaceTime d)).restrict (I ×ˢ D)) S ≤
      (volume D ^ (1 / r.toReal) * volume I ^ (1 / q.toReal)) *
        (mixedLpNorm (q' * ENNReal.ofReal a) (r' * ENNReal.ofReal a)
          I D (S.indicator (fun _ => (1 : ℝ)))) ^ a := by
  classical
  let u : SpaceTime d → ℝ := fun _ => (1 : ℝ)
  let χ : SpaceTime d → ℝ := S.indicator (fun _ => (1 : ℝ))
  let B : ℝ≥0∞ := volume D ^ (1 / r.toReal) * volume I ^ (1 / q.toReal)
  have hu : Measurable u := by
    dsimp [u]
    exact measurable_const
  have hχ : Measurable χ := by
    dsimp [χ]
    exact measurable_const.indicator hS
  rcases mixedLpNorm_const_one_bound q r I D hI hD with ⟨hconstBound, hconstN⟩
  rcases mixedLpNorm_indicator_const_one_bound q' r' hq'0 hq'top hr'0 hr'top
      I D hI hD S hS with ⟨_, hχN⟩
  have hholder := mixedLpNorm_holder q q' r r' I D u χ hu hχ hconstN hχN
  have hscaled := mixedLpNorm_indicator_scaled_exponents q' r' a ha I D S hS
  have hpoint (z : SpaceTime d) :
      ‖u z * χ z‖ₑ = S.indicator (fun _ => (1 : ℝ≥0∞)) z := by
    by_cases hz : z ∈ S <;> simp [u, χ, hz]
  have hmass :
      (∫⁻ z in I ×ˢ D, ‖u z * χ z‖ₑ) =
        ((volume : Measure (SpaceTime d)).restrict (I ×ˢ D)) S := by
    calc
      (∫⁻ z in I ×ˢ D, ‖u z * χ z‖ₑ) =
          ∫⁻ z in I ×ˢ D, S.indicator (fun _ => (1 : ℝ≥0∞)) z := by
        apply lintegral_congr
        exact hpoint
      _ = ((volume : Measure (SpaceTime d)).restrict (I ×ˢ D)) S := by
        exact lintegral_indicator_one hS
  have hgain :
      mixedLpNorm q r I D u * mixedLpNorm q' r' I D χ ≤
        B * (mixedLpNorm (q' * ENNReal.ofReal a) (r' * ENNReal.ofReal a)
          I D χ) ^ a := by
    calc
      mixedLpNorm q r I D u * mixedLpNorm q' r' I D χ =
          mixedLpNorm q' r' I D χ * mixedLpNorm q r I D u := mul_comm _ _
      _ ≤ mixedLpNorm q' r' I D χ * B := mul_le_mul_right hconstBound _
      _ = B * mixedLpNorm q' r' I D χ := mul_comm _ _
      _ = B * (mixedLpNorm (q' * ENNReal.ofReal a) (r' * ENNReal.ofReal a)
          I D χ) ^ a := by rw [hscaled]
  rw [← hmass]
  exact hholder.trans hgain

end MathLeanDirichletHeatKernelBounds.Internal.Interior
