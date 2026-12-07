/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.MixedNorms

/-! Finite-volume control of mixed norms of measurable-set indicators. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open MeasureTheory
open scoped ENNReal

/-- A measurable space-time indicator has finite mixed norm on finite-volume
time and space sets, with its norm bounded by the product of the volume powers. -/
theorem mixedLpNorm_indicator_const_one_bound {d : ℕ}
    (q r : ℝ≥0∞) (hq0 : q ≠ 0) (hqtop : q ≠ ∞)
    (hr0 : r ≠ 0) (hrtop : r ≠ ∞)
    (I : Set ℝ) (D : Set (Space d))
    (hI : volume I < ∞) (hD : volume D < ∞)
    (S : Set (SpaceTime d)) (hS : MeasurableSet S) :
    mixedLpNorm q r I D (S.indicator (fun _ => (1 : ℝ))) ≤
        volume D ^ (1 / r.toReal) * volume I ^ (1 / q.toReal) ∧
      mixedLpNorm q r I D (S.indicator (fun _ => (1 : ℝ))) < ∞ := by
  let u : SpaceTime d → ℝ := S.indicator (fun _ => (1 : ℝ))
  have hu : Measurable u := by
    dsimp [u]
    exact measurable_const.indicator hS
  have hslice (t : ℝ) :
      eLpNorm (fun x : Space d => u (t, x)) r (volume.restrict D) ≤
        volume D ^ (1 / r.toReal) := by
    have hstrong : AEStronglyMeasurable (fun x : Space d => u (t, x))
        (volume.restrict D) :=
      (hu.comp (Measurable.prodMk measurable_const measurable_id)).aestronglyMeasurable
    calc
      eLpNorm (fun x : Space d => u (t, x)) r (volume.restrict D) ≤
          eLpNorm (fun _ : Space d => (1 : ℝ)) r (volume.restrict D) :=
        eLpNorm_mono_eNorm hstrong (by
          intro x
          by_cases hx : (t, x) ∈ S <;> simp [u, hx])
      _ = volume D ^ (1 / r.toReal) := by
        rw [eLpNorm_const' (1 : ℝ) hr0 hrtop]
        simp
  have hbound :
      mixedLpNorm q r I D (S.indicator (fun _ => (1 : ℝ))) ≤
        volume D ^ (1 / r.toReal) * volume I ^ (1 / q.toReal) := by
    unfold mixedLpNorm
    calc
      eLpNorm (fun t : ℝ => eLpNorm (fun x : Space d => u (t, x)) r
          (volume.restrict D)) q (volume.restrict I) ≤
        eLpNorm (fun _ : ℝ => volume D ^ (1 / r.toReal)) q
          (volume.restrict I) := by
            apply eLpNorm_mono_eNorm
              (measurable_spatial_eLpNorm r D u hu).aestronglyMeasurable
            intro t
            simpa only [eNorm_eq_self] using hslice t
      _ = volume D ^ (1 / r.toReal) * volume I ^ (1 / q.toReal) := by
        rw [eLpNorm_const' _ hq0 hqtop]
        simp
  have hDpow : volume D ^ (1 / r.toReal) < ∞ :=
    ENNReal.rpow_lt_top_of_nonneg
      (div_nonneg zero_le_one ENNReal.toReal_nonneg) hD.ne
  have hIpow : volume I ^ (1 / q.toReal) < ∞ :=
    ENNReal.rpow_lt_top_of_nonneg
      (div_nonneg zero_le_one ENNReal.toReal_nonneg) hI.ne
  have hRHS : volume D ^ (1 / r.toReal) * volume I ^ (1 / q.toReal) < ∞ :=
    ENNReal.mul_lt_top hDpow hIpow
  exact ⟨hbound, hbound.trans_lt hRHS⟩

end MathLeanDirichletHeatKernelBounds.Internal.Interior
