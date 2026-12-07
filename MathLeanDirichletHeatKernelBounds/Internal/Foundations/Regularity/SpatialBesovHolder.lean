/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.TranslationCampanatoOscillation
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.SpatialCampanatoHolder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! The local Besov-to-Hölder bound for an already continuous representative.
The actual PDE consumer must produce that representative from the original weak
solution. This file does not construct a representative from arbitrary Lp data. -/

public section
noncomputable section
namespace MathLeanDirichletHeatKernelBounds.Internal
open Set Metric MeasureTheory
open scoped ENNReal

/-- A continuous local representative with actual local Lp translation bounds
has the source-strict spatial Hölder gain. The constant precedes `f` and `M`.
This is the continuous-representative form of the BLS2018 Morrey argument. -/
theorem spatial_holder_of_translation_bound
    {d : ℕ} (hd : 0 < d) (p β γ : ℝ) (hp : 1 < p)
    (hβ : 0 < β) (hβone : β < 1) (hγ : 0 < γ)
    (hγβ : γ < β - (d : ℝ) / p) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : Space d → ℝ,
      ContinuousOn f (ball 0 1) →
      MemLp f (ENNReal.ofReal p) (volume.restrict (ball (0 : Space d) 2)) →
      ∀ M : ℝ, 0 ≤ M →
      (∀ h : Space d, ‖h‖ ≤ (1 / 2 : ℝ) →
        MemLp (fun x => f (x + h) - f x) (ENNReal.ofReal p)
          (volume.restrict (ball (0 : Space d) 1)) ∧
        eLpNorm (fun x => f (x + h) - f x) (ENNReal.ofReal p)
          (volume.restrict (ball (0 : Space d) 1)) ≤
            ENNReal.ofReal (M * ‖h‖ ^ β)) →
      ∀ x ∈ ball (0 : Space d) (1 / 4 : ℝ),
      ∀ y ∈ ball (0 : Space d) (1 / 4 : ℝ), ‖x - y‖ ≤ 1 / 32 →
        |f x - f y| ≤ C * M * ‖x - y‖ ^ γ := by
  have hp0 : 0 < p := lt_trans (by norm_num) hp
  have hdReal : 0 < (d : ℝ) := by exact_mod_cast hd
  have hdp : 0 < (d : ℝ) / p := div_pos hdReal hp0
  have hγone : γ < 1 := by linarith only [hγβ, hdp, hβone]
  obtain ⟨Co, hCo, hosc⟩ :=
    translation_campanato_oscillation hd p β γ hp hβ hβone hγ hγβ
  obtain ⟨Ch, hCh, hholder⟩ := spatial_campanato_holder_exists hd γ hγ hγone
  refine ⟨Ch * Co, mul_pos hCh hCo, ?_⟩
  intro f hfcont hf M hM hdelta x hx y hy hxy
  let : IsFiniteMeasure ((volume : Measure (Space d)).restrict (ball 0 1)) :=
    isFiniteMeasure_restrict.mpr measure_ball_ne_top
  have hpENN : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp.le
  have hi : IntegrableOn f (ball (0 : Space d) 1) volume :=
    (hf.mono_measure (Measure.restrict_mono
      (ball_subset_ball (by norm_num : (1 : ℝ) ≤ 2)) le_rfl)).integrable hpENN
  have hactual := hosc f M hf hM hdelta
  have hpoint := hholder f hfcont hi (Co * M) (mul_nonneg hCo.le hM)
    hactual x hx y hy hxy
  simpa only [mul_assoc] using hpoint

end MathLeanDirichletHeatKernelBounds.Internal
