/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Order.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Data-only numerical choices for the quadratic oscillation iteration. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open Filter
open scoped Topology

/-- A positive real power tends to zero at zero, so it can be made smaller
than any positive budget while also respecting an independent upper bound. -/
private theorem exists_positive_rpow_small (a B bound : ℝ)
    (ha : 0 < a) (hB : 0 < B) (hbound : 0 < bound) :
    ∃ r : ℝ, 0 < r ∧ r ≤ bound ∧ r ^ a ≤ B := by
  have hlim : Tendsto (fun r : ℝ => r ^ a) (𝓝 0) (𝓝 0) := by
    simpa [Real.zero_rpow ha.ne'] using
      (Real.continuousAt_rpow_const 0 a (Or.inr ha.le)).tendsto
  have hev : ∀ᶠ r : ℝ in 𝓝 0, r ^ a < B :=
    hlim.eventually (Iio_mem_nhds hB)
  obtain ⟨ε, hε, hnear⟩ := Metric.eventually_nhds_iff.mp hev
  let r : ℝ := min bound (ε / 2)
  have hr : 0 < r := by
    dsimp [r]
    exact lt_min hbound (by positivity)
  have hrbound : r ≤ bound := by
    dsimp [r]
    exact min_le_left _ _
  have hrε : r < ε := by
    dsimp [r]
    exact (min_le_right _ _).trans_lt (by linarith)
  have hdist : dist r (0 : ℝ) < ε := by
    simpa [Real.dist_eq, abs_of_pos hr] using hrε
  exact ⟨r, hr, hrbound, (hnear hdist).le⟩

/-- The quadratic iteration scales are chosen from `s`, the fixed expansion
parameters, and the tail recurrence constant alone. The time containment
condition uses the standard `R ^ (2*s)` time scale. -/
theorem exists_quadratic_oscillation_parameters
    (s δ η C : ℝ) (hs : 0 < s)
    (hδ : 0 < δ) (hδ1 : δ < 1)
    (hη : 0 < η) (hη1 : η < 1) (hC : 0 < C) :
    ∃ Gamma c lambda : ℝ,
      0 < Gamma ∧ C + 1 ≤ Gamma ∧
      0 < c ∧ c ≤ 1 / 4 ∧
      c ^ (2 * s) * Gamma ≤ η / 4 ∧
      0 < lambda ∧ lambda < 1 ∧ lambda ≤ c / 2 ∧
      lambda ^ (2 * s) ≤ (δ / 2) * c ^ (2 * s) ∧
      lambda ^ (2 * s) * Gamma + C * (η / 4) ≤ Gamma * (1 - η / 4) := by
  let a : ℝ := 2 * s
  let Gamma : ℝ := 2 * (C + 1)
  have ha : 0 < a := by
    dsimp [a]
    positivity
  have hGamma : 0 < Gamma := by
    dsimp [Gamma]
    positivity
  have hGammaC : C + 1 ≤ Gamma := by
    dsimp [Gamma]
    linarith
  have hCGamma : C < Gamma := by
    linarith [hGammaC]
  obtain ⟨c, hc, hcBound, hcPower⟩ :=
    exists_positive_rpow_small a ((η / 4) / Gamma) (1 / 4)
      ha (div_pos (div_pos hη (by norm_num)) hGamma) (by norm_num)
  have hcPowerGamma : c ^ a * Gamma ≤ η / 4 :=
    (le_div_iff₀ hGamma).mp hcPower
  have hEtaQuarter : η / 4 < (1 : ℝ) / 4 := by
    linarith
  have hThreeQuarter : (3 : ℝ) / 4 < 1 - η / 4 := by
    linarith
  have hCPart : C * (η / 4) < C * ((1 : ℝ) / 4) :=
    mul_lt_mul_of_pos_left hEtaQuarter hC
  have hCQuarter : C * ((1 : ℝ) / 4) < Gamma * ((1 : ℝ) / 4) :=
    mul_lt_mul_of_pos_right hCGamma (by norm_num)
  have hQuarterThreeQuarter : Gamma * ((1 : ℝ) / 4) < Gamma * ((3 : ℝ) / 4) :=
    mul_lt_mul_of_pos_left (by norm_num) hGamma
  have hThreeQuarterTerm : Gamma * ((3 : ℝ) / 4) < Gamma * (1 - η / 4) :=
    mul_lt_mul_of_pos_left hThreeQuarter hGamma
  have hSlack : 0 < Gamma * (1 - η / 4) - C * (η / 4) := by
    linarith [hCPart, hCQuarter, hQuarterThreeQuarter, hThreeQuarterTerm]
  have hTimeBudget : 0 < (δ / 2) * c ^ a :=
    mul_pos (div_pos hδ (by norm_num)) (Real.rpow_pos_of_pos hc a)
  have hTailBudget : 0 <
      (Gamma * (1 - η / 4) - C * (η / 4)) / Gamma :=
    div_pos hSlack hGamma
  have hlambdaCap : 0 < min (c / 2) (δ / 2) :=
    lt_min (div_pos hc (by norm_num)) (div_pos hδ (by norm_num))
  obtain ⟨lambda, hlambda, hlambdaBound, hlambdaPower⟩ :=
    exists_positive_rpow_small a
      (min ((δ / 2) * c ^ a)
        ((Gamma * (1 - η / 4) - C * (η / 4)) / Gamma))
      (min (c / 2) (δ / 2)) ha (lt_min hTimeBudget hTailBudget) hlambdaCap
  have hlambdaTime : lambda ^ a ≤ (δ / 2) * c ^ a :=
    (le_trans hlambdaPower (min_le_left _ _))
  have hlambdaTailPower : lambda ^ a ≤
      (Gamma * (1 - η / 4) - C * (η / 4)) / Gamma :=
    (le_trans hlambdaPower (min_le_right _ _))
  have hlambdaTail : lambda ^ a * Gamma ≤
      Gamma * (1 - η / 4) - C * (η / 4) :=
    (le_div_iff₀ hGamma).mp hlambdaTailPower
  have hlambdaHalfRadius : lambda ≤ c / 2 :=
    (le_trans hlambdaBound (min_le_left _ _))
  have hlambdaHalfTime : lambda ≤ δ / 2 :=
    (le_trans hlambdaBound (min_le_right _ _))
  have hlambdaLtOne : lambda < 1 := by
    linarith [hlambdaHalfTime, hδ1]
  refine ⟨Gamma, c, lambda, hGamma, hGammaC, hc, hcBound, ?_, hlambda,
    hlambdaLtOne, hlambdaHalfRadius, ?_, ?_⟩
  · simpa [a] using hcPowerGamma
  · simpa [a] using hlambdaTime
  · calc
      lambda ^ a * Gamma + C * (η / 4) ≤
          (Gamma * (1 - η / 4) - C * (η / 4)) + C * (η / 4) :=
        add_le_add hlambdaTail le_rfl
      _ = Gamma * (1 - η / 4) := by ring

end MathLeanDirichletHeatKernelBounds.Internal.Interior
