/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.SobolevSequence
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.SobolevLevelSets

/-! Reusable mathematical consequences and concrete adapters. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.SobolevSequence

open MathLeanDirichletHeatKernelBounds.Internal
open MeasureTheory
open scoped ENNReal

/-- Actual-use check of the discrete ingredient at the sharp Sobolev exponent.
The finite bound, the infinite bound, and both endpoint limits all use the
same decreasing bounded sequence. -/
theorem fractional_sobolev_sequence
    {d : ℕ} {s : ℝ} (hs : 0 < s) (hd : 2 * s < (d : ℝ))
    (a : ℤ → ℝ) (ha : ∀ k, 0 ≤ a k)
    (hmono : ∀ k, a (k + 1) ≤ a k) (M : ℝ)
    (hM : ∀ k, a k ≤ M) (u : ℤ) (hu : ∀ k, u ≤ k → a k = 0)
    (l : ℤ) (n : ℕ) :
    ((∑ j ∈ Finset.range (n + 1),
      (4 : ℝ) ^ (l + (j : ℤ)) * (a (l + (j : ℤ))) ^ (1 - 2 * s / (d : ℝ))) +
      (4 : ℝ) ^ (l + (n : ℤ)) * (a (l + (n : ℤ))) ^ (1 - 2 * s / (d : ℝ)) ≤
      2 * ((4 : ℝ) ^ l * (a l) ^ (1 - 2 * s / (d : ℝ))) +
      8 * 8 ^ ((2 * s / (d : ℝ)) / (1 - 2 * s / (d : ℝ))) *
        ∑ j ∈ Finset.range n,
          (4 : ℝ) ^ (l + (j : ℤ)) *
            (a (l + (j : ℤ) + 1) * a (l + (j : ℤ)) ^ (-(2 * s / (d : ℝ))))) ∧
    ((∑' k : ℤ, (4 : ℝ) ^ k * (a k) ^ (1 - 2 * s / (d : ℝ))) ≤
      8 * 8 ^ ((2 * s / (d : ℝ)) / (1 - 2 * s / (d : ℝ))) *
        ∑' k : ℤ, if 0 < a k then
          (4 : ℝ) ^ k * (a (k + 1) * a k ^ (-(2 * s / (d : ℝ)))) else 0) ∧
    Filter.Tendsto a Filter.atTop (nhds 0) ∧
    Filter.Tendsto
      (fun m : ℕ => (4 : ℝ) ^ (-(m : ℤ)) *
        (a (-(m : ℤ))) ^ (1 - 2 * s / (d : ℝ)))
      Filter.atTop (nhds 0) := by
  have hd0 : (0 : ℝ) < d := by linarith
  have hδ : 0 < 2 * s / (d : ℝ) := div_pos (by positivity) hd0
  have hδ1 : 2 * s / (d : ℝ) < 1 :=
    (div_lt_one hd0).mpr hd
  exact ⟨sobolevSequence_finite hδ hδ1 a ha hmono l n,
    sobolevSequence_inequality hδ hδ1 a ha hmono M hM u hu,
    sobolevSequence_upper_tendsto a u hu,
    sobolevSequence_low_remainder_tendsto hδ1 a ha M hM u hu⟩

/-- The actual dyadic superlevel volumes of bounded data with finite-measure
support meet all of the sequence assumptions. -/
theorem dyadic_superlevel_sequence_hypotheses {d : ℕ}
    (v : Space d → ℝ) (hvL2 : MemLp v 2 volume)
    (E : Set (Space d))
    (hEfin : (volume : Measure (Space d)) E < ∞)
    (hsupport : ∀ x, v x ≠ 0 → x ∈ E)
    (B : ℝ) (hB : ∀ x, |v x| ≤ B) :
    let a (k : ℤ) : ℝ :=
      (volume : Measure (Space d)).real {x | (2 : ℝ) ^ k < |v x|}
    (∀ k, 0 ≤ a k) ∧
    (∀ k, a (k + 1) ≤ a k) ∧
    (∀ k, a k ≤ (volume : Measure (Space d)).real E) ∧
    ∃ u : ℤ, ∀ k, u ≤ k → a k = 0 := by
  dsimp
  let a (k : ℤ) : ℝ :=
    (volume : Measure (Space d)).real {x | (2 : ℝ) ^ k < |v x|}
  have ha (k : ℤ) : 0 ≤ a k := by
    simp [a, Measure.real_def]
  have hfin (k : ℤ) :
      (volume : Measure (Space d)) {x | (2 : ℝ) ^ k < |v x|} < ∞ :=
    measure_abs_superlevel_lt_top hvL2 (by positivity)
  have hmono (k : ℤ) : a (k + 1) ≤ a k := by
    apply ENNReal.toReal_mono (hfin k).ne
    apply measure_mono
    intro x hx
    exact lt_of_le_of_lt
      (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : k ≤ k + 1)) hx
  have hM (k : ℤ) : a k ≤ (volume : Measure (Space d)).real E := by
    apply ENNReal.toReal_mono hEfin.ne
    apply measure_mono
    intro x hx
    apply hsupport
    apply (abs_pos.mp (lt_of_lt_of_le (by positivity : (0 : ℝ) < (2 : ℝ) ^ k) hx.le))
  have hex : ∃ u : ℤ, B < (2 : ℝ) ^ u := by
    obtain ⟨n, hn⟩ :=
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).eventually_gt_atTop B
        |>.exists
    exact ⟨n, by simpa only [zpow_natCast] using hn⟩
  obtain ⟨u, hu⟩ := hex
  refine ⟨ha, hmono, hM, u, ?_⟩
  intro k hk
  have hpow : B < (2 : ℝ) ^ k :=
    lt_of_lt_of_le hu (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hk)
  have hempty : {x : Space d | (2 : ℝ) ^ k < |v x|} = ∅ := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    exact not_lt_of_ge ((hB x).trans hpow.le)
  simp [hempty, Measure.real_def]

/-- Apply the discrete inequality to the actual dyadic superlevel sequence
of bounded finite-support L² data. -/
theorem dyadic_superlevel_sequence {d : ℕ} {s : ℝ}
    (hs : 0 < s) (hd : 2 * s < (d : ℝ))
    (v : Space d → ℝ) (hvL2 : MemLp v 2 volume)
    (E : Set (Space d))
    (hEfin : (volume : Measure (Space d)) E < ∞)
    (hsupport : ∀ x, v x ≠ 0 → x ∈ E)
    (B : ℝ) (hB : ∀ x, |v x| ≤ B) :
    let a (k : ℤ) : ℝ :=
      (volume : Measure (Space d)).real {x | (2 : ℝ) ^ k < |v x|}
    ∃ u : ℤ, (∀ k, u ≤ k → a k = 0) ∧
      ((∑' k : ℤ, (4 : ℝ) ^ k * (a k) ^ (1 - 2 * s / (d : ℝ))) ≤
        8 * 8 ^ ((2 * s / (d : ℝ)) / (1 - 2 * s / (d : ℝ))) *
          ∑' k : ℤ, if 0 < a k then
            (4 : ℝ) ^ k * (a (k + 1) * a k ^ (-(2 * s / (d : ℝ)))) else 0) ∧
      Filter.Tendsto a Filter.atTop (nhds 0) ∧
      Filter.Tendsto
        (fun m : ℕ => (4 : ℝ) ^ (-(m : ℤ)) *
          (a (-(m : ℤ))) ^ (1 - 2 * s / (d : ℝ)))
        Filter.atTop (nhds 0) := by
  dsimp
  let a (k : ℤ) : ℝ :=
    (volume : Measure (Space d)).real {x | (2 : ℝ) ^ k < |v x|}
  obtain ⟨ha, hmono, hM, u, hu⟩ :=
    dyadic_superlevel_sequence_hypotheses v hvL2 E hEfin hsupport B hB
  have h := fractional_sobolev_sequence hs hd a ha hmono
    ((volume : Measure (Space d)).real E) hM u hu 0 0
  exact ⟨u, hu, h.2.1, h.2.2.1, h.2.2.2⟩

end MathLeanDirichletHeatKernelBounds.Internal.SobolevSequence
