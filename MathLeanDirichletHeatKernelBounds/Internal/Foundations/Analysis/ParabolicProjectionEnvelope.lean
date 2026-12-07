/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith

/-! Selection at the strict-radius envelope in the projection blow-up argument. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open Filter Set
open scoped Topology

/-- Values of the normalized projection residual at strictly larger radii
within the original spatial cutoff. -/
def parabolicProjectionScoresAbove {ι : Type*} (score : ι → ℝ → ℝ) (r : ℝ) : Set ℝ :=
  {v | ∃ i ρ, r < ρ ∧ ρ < 1 ∧ v = score i ρ}

private theorem parabolicProjectionScoresAbove_antitone {ι : Type*} (score : ι → ℝ → ℝ) :
    Antitone (parabolicProjectionScoresAbove score) := by
  intro δ r hδ _ h
  obtain ⟨i, ρ, hρ, hρ₁, hv⟩ := h
  exact ⟨i, ρ, hδ.trans_lt hρ, hρ₁, hv⟩

/-- The strict-radius profile envelope selects actual small scales and
actual profiles whose residual is at least half its value at the chosen
scale. The strict upper envelope holds at every larger scale. -/
theorem exists_parabolic_projection_envelope_sequence
    {ι : Type*} (score : ι → ℝ → ℝ)
    (hBound : ∀ r : ℝ, 0 < r → BddAbove (parabolicProjectionScoresAbove score r))
    (hUnbounded : ∀ L : ℝ, ∃ i ρ, 0 < ρ ∧ ρ < 1 ∧ L < score i ρ) :
    ∃ (k : ℕ → ι) (r : ℕ → ℝ),
      (∀ n, 0 < r n) ∧ (∀ n, r n ≤ 1 / 8) ∧ Tendsto r atTop (𝓝 0) ∧
      let T (n : ℕ) := sSup (parabolicProjectionScoresAbove score (r n))
      (∀ n, 1 ≤ T n) ∧ Tendsto T atTop atTop ∧
      (∀ n, T n / 2 ≤ score (k n) (r n)) ∧
      ∀ n i ρ, r n < ρ → ρ < 1 → score i ρ ≤ T n := by
  obtain ⟨i₀, ρ₀, hρ₀, hρ₀₁, hi₀⟩ := hUnbounded 1
  let a (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  let δ (n : ℕ) : ℝ := min (min (1 / 8) ρ₀) (a n)
  have hδ (n : ℕ) : 0 < δ n := lt_min (lt_min (by norm_num) hρ₀) (by
    dsimp [a]
    positivity)
  have hδρ (n : ℕ) : δ n ≤ ρ₀ := (min_le_left _ _).trans (min_le_right _ _)
  have hSelect (n : ℕ) : ∃ i r, 0 < r ∧ r < δ n ∧
      (sSup (parabolicProjectionScoresAbove score r)) / 2 < score i r := by
    obtain ⟨L, hL⟩ := hBound (δ n / 2) (half_pos (hδ n))
    obtain ⟨j, ρ, hρ, hρ₁, hLarge⟩ := hUnbounded (2 * max L 1)
    let S := parabolicProjectionScoresAbove score (ρ / 2)
    have hρS : score j ρ ∈ S := ⟨j, ρ, by linarith only [hρ], hρ₁, rfl⟩
    have hBS : BddAbove S := hBound (ρ / 2) (half_pos hρ)
    have hHalf : max L 1 < sSup S / 2 :=
      (lt_div_iff₀ (by norm_num)).mpr (by rw [mul_comm]; exact hLarge.trans_le (le_csSup hBS hρS))
    have hPos : 0 < sSup S := by
      have := (le_max_right L 1).trans_lt hHalf
      linarith
    obtain ⟨b, hb, hBelow⟩ : ∃ b ∈ S, sSup S / 2 < b :=
      exists_lt_of_lt_csSup ⟨_, hρS⟩ (by linarith only [hPos])
    obtain ⟨i, r, hLow, hR₁, rfl⟩ := hb
    have hr : 0 < r := (half_pos hρ).trans hLow
    have hSmall : r < δ n := by
      by_contra! h
      have hIn : score i r ∈ parabolicProjectionScoresAbove score (δ n / 2) :=
        ⟨i, r, (by linarith only [hδ n] : δ n / 2 < δ n).trans_le h, hR₁, rfl⟩
      exact (not_lt_of_ge (hL hIn)) ((le_max_left L 1).trans_lt (hHalf.trans hBelow))
    have hNon : (parabolicProjectionScoresAbove score r).Nonempty :=
      ⟨score i₀ ρ₀, i₀, ρ₀, hSmall.trans_le (hδρ n), hρ₀₁, rfl⟩
    have hSup : sSup (parabolicProjectionScoresAbove score r) ≤ sSup S :=
      csSup_le hNon fun _ hx =>
        le_csSup hBS (parabolicProjectionScoresAbove_antitone score hLow.le hx)
    have hHigh := (div_le_div_of_nonneg_right hSup (by norm_num : (0 : ℝ) ≤ 2)).trans_lt hBelow
    exact ⟨i, r, hr, hSmall, hHigh⟩
  choose k r hr hSmall hHigh using hSelect
  let T (n : ℕ) := sSup (parabolicProjectionScoresAbove score (r n))
  have hrLip : ∀ n, r n ≤ 1 / 8 := fun n =>
    (hSmall n).le.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hrLim : Tendsto r atTop (𝓝 0) :=
    squeeze_zero (fun n => (hr n).le)
      (fun n => (hSmall n).le.trans (min_le_right _ _)) tendsto_one_div_add_atTop_nhds_zero_nat
  have hScoreLe (n : ℕ) (i : ι) (ρ : ℝ) (hρ : r n < ρ) (hρ₁ : ρ < 1) : score i ρ ≤ T n :=
    le_csSup (hBound (r n) (hr n)) ⟨i, ρ, hρ, hρ₁, rfl⟩
  have hT₁ (n : ℕ) : 1 ≤ T n :=
    hi₀.le.trans (hScoreLe n i₀ ρ₀ ((hSmall n).trans_le (hδρ n)) hρ₀₁)
  have hTLim : Tendsto T atTop atTop := by
    apply tendsto_atTop.mpr
    intro L
    obtain ⟨j, ρ, hρ, hρ₁, hj⟩ := hUnbounded L
    exact (hrLim.eventually_lt_const hρ).mono fun n hn => hj.le.trans (hScoreLe n j ρ hn hρ₁)
  exact ⟨k, r, hr, hrLip, hrLim, hT₁, hTLim, fun n => (hHigh n).le, hScoreLe⟩

end MathLeanDirichletHeatKernelBounds.Internal
