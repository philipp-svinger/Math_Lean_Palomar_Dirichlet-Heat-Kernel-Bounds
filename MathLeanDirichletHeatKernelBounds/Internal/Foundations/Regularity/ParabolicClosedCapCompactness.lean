/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Interface.Definitions
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.ProperLocalHolderCompactness
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith

/-! A common subsequence on all actual closed backward caps. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open Filter Metric Set
open scoped Topology

private theorem local_rpow_le_lower_power
    {a β D x : ℝ} (hβ : 0 < β) (hβα : β ≤ a) (hx : 0 ≤ x) (hxD : x ≤ D) :
    x ^ a ≤ D ^ (a - β) * x ^ β := by
  have ha : 0 < a := hβ.trans_le hβα
  rcases hx.eq_or_lt with hx₀ | hx₀
  · simp only [← hx₀, Real.zero_rpow hβ.ne', Real.zero_rpow ha.ne', mul_zero, le_refl]
  · calc
      x ^ a = x ^ (a - β) * x ^ β := by
        rw [← Real.rpow_add hx₀, sub_add_cancel]
      _ ≤ D ^ (a - β) * x ^ β :=
        mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hx hxD (sub_nonneg.mpr hβα))
          (Real.rpow_nonneg hx _)

/-- Joint parabolic Hölder bounds on every fixed closed cap give one
subsequence converging on all compact subsets of the closed ancient region.
The original values, including terminal values of the chosen representatives,
are used on those compact subsets. -/
theorem exists_parabolic_closed_cap_uniform_subsequence_of_exponents
    {d : ℕ} {s κ μ : ℝ} (hs : 0 < s) (hκ : 0 < κ) (hμ : 0 < μ) (un : ℕ → SpaceTime d → ℝ)
    (hLocal : ∀ R : ℝ, 1 ≤ R → ∃ C : ℝ, 0 ≤ C ∧
      let Q := Icc (-(R ^ (2 * s))) 0 ×ˢ closedBall (0 : Space d) R
      ∀ᶠ n in atTop,
        (∀ z ∈ Q, |un n z| ≤ C) ∧
        ∀ z ∈ Q, ∀ w ∈ Q,
          |un n z - un n w| ≤ C * (‖z.2 - w.2‖ ^ κ + |z.1 - w.1| ^ μ)) :
    ∃ (u : SpaceTime d → ℝ) (σ : ℕ → ℕ), Continuous u ∧ StrictMono σ ∧
      ∀ K : Set (SpaceTime d), IsCompact K →
        K ⊆ Iic (0 : ℝ) ×ˢ univ →
        TendstoUniformlyOn (fun n => un (σ n)) u atTop K := by
  let β := min κ μ
  have hβ : 0 < β := lt_min hκ hμ
  have hβs : β ≤ κ := min_le_left _ _
  have hβt : β ≤ μ := min_le_right _ _
  let clamp (z : SpaceTime d) : SpaceTime d := (min z.1 0, z.2)
  let vn (n : ℕ) (z : SpaceTime d) := un n (clamp z)
  have hBounds : ∀ R : ℝ, 0 < R → ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ n in atTop,
      (∀ z ∈ closedBall (0 : SpaceTime d) R, |vn n z| ≤ A) ∧
      ∀ z ∈ closedBall (0 : SpaceTime d) R, ∀ w ∈ closedBall (0 : SpaceTime d) R,
        |vn n z - vn n w| ≤ A * ‖z - w‖ ^ β := by
    intro R hR
    have hS₀ : ∀ᶠ S : ℝ in atTop, R ≤ S ^ (2 * s) :=
      (tendsto_rpow_atTop (mul_pos (by norm_num) hs)).eventually (eventually_ge_atTop R)
    obtain ⟨S, hS₁, hSP⟩ := ((eventually_ge_atTop (max 1 R)).and hS₀).exists
    obtain ⟨C, hC, hCap⟩ := hLocal S ((le_max_left _ _).trans hS₁)
    let Q := Icc (-(S ^ (2 * s))) 0 ×ˢ closedBall (0 : Space d) S
    let D : ℝ := max 1 (2 * R)
    let B : ℝ := D ^ (κ - β) + D ^ (μ - β)
    have hD : 1 ≤ D := le_max_left _ _
    have hB : 1 ≤ B :=
      (Real.one_le_rpow hD (sub_nonneg.mpr hβs)).trans
        (le_add_of_nonneg_right (Real.rpow_nonneg (zero_le_one.trans hD) _))
    have hzNorm (z : SpaceTime d) (hz : z ∈ closedBall (0 : SpaceTime d) R) : ‖z‖ ≤ R := by
      simpa only [dist_zero_right] using mem_closedBall.mp hz
    have hQ (z : SpaceTime d) (hz : z ∈ closedBall (0 : SpaceTime d) R) : clamp z ∈ Q := by
      have hT : |z.1| ≤ R := by
        rw [← Real.norm_eq_abs]
        exact (norm_fst_le z).trans (hzNorm z hz)
      have hX : ‖z.2‖ ≤ S := (norm_snd_le z).trans
        ((hzNorm z hz).trans ((le_max_right _ _).trans hS₁))
      have hSP₀ : 0 ≤ S ^ (2 * s) := Real.rpow_nonneg
        (zero_le_one.trans ((le_max_left _ _).trans hS₁)) _
      exact ⟨⟨le_min ((neg_le_neg hSP).trans (abs_le.mp hT).1)
          (neg_nonpos.mpr hSP₀), min_le_right _ _⟩,
        mem_closedBall.mpr (by simpa only [dist_zero_right] using hX)⟩
    refine ⟨C * B, mul_nonneg hC (zero_le_one.trans hB), ?_⟩
    filter_upwards [hCap] with n hn
    constructor
    · intro z hz
      exact (hn.1 (clamp z) (hQ z hz)).trans
        (le_mul_of_one_le_right hC hB)
    · intro z hz w hw
      have hSpace : ‖z.2 - w.2‖ ≤ ‖z - w‖ := norm_snd_le (z - w)
      have hTime : |(clamp z).1 - (clamp w).1| ≤ ‖z - w‖ := by
        have hT : |z.1 - w.1| ≤ ‖z - w‖ := by
          rw [← Real.norm_eq_abs]
          exact norm_fst_le (z - w)
        exact (abs_min_sub_min_le_max z.1 0 w.1 0).trans
          (max_le hT (by simpa only [sub_self, abs_zero] using norm_nonneg (z - w)))
      have hDist : ‖z - w‖ ≤ D :=
        ((norm_sub_le z w).trans (add_le_add (hzNorm z hz) (hzNorm w hw))).trans
          (by simpa only [D, two_mul] using (le_max_right (1 : ℝ) (2 * R)))
      have hPowerS := (Real.rpow_le_rpow (norm_nonneg (z.2 - w.2)) hSpace hκ.le).trans
        (local_rpow_le_lower_power hβ hβs (norm_nonneg _) hDist)
      have hPowerT := (Real.rpow_le_rpow (abs_nonneg _) hTime hμ.le).trans
        (local_rpow_le_lower_power hβ hβt (norm_nonneg _) hDist)
      calc
        _ ≤ C * (‖z.2 - w.2‖ ^ κ + |(clamp z).1 - (clamp w).1| ^ μ) :=
          hn.2 (clamp z) (hQ z hz) (clamp w) (hQ w hw)
        _ ≤ C * (D ^ (κ - β) * ‖z - w‖ ^ β +
            D ^ (μ - β) * ‖z - w‖ ^ β) :=
          mul_le_mul_of_nonneg_left (add_le_add hPowerS hPowerT) hC
        _ = _ := by rw [← add_mul, ← mul_assoc]
  obtain ⟨u, hu, σ, hσ, _, hCompact⟩ :=
    exists_proper_locally_uniform_subsequence_of_eventual_holder_bounds hβ vn hBounds
  refine ⟨u, σ, hu, hσ, fun K hK hClosed => (hCompact K hK).congr ?_⟩
  filter_upwards [] with n z hz
  have ht : z.1 ≤ 0 := (hClosed hz).1
  simp only [vn, clamp, min_eq_left ht, Prod.mk.eta]

/-- The closed-cap compactness statement at the standard parabolic exponents. -/
theorem exists_parabolic_closed_cap_uniform_subsequence
    {d : ℕ} {s : ℝ} (hs : 0 < s) (un : ℕ → SpaceTime d → ℝ)
    (hLocal : ∀ R : ℝ, 1 ≤ R → ∃ C : ℝ, 0 ≤ C ∧
      let Q := Icc (-(R ^ (2 * s))) 0 ×ˢ closedBall (0 : Space d) R
      ∀ᶠ n in atTop,
        (∀ z ∈ Q, |un n z| ≤ C) ∧
        ∀ z ∈ Q, ∀ w ∈ Q,
          |un n z - un n w| ≤ C * (‖z.2 - w.2‖ ^ s + |z.1 - w.1| ^ (1 / 2 : ℝ))) :
    ∃ (u : SpaceTime d → ℝ) (σ : ℕ → ℕ), Continuous u ∧ StrictMono σ ∧
      ∀ K : Set (SpaceTime d), IsCompact K →
        K ⊆ Iic (0 : ℝ) ×ˢ univ →
        TendstoUniformlyOn (fun n => un (σ n)) u atTop K := by
  exact exists_parabolic_closed_cap_uniform_subsequence_of_exponents hs hs
    (by norm_num : (0 : ℝ) < 1 / 2) un hLocal

end MathLeanDirichletHeatKernelBounds.Internal
