/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Tactic.Linarith

/-! Smooth increasing time cutoffs with a uniform inverse-gap derivative bound. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open Set Filter
open scoped Topology ContDiff

/-- A smooth cutoff rising from zero at `a` to one at `b`. -/
def risingTimeCutoff (a b : ℝ) (_hab : a < b) (t : ℝ) : ℝ :=
  Real.smoothTransition ((t - a) / (b - a))

theorem risingTimeCutoff_contDiff (a b : ℝ) (hab : a < b) :
    ContDiff ℝ ∞ (risingTimeCutoff a b hab) :=
  Real.smoothTransition.contDiff.comp
    ((contDiff_id.sub contDiff_const).div_const (b - a))

theorem risingTimeCutoff_mem_Icc (a b : ℝ) (hab : a < b) (t : ℝ) :
    risingTimeCutoff a b hab t ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

theorem risingTimeCutoff_zero (a b : ℝ) (hab : a < b)
    {t : ℝ} (ht : t ≤ a) : risingTimeCutoff a b hab t = 0 :=
  Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) (sub_pos.mpr hab).le)

theorem risingTimeCutoff_one (a b : ℝ) (hab : a < b)
    {t : ℝ} (ht : b ≤ t) : risingTimeCutoff a b hab t = 1 :=
  Real.smoothTransition.one_of_one_le
    ((one_le_div (sub_pos.mpr hab)).mpr (sub_le_sub_right ht a))

theorem risingTimeCutoff_monotone (a b : ℝ) (hab : a < b) :
    Monotone (risingTimeCutoff a b hab) := by
  intro t r htr
  exact Real.smoothTransition.monotone
    (div_le_div_of_nonneg_right (sub_le_sub_right htr a) (sub_pos.mpr hab).le)

private theorem smoothTransition_deriv_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, |deriv Real.smoothTransition t| ≤ C := by
  have hc : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff : ContDiff ℝ 1 _).continuous_deriv_one
  obtain ⟨B, hB⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ) 1)).exists_bound_of_continuousOn
    hc.continuousOn
  let C : ℝ := |B| + 1
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro t
  by_cases ht0 : t < 0
  · have heq : EqOn Real.smoothTransition (fun _ : ℝ => 0) (Iio 0) :=
      fun _ hx => Real.smoothTransition.zero_of_nonpos hx.le
    have hd : deriv Real.smoothTransition t = 0 := by
      simpa only [deriv_const] using heq.deriv isOpen_Iio ht0
    rw [hd, abs_zero]
    exact hC.le
  by_cases ht1 : 1 < t
  · have heq : EqOn Real.smoothTransition (fun _ : ℝ => 1) (Ioi 1) :=
      fun _ hx => Real.smoothTransition.one_of_one_le hx.le
    have hd : deriv Real.smoothTransition t = 0 := by
      simpa only [deriv_const] using heq.deriv isOpen_Ioi ht1
    rw [hd, abs_zero]
    exact hC.le
  have ht : t ∈ Icc (0 : ℝ) 1 := ⟨le_of_not_gt ht0, le_of_not_gt ht1⟩
  calc
    |deriv Real.smoothTransition t| ≤ B := by
      simpa only [Real.norm_eq_abs] using hB t ht
    _ ≤ C := (le_abs_self B).trans (le_add_of_nonneg_right zero_le_one)

theorem risingTimeCutoff_deriv (a b : ℝ) (hab : a < b) (t : ℝ) :
    deriv (risingTimeCutoff a b hab) t =
      deriv Real.smoothTransition ((t - a) / (b - a)) / (b - a) := by
  have hlinear : HasDerivAt (fun r : ℝ => (r - a) / (b - a))
      (1 / (b - a)) t := ((hasDerivAt_id t).sub_const a).div_const (b - a)
  have hstep : HasDerivAt Real.smoothTransition
      (deriv Real.smoothTransition ((t - a) / (b - a)))
      ((t - a) / (b - a)) := by
    have hdiff : Differentiable ℝ Real.smoothTransition :=
      (Real.smoothTransition.contDiff : ContDiff ℝ 1 _).differentiable (by norm_num)
    exact (hdiff _).hasDerivAt
  change deriv (Real.smoothTransition ∘ (fun r : ℝ => (r - a) / (b - a))) t = _
  simpa only [mul_one_div] using (hstep.comp t hlinear).deriv

/-- One numerical constant controls every rising cutoff, before the two times
and their gap are chosen. The derivative vanishes on both constant regions. -/
theorem risingTimeCutoff_deriv_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (a b : ℝ) (hab : a < b) (t : ℝ),
      |deriv (risingTimeCutoff a b hab) t| ≤ C / (b - a) := by
  obtain ⟨C, hC, hbound⟩ := smoothTransition_deriv_bound
  refine ⟨C, hC, ?_⟩
  intro a b hab t
  rw [risingTimeCutoff_deriv, abs_div, abs_of_pos (sub_pos.mpr hab)]
  exact div_le_div_of_nonneg_right (hbound _) (sub_pos.mpr hab).le

/-- A time cutoff on the original parabolic interval, already equal to one
throughout the half-radius interval. Its constant depends only on `s`. -/
theorem exists_parabolic_risingTimeCutoff (s : ℝ) (hs : 0 < s) :
    ∃ C : ℝ, 0 < C ∧ ∀ (R : ℝ), 0 < R → ∀ t₀ : ℝ,
      ∃ η : ℝ → ℝ,
        ContDiff ℝ ∞ η ∧
        (∀ t, η t ∈ Icc (0 : ℝ) 1) ∧
        (∀ t, t ≤ t₀ - R ^ (2 * s) → η t = 0) ∧
        (∀ t, t₀ - (R / 2) ^ (2 * s) ≤ t → η t = 1) ∧
        (∀ t, |deriv η t| ≤ C * R ^ (-2 * s)) := by
  obtain ⟨B, hB, hbound⟩ := risingTimeCutoff_deriv_bound
  let δ : ℝ := 1 - (1 / 2 : ℝ) ^ (2 * s)
  have hδ : 0 < δ := sub_pos.mpr
    (Real.rpow_lt_one (by norm_num) (by norm_num) (mul_pos zero_lt_two hs))
  refine ⟨B / δ, div_pos hB hδ, ?_⟩
  intro R hR t₀
  have hp : 0 < R ^ (2 * s) := Real.rpow_pos_of_pos hR _
  have hscale : (R / 2) ^ (2 * s) = R ^ (2 * s) * (1 / 2 : ℝ) ^ (2 * s) := by
    rw [div_eq_mul_inv, Real.mul_rpow hR.le (by norm_num)]
    rw [one_div]
  have hgap : (t₀ - (R / 2) ^ (2 * s)) - (t₀ - R ^ (2 * s)) =
      δ * R ^ (2 * s) := by
    rw [hscale]
    dsimp [δ]
    ring
  have hab : t₀ - R ^ (2 * s) < t₀ - (R / 2) ^ (2 * s) := by
    apply sub_pos.mp
    rw [hgap]
    exact mul_pos hδ hp
  let η : ℝ → ℝ := risingTimeCutoff
    (t₀ - R ^ (2 * s)) (t₀ - (R / 2) ^ (2 * s)) hab
  refine ⟨η, risingTimeCutoff_contDiff _ _ hab,
    risingTimeCutoff_mem_Icc _ _ hab, ?_, ?_, ?_⟩
  · exact fun t ht => risingTimeCutoff_zero _ _ hab ht
  · exact fun t ht => risingTimeCutoff_one _ _ hab ht
  · intro t
    have h := hbound _ _ hab t
    have heq : B / ((t₀ - (R / 2) ^ (2 * s)) - (t₀ - R ^ (2 * s))) =
        (B / δ) * R ^ (-2 * s) := by
      rw [hgap, show -2 * s = -(2 * s) by ring, Real.rpow_neg hR.le]
      field_simp
    exact h.trans_eq heq

end MathLeanDirichletHeatKernelBounds.Internal.Variational
