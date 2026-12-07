/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Tactic.Ring

/-! Elementary upper bounds for the literal decreasing Kato cutoff on a
nonnegative pair. These statements contain no Sobolev, PDE or indicator-carrier
assertion. -/

@[expose] public section

namespace MathLeanDirichletHeatKernelBounds.Internal

open Filter
open scoped Topology

private theorem katoCutoffCoeff_mul_le_abs (c x : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    c * x ≤ |x| := by
  calc
    c * x ≤ |c * x| := le_abs_self _
    _ = c * |x| := by rw [abs_mul, abs_of_nonneg hc0]
    _ ≤ 1 * |x| := mul_le_mul_of_nonneg_right hc1 (abs_nonneg x)
    _ = |x| := one_mul _

/-- The full raw cutoff-pair expression is bounded above by the original
absolute pair expression only where both profile values are below ε, and by
zero elsewhere. The test weights p and q need only be nonnegative. -/
theorem kato_cutoff_pair_upper_bound
    (ε a b p q : ℝ) (hε : 0 < ε)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    let χ : ℝ → ℝ := fun t => 1 - min (t / ε) 1
    (a - b) * (p * χ a - q * χ b) ≤
      if a < ε ∧ b < ε then |(a - b) * (p - q)| else 0 := by
  dsimp only
  let χ : ℝ → ℝ := fun t => 1 - min (t / ε) 1
  change (a - b) * (p * χ a - q * χ b) ≤
    if a < ε ∧ b < ε then |(a - b) * (p - q)| else 0
  have hχnonneg (t : ℝ) : 0 ≤ χ t := sub_nonneg.mpr (min_le_right _ _)
  have hχle (t : ℝ) (ht : 0 ≤ t) : χ t ≤ 1 :=
    sub_le_self 1 (le_min (div_nonneg ht hε.le) zero_le_one)
  have hχzero (t : ℝ) (ht : ε ≤ t) : χ t = 0 := by
    dsimp only [χ]
    rw [min_eq_right ((one_le_div hε).2 ht), sub_self]
  have hχanti {t u : ℝ} (htu : t ≤ u) : χ u ≤ χ t :=
    sub_le_sub_left (min_le_min (div_le_div_of_nonneg_right htu hε.le) le_rfl) 1
  by_cases haε : a < ε
  · by_cases hbε : b < ε
    · rw [ite_eq_left ⟨haε, hbε⟩]
      rcases le_total a b with hab | hba
      · have hgood : (a - b) * (p * (χ a - χ b)) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hab)
            (mul_nonneg hp (sub_nonneg.mpr (hχanti hab)))
        calc
          (a - b) * (p * χ a - q * χ b) =
              χ b * ((a - b) * (p - q)) + (a - b) * (p * (χ a - χ b)) := by ring
          _ ≤ χ b * ((a - b) * (p - q)) + 0 := add_le_add le_rfl hgood
          _ = χ b * ((a - b) * (p - q)) := add_zero _
          _ ≤ |(a - b) * (p - q)| :=
            katoCutoffCoeff_mul_le_abs _ _ (hχnonneg b) (hχle b hb)
      · have hgood : (a - b) * (q * (χ a - χ b)) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hba)
            (mul_nonpos_of_nonneg_of_nonpos hq (sub_nonpos.mpr (hχanti hba)))
        calc
          (a - b) * (p * χ a - q * χ b) =
              χ a * ((a - b) * (p - q)) + (a - b) * (q * (χ a - χ b)) := by ring
          _ ≤ χ a * ((a - b) * (p - q)) + 0 := add_le_add le_rfl hgood
          _ = χ a * ((a - b) * (p - q)) := add_zero _
          _ ≤ |(a - b) * (p - q)| :=
            katoCutoffCoeff_mul_le_abs _ _ (hχnonneg a) (hχle a ha)
    · rw [ite_eq_right (fun h : a < ε ∧ b < ε => hbε h.2), hχzero b (le_of_not_gt hbε), mul_zero,
      sub_zero]
      exact mul_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr (haε.le.trans (le_of_not_gt hbε))) (mul_nonneg hp (hχnonneg a))
  · by_cases hbε : b < ε
    · rw [ite_eq_right (fun h : a < ε ∧ b < ε => haε h.1), hχzero a (le_of_not_gt haε), mul_zero,
      zero_sub]
      exact mul_nonpos_of_nonneg_of_nonpos
        (sub_nonneg.mpr (hbε.le.trans (le_of_not_gt haε)))
        (neg_nonpos.mpr (mul_nonneg hq (hχnonneg b)))
    · simp only [ite_eq_right (fun h : a < ε ∧ b < ε => haε h.1), hχzero a (le_of_not_gt haε),
        hχzero b (le_of_not_gt hbε), mul_zero, sub_self, le_refl]

/-- The residual small-pair bound tends to zero. In fact, if a≠b, it is
eventually zero; if a=b, its coefficient is identically zero. No positivity
of the sequence or sign restriction on p,q is needed for this limit. -/
theorem tendsto_kato_small_pair_bound_zero
    (a b p q : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ε : ℕ → ℝ) (hε : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun n => |(a - b) * (p - q)| *
      (if a < ε n ∧ b < ε n then (1 : ℝ) else 0)) atTop (𝓝 0) := by
  by_cases hab : a = b
  · subst b
    simpa only [sub_self, zero_mul, abs_zero] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
  · have hpos : 0 < a ∨ 0 < b := by
      by_cases hap : 0 < a
      · exact Or.inl hap
      · have ha0 : a = 0 := le_antisymm (le_of_not_gt hap) ha
        have hb0 : b ≠ 0 := fun h => hab (ha0.trans h.symm)
        exact Or.inr (lt_of_le_of_ne hb (Ne.symm hb0))
    have hzero : (fun n => |(a - b) * (p - q)| *
        (if a < ε n ∧ b < ε n then (1 : ℝ) else 0)) =ᶠ[atTop] (fun _ => 0) := by
      rcases hpos with hap | hbp
      · filter_upwards [hε.eventually_lt_const hap] with n hn
        have hnot : ¬(a < ε n ∧ b < ε n) := fun h => (not_lt_of_ge hn.le) h.1
        simp only [ite_eq_right hnot, mul_zero]
      · filter_upwards [hε.eventually_lt_const hbp] with n hn
        have hnot : ¬(a < ε n ∧ b < ε n) := fun h => (not_lt_of_ge hn.le) h.2
        simp only [ite_eq_right hnot, mul_zero]
    exact (tendsto_congr' hzero).2 tendsto_const_nhds

end MathLeanDirichletHeatKernelBounds.Internal
