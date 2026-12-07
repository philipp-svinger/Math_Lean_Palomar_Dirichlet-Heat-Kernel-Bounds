/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.MeasureBasics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Tactic.Linarith

/-! Comparing limiting constants through intersecting backward cylinders. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open Filter MeasureTheory Metric Set
open scoped Topology

private theorem exists_geometric_radius_bracket {r R a : ℝ}
    (hr : 0 < r) (hr₁ : r < 1) (ha : 0 < a) (haR : a < R) :
    ∃ n : ℕ, R * r ^ (n + 1) ≤ a ∧ a < R * r ^ n := by
  have hT : Tendsto (fun n : ℕ => R * r ^ n) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one hr.le hr₁)
  have hex : ∃ n : ℕ, R * r ^ n ≤ a :=
    ((hT.eventually (Iio_mem_nhds ha)).mono fun _ h => h.le).exists
  have hpos : Nat.find hex ≠ 0 := by
    intro h
    have hbound := Nat.find_spec hex
    rw [h, pow_zero, mul_one] at hbound
    exact (not_le_of_gt haR) hbound
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hpos
  have hSpec := Nat.find_spec hex
  have hn' : Nat.find hex = n + 1 := hn
  rw [hn'] at hSpec
  refine ⟨n, hSpec, ?_⟩
  exact lt_of_not_ge (Nat.find_min hex (by rw [hn]; exact Nat.lt_succ_self _))

/-- Two constants approximating the same function on overlapping
backward cylinders with the same radius have close values. -/
theorem abs_sub_le_of_parabolic_cylinder_overlap
    {d : ℕ} {s R A : ℝ} (hs : 0 < s) (hR : 0 < R)
    (u : SpaceTime d → ℝ) (z w : SpaceTime d) (a b : ℝ)
    (hx : ‖z.2 - w.2‖ < R) (ht : |z.1 - w.1| ^ (2 * s)⁻¹ < R)
    (ha : ∀ᵐ p ∂(volume : Measure (SpaceTime d)).restrict
      (Ioo (z.1 - R ^ (2 * s)) z.1 ×ˢ ball z.2 (2 * R)), |u p - a| ≤ A)
    (hb : ∀ᵐ p ∂(volume : Measure (SpaceTime d)).restrict
      (Ioo (w.1 - R ^ (2 * s)) w.1 ×ˢ ball w.2 (2 * R)), |u p - b| ≤ A) :
    |a - b| ≤ 2 * A := by
  have hs' : 0 < 2 * s := by positivity
  have htime : |z.1 - w.1| < R ^ (2 * s) := by
    have h := Real.rpow_lt_rpow (Real.rpow_nonneg (abs_nonneg (z.1 - w.1)) _) ht hs'
    rwa [← Real.rpow_mul (abs_nonneg _), inv_mul_cancel₀ hs'.ne', Real.rpow_one] at h
  let B := R ^ (2 * s)
  have hB : 0 < B := Real.rpow_pos_of_pos hR _
  let Qz := Ioo (z.1 - B) z.1 ×ˢ ball z.2 (2 * R)
  let Qw := Ioo (w.1 - B) w.1 ×ˢ ball w.2 (2 * R)
  let t := (max (z.1 - B) (w.1 - B) + min z.1 w.1) / 2
  have hcross := abs_lt.mp htime
  have htGap : max (z.1 - B) (w.1 - B) < min z.1 w.1 := by
    apply max_lt <;> apply lt_min
    · linarith only [hB]
    · linarith only [hcross.2]
    · linarith only [hcross.1]
    · linarith only [hB]
  have hLow : max (z.1 - B) (w.1 - B) < t := by dsimp only [t]; linarith only [htGap]
  have hHigh : t < min z.1 w.1 := by dsimp only [t]; linarith only [htGap]
  have hPoint : (t, z.2) ∈ Qz ∩ Qw := by
    refine ⟨⟨⟨(le_max_left _ _).trans_lt hLow, hHigh.trans_le (min_le_left _ _)⟩,
      mem_ball_self (by positivity)⟩,
      ⟨⟨(le_max_right _ _).trans_lt hLow, hHigh.trans_le (min_le_right _ _)⟩, ?_⟩⟩
    exact mem_ball.mpr (by rw [dist_eq_norm]; linarith only [hx, hR])
  have hOpen : IsOpen (Qz ∩ Qw) :=
    (isOpen_Ioo.prod isOpen_ball).inter (isOpen_Ioo.prod isOpen_ball)
  have hNeBot : (ae ((volume : Measure (SpaceTime d)).restrict (Qz ∩ Qw))).NeBot :=
    ae_restrict_neBot.mpr (hOpen.measure_pos volume ⟨_, hPoint⟩).ne'
  obtain ⟨p, hap, hbp⟩ :=
    ((ae_restrict_of_ae_restrict_of_subset inter_subset_left ha).and
      (ae_restrict_of_ae_restrict_of_subset inter_subset_right hb)).exists
  calc
    |a - b| ≤ |a - u p| + |u p - b| := abs_sub_le _ _ _
    _ ≤ 2 * A := by rw [abs_sub_comm a (u p)]; linarith only [hap, hbp]

/-- Backward-cylinder oscillation decay at all centers bounds the
differences of the limiting constants by the parabolic Hölder modulus. -/
theorem parabolic_pair_bound_of_geometric_oscillation
    {d : ℕ} {s α r R A : ℝ} (hs : 0 < s) (hα : 0 < α)
    (hr : 0 < r) (hr₁ : r < 1) (hR : 0 < R) (hA : 0 ≤ A)
    (S : Set (SpaceTime d)) (u c : SpaceTime d → ℝ)
    (hc : ∀ z ∈ S, |c z| ≤ A)
    (hOsc : ∀ z ∈ S, ∀ n : ℕ,
      let Rn := R * r ^ n
      ∀ᵐ p ∂(volume : Measure (SpaceTime d)).restrict
        (Ioo (z.1 - Rn ^ (2 * s)) z.1 ×ˢ ball z.2 (2 * Rn)),
        |u p - c z| ≤ A * (r ^ α) ^ n) :
    ∀ z ∈ S, ∀ w ∈ S,
      |c z - c w| ≤ (2 * A / r ^ α) *
        (max ‖z.2 - w.2‖ (|z.1 - w.1| ^ (2 * s)⁻¹) / R) ^ α := by
  intro z hz w hw
  let g := max ‖z.2 - w.2‖ (|z.1 - w.1| ^ (2 * s)⁻¹)
  have hqx : ‖z.2 - w.2‖ ≤ g := le_max_left _ _
  have hqt : |z.1 - w.1| ^ (2 * s)⁻¹ ≤ g := le_max_right _ _
  have hg : 0 ≤ g := (norm_nonneg _).trans hqx
  have hrα : 0 < r ^ α := Real.rpow_pos_of_pos hr _
  have hrα₁ : r ^ α ≤ 1 := Real.rpow_le_one hr.le hr₁.le hα.le
  by_cases hzw : z = w
  · subst w
    rw [sub_self, abs_zero]
    exact mul_nonneg (div_nonneg (by positivity) hrα.le)
      (Real.rpow_nonneg (div_nonneg hg hR.le) _)
  have hgpos : 0 < g := by
    by_contra! h
    apply hzw
    apply Prod.ext
    · by_contra hne
      have hpos : 0 < |z.1 - w.1| := abs_pos.mpr (sub_ne_zero.mpr hne)
      exact (not_lt_of_ge (hqt.trans h)) (Real.rpow_pos_of_pos hpos _)
    · exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (hqx.trans h) (norm_nonneg _)))
  by_cases hFar : R ≤ g
  · have hPower : 1 ≤ (g / R) ^ α :=
      Real.one_le_rpow ((le_div_iff₀ hR).mpr (by simpa only [one_mul] using hFar)) hα.le
    calc
      |c z - c w| ≤ |c z| + |c w| := abs_sub _ _
      _ ≤ 2 * A := by linarith only [hc z hz, hc w hw]
      _ ≤ 2 * A / r ^ α := (le_div_iff₀ hrα).mpr
        (mul_le_of_le_one_right (by positivity) hrα₁)
      _ ≤ _ := le_mul_of_one_le_right (by positivity) hPower
  have hNear : g < R := lt_of_not_ge hFar
  obtain ⟨n, hUpper, hLower⟩ := exists_geometric_radius_bracket hr hr₁ hgpos hNear
  have hRadius : 0 < R * r ^ n := mul_pos hR (pow_pos hr _)
  have hPair := abs_sub_le_of_parabolic_cylinder_overlap hs hRadius u z w (c z) (c w)
    (hqx.trans_lt hLower) (hqt.trans_lt hLower) (hOsc z hz n) (hOsc w hw n)
  have hBase : r ^ (n + 1) ≤ g / R := by
    apply (le_div_iff₀ hR).mpr
    simpa only [mul_comm R] using hUpper
  have hPower (j : ℕ) : (r ^ j) ^ α = (r ^ α) ^ j := by
    rw [← Real.rpow_natCast r j, ← Real.rpow_mul hr.le, mul_comm (j : ℝ) α,
      Real.rpow_mul hr.le, Real.rpow_natCast]
  have hWeight : (r ^ α) ^ n * r ^ α ≤ (g / R) ^ α := by
    rw [← pow_succ, ← hPower]
    exact Real.rpow_le_rpow (pow_nonneg hr.le _) hBase hα.le
  refine hPair.trans ?_
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ hrα).mpr
  calc
    _ = (2 * A) * ((r ^ α) ^ n * r ^ α) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hWeight (by positivity)

end MathLeanDirichletHeatKernelBounds.Internal
