/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Interior.FiniteCylinderCoverTimeBuffer
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! Quantitative geometry for the covering step in local boundedness.
For radii between one half and one, the time buffer has a linear lower bound.
A fixed power of the radius gap then gives an admissible covering radius.
These statements contain no assumptions on a solution or its norms. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open Set

/-- The parabolic time margin controls the radius gap uniformly away from zero. -/
theorem mul_radius_gap_le_time_margin {s θ τ : ℝ} (hs : 0 < s) (hs1 : s < 1)
    (hθ : (1 : ℝ) / 2 ≤ θ) (hθτ : θ < τ) (hτ : τ ≤ 1) :
    s * (τ - θ) ≤ τ ^ (2 * s) - θ ^ (2 * s) := by
  have hθpos : 0 < θ := lt_of_lt_of_le (by norm_num) hθ
  have hcont : ContinuousOn (fun x : ℝ => x ^ (2 * s)) (Icc θ τ) :=
    continuousOn_id.rpow_const (fun x hx => Or.inl (ne_of_gt (hθpos.trans_le hx.1)))
  have hderiv : ∀ x ∈ Ioo θ τ,
      HasDerivAt (fun y : ℝ => y ^ (2 * s)) (2 * s * x ^ (2 * s - 1)) x := by
    intro x hx
    exact Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt (hθpos.trans hx.1)))
  obtain ⟨x, hx, heq⟩ := exists_hasDerivAt_eq_slope
    (fun y : ℝ => y ^ (2 * s)) (fun y : ℝ => 2 * s * y ^ (2 * s - 1))
    hθτ hcont hderiv
  have hxpos : 0 < x := hθpos.trans hx.1
  have hxone : x ≤ 1 := hx.2.le.trans hτ
  have hpow : x ≤ x ^ (2 * s - 1) := by
    simpa only [Real.rpow_one] using
      (Real.rpow_le_rpow_of_exponent_ge hxpos hxone (by linarith : 2 * s - 1 ≤ 1))
  have hhalf : (1 : ℝ) / 2 ≤ x ^ (2 * s - 1) := hθ.trans (hx.1.le.trans hpow)
  have hbound : s ≤ 2 * s * x ^ (2 * s - 1) := by
    have := mul_le_mul_of_nonneg_left hhalf (by positivity : 0 ≤ 2 * s)
    linarith only [this]
  rw [heq] at hbound
  exact (le_div_iff₀ (sub_pos.mpr hθτ)).mp hbound

/-- A fixed power of the buffered radius gap gives an admissible covering radius, with a
coefficient depending only on `s`. -/
theorem gap_controlled_time_buffer_radius_exists {s : ℝ} (hs : 0 < s) (hs1 : s < 1) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 / 2 ∧
      ∀ θ τ : ℝ, 1 / 2 ≤ θ → θ < τ → τ ≤ 1 →
        let R := c * (τ - θ) ^ (1 + 1 / (2 * s))
        0 < R ∧ R < 1 - θ ∧ R ^ (2 * s) < τ ^ (2 * s) - θ ^ (2 * s) := by
  let c : ℝ := min (1 / 2) ((s / 2) ^ (1 / (2 * s)))
  have hc : 0 < c := lt_min (by norm_num) (Real.rpow_pos_of_pos (by positivity) _)
  have hcle : c ≤ 1 / 2 := min_le_left _ _
  have hsne : 2 * s ≠ 0 := ne_of_gt (by positivity)
  have hcpow : c ^ (2 * s) ≤ s / 2 := by
    calc
      c ^ (2 * s) ≤ ((s / 2) ^ (1 / (2 * s))) ^ (2 * s) :=
        Real.rpow_le_rpow hc.le (min_le_right _ _) (by positivity)
      _ = s / 2 := by
        rw [one_div, Real.rpow_inv_rpow (by positivity) hsne]
  refine ⟨c, hc, hcle, ?_⟩
  intro θ τ hθ hθτ hτ
  dsimp only
  let δ : ℝ := τ - θ
  have hδ : 0 < δ := sub_pos.mpr hθτ
  have hδone : δ ≤ 1 := by dsimp [δ]; linarith only [hθ, hτ]
  have hexp : 1 ≤ 1 + 1 / (2 * s) :=
    le_add_of_nonneg_right (one_div_nonneg.mpr (by positivity))
  have hδpow : δ ^ (1 + 1 / (2 * s)) ≤ δ := by
    simpa only [Real.rpow_one] using
      (Real.rpow_le_rpow_of_exponent_ge hδ hδone hexp)
  have hR : 0 < c * δ ^ (1 + 1 / (2 * s)) :=
    mul_pos hc (Real.rpow_pos_of_pos hδ _)
  have hRle : c * δ ^ (1 + 1 / (2 * s)) ≤ δ / 2 := by
    calc
      c * δ ^ (1 + 1 / (2 * s)) ≤ (1 / 2) * δ :=
        mul_le_mul hcle hδpow (Real.rpow_nonneg hδ.le _) (by norm_num)
      _ = δ / 2 := by ring
  have hRspace : c * δ ^ (1 + 1 / (2 * s)) < 1 - θ := by
    have hδle : δ ≤ 1 - θ := by dsimp [δ]; linarith only [hτ]
    exact (hRle.trans_lt (half_lt_self hδ)).trans_le hδle
  have hmul : (1 + 1 / (2 * s)) * (2 * s) = 2 * s + 1 := by
    field_simp
  have hδpowtime : (δ ^ (1 + 1 / (2 * s))) ^ (2 * s) ≤ δ := by
    rw [← Real.rpow_mul hδ.le, hmul]
    simpa only [Real.rpow_one] using
      (Real.rpow_le_rpow_of_exponent_ge hδ hδone (by linarith : 1 ≤ 2 * s + 1))
  have hRtime : (c * δ ^ (1 + 1 / (2 * s))) ^ (2 * s) <
      τ ^ (2 * s) - θ ^ (2 * s) := by
    calc
      (c * δ ^ (1 + 1 / (2 * s))) ^ (2 * s) =
          c ^ (2 * s) * (δ ^ (1 + 1 / (2 * s))) ^ (2 * s) :=
        Real.mul_rpow hc.le (Real.rpow_nonneg hδ.le _)
      _ ≤ (s / 2) * δ := mul_le_mul hcpow hδpowtime
        (Real.rpow_nonneg (Real.rpow_nonneg hδ.le _) _) (by positivity)
      _ < s * δ := mul_lt_mul_of_pos_right (half_lt_self hs) hδ
      _ ≤ τ ^ (2 * s) - θ ^ (2 * s) :=
        mul_radius_gap_le_time_margin hs hs1 hθ hθτ hτ
  exact ⟨hR, hRspace, hRtime⟩

/-- Finite cylinder covers can use a radius with explicit power dependence on
its buffer. The coefficient precedes the two radii and every solution datum. -/
theorem finite_cylinder_cover_gap_radius {d : ℕ} {s : ℝ} (hs : 0 < s) (hs1 : s < 1)
    (a : ℝ) (ha : 0 < a) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 / 2 ∧
      ∀ θ τ : ℝ, 1 / 2 ≤ θ → θ < τ → τ ≤ 1 →
        let R := c * (τ - θ) ^ (1 + 1 / (2 * s))
        0 < R ∧ ∃ C : Finset (ℝ × Space d),
          (∀ z ∈ C, backwardInterval s z.1 R ⊆ Ioo (-(τ ^ (2 * s))) 0) ∧
          (∀ z ∈ C, Metric.ball z.2 R ⊆ Metric.ball (0 : Space d) 1) ∧
          centeredCylinder s (Set.univ : Set (Space d)) 0 0 θ ⊆
            ⋃ z ∈ C, centeredCylinder s (Set.univ : Set (Space d)) z.1 z.2 (R * a) := by
  obtain ⟨c, hc, hc2, hcr⟩ := gap_controlled_time_buffer_radius_exists hs hs1
  refine ⟨c, hc, hc2, ?_⟩
  intro θ τ hθ hθτ hτ
  obtain ⟨hR, hRspace, hRtime⟩ := hcr θ τ hθ hθτ hτ
  refine ⟨hR, ?_⟩
  exact finite_cylinder_cover_of_time_buffer_radius s θ τ a ha hs
    (lt_of_lt_of_le (by norm_num) hθ) (hθτ.trans_le hτ) hθτ
    (c * (τ - θ) ^ (1 + 1 / (2 * s))) hR hRspace hRtime

end MathLeanDirichletHeatKernelBounds.Internal.Interior
