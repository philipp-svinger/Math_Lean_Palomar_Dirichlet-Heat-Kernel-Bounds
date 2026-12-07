/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.CylinderAverages

/-! Cylinder density on the full bounded radius range of the excess estimate. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open MeasureTheory Metric Set
open scoped ENNReal

/-- The checked local domain density extends over the bounded physical
radius range by monotonicity, with the same homogeneous volume power. -/
theorem bounded_patch_cylinder_real_volume_lower_exists
    {d : ℕ} (hd : 0 < d) {α s : ℝ} {Ω : Set (Space d)}
    (hΩ : IsC1AlphaDomain α Ω) (hα : 0 < α) (hΩc : Ωᶜ.Nonempty) (hs : 0 < s)
    (x₀ : Space d) (L R₀ : ℝ) (hL : 0 < L) (hR₀ : 0 < R₀) :
    ∃ C : ℝ, 0 < C ∧
      ∀ x ∈ closure Ω, x ∈ ball x₀ L →
        ∀ t r : ℝ, 0 < r → r ≤ R₀ →
          C * r ^ ((d : ℝ) + 2 * s) ≤
            (volume : Measure (SpaceTime d)).real (centeredCylinder s Ω t x r) := by
  obtain ⟨K, δ, hδ, hDensity⟩ := IsC1AlphaDomain.local_uniform_closure_cylinder_volume_lower
    hΩ hα hΩc hd x₀ L hL
  let a := min δ R₀
  let p := (d : ℝ) + 2 * s
  let k := 64 * (2 + (K : ℝ))
  let V := (volume : Measure (Space d)).real (ball 0 1)
  let B := V / k ^ d
  let C := B * (a / R₀) ^ p
  have ha : 0 < a := lt_min hδ hR₀
  have haR : a ≤ R₀ := min_le_right _ _
  have hk : 0 < k := by dsimp only [k]; positivity
  have hB : 0 < B := div_pos (unit_ball_volume_real_pos hd) (pow_pos hk _)
  have hp : 0 ≤ p := by dsimp only [p]; positivity
  have hC : 0 < C := mul_pos hB (Real.rpow_pos_of_pos (div_pos ha hR₀) _)
  have hSmall (x : Space d) (hx : x ∈ closure Ω) (hxL : x ∈ ball x₀ L)
      (t r : ℝ) (hr : 0 < r) (hra : r ≤ a) :
      B * r ^ p ≤ (volume : Measure (SpaceTime d)).real (centeredCylinder s Ω t x r) := by
    have hrδ : r / 2 ≤ δ := (half_le_self hr.le).trans (hra.trans (min_le_left _ _))
    have hh := ENNReal.toReal_mono (centeredCylinder_volume_ne_top hd s t r x hr Ω)
      (hDensity x hx hxL s t r hr hrδ)
    rw [cylinder_density_factorization s t r k hr hk] at hh
    exact hh
  have hCB : C ≤ B := mul_le_of_le_one_right hB.le
    (Real.rpow_le_one (div_nonneg ha.le hR₀.le) ((div_le_one hR₀).mpr haR) hp)
  refine ⟨C, hC, ?_⟩
  intro x hx hxL t r hr hrR
  by_cases h : r ≤ a
  · exact (mul_le_mul_of_nonneg_right hCB (Real.rpow_nonneg hr.le p)).trans
      (hSmall x hx hxL t r hr h)
  · have ha_r : a ≤ r := (lt_of_not_ge h).le
    have he : C * R₀ ^ p = B * a ^ p := by
      dsimp only [C]
      rw [Real.div_rpow ha.le hR₀.le, mul_assoc, div_mul_cancel₀ _ (Real.rpow_pos_of_pos hR₀ p).ne']
    calc
      C * r ^ p ≤ C * R₀ ^ p :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hr.le hrR hp) hC.le
      _ = B * a ^ p := he
      _ ≤ (volume : Measure (SpaceTime d)).real (centeredCylinder s Ω t x a) :=
        hSmall x hx hxL t a ha le_rfl
      _ ≤ _ := ENNReal.toReal_mono (centeredCylinder_volume_ne_top hd s t r x hr Ω)
        (measure_mono (centeredCylinder_mono hs ha ha_r))

end MathLeanDirichletHeatKernelBounds.Internal

end
