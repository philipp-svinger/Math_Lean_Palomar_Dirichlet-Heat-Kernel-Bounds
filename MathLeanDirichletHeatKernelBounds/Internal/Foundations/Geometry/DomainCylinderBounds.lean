/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.CylinderAverages

/-! Reusable mathematical consequences and concrete adapters. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.CylinderAverages

open Set Metric MeasureTheory
open scoped NNReal ENNReal

variable {d : ℕ} {D : Set (Space d)}

/-- An actual nearest-boundary chart supplies the lower density for the
 geometric-to-all-radius theorem; density is not assumed as a conclusion. -/
theorem chart_geometric_to_all_radii
    {Ω : Set (Space d)} {z : Space d} (chart : LipschitzGraphChart Ω z)
    (K : ℝ≥0) (hK : LipschitzOnWith K chart.graph (ball 0 chart.radius))
    (hd : 0 < d) (x : Space d) (hx : x ∈ closure Ω)
    (hnearest : boundaryDistance Ω x = dist x z)
    {s θ R M β : ℝ} (hs : 0 < s) (hθ : 0 < θ) (hθ1 : θ < 1)
    (hR : 0 < R) (hRc : R / 2 ≤ chart.radius) (hM : 0 ≤ M) (hβ : 0 ≤ β)
    (t : ℝ) (u : SpaceTime d → ℝ)
    (hu : IntegrableOn u (centeredCylinder s Ω t x R) volume)
    (hosc : ∀ n : ℕ,
      (∫ w in centeredCylinder s Ω t x (θ ^ n * R),
        |u w - cylinderAverage s Ω t x (θ ^ n * R) u| ∂volume) ≤
          M * (θ ^ n * R) ^ (d + 2 * s + β)) :
    let c := (volume : Measure (Space d)).real (ball 0 1) / (32 * (2 + (K : ℝ))) ^ d
    ∀ r, 0 < r → r ≤ R →
      cylinderMeanOscillation s Ω t x r u ≤
        (2 * M / (c * θ ^ (d + 2 * s + β))) * r ^ β := by
  apply cylinderMeanOscillation_geometric_bound hd hs hθ hθ1 hR
    (cylinder_density_constant_pos _ (by positivity)) hM hβ Ω t x u hu
  · intro ρ hρ hρR
    exact (chart.centeredCylinder_volume_real_bounds K hK hd x hx hnearest
      s t ρ hρ (by linarith)).1
  · exact hosc

/-- Public domain data supply positive homogeneous volume constants before
 any order, time, radius or time window is chosen. Actual time margins ensure
 the cylinders lie in that window. This includes every closure center. -/
theorem public_domain_buffered_volume
    {α : ℝ} {Ω : Set (Space d)} (hΩ : IsC1AlphaDomain α Ω)
    (hne : Ωᶜ.Nonempty) (hd : 0 < d) (x : Space d) (hx : x ∈ closure Ω) :
    ∃ c C R₀ : ℝ, 0 < c ∧ 0 < C ∧ 0 < R₀ ∧
      ∀ s t a b r : ℝ, 0 < r → r ≤ R₀ →
        a ≤ t - r ^ (2 * s) → t ≤ b →
        (centeredCylinder s Ω t x r ⊆ Ioo a b ×ˢ Ω) ∧
        c * r ^ (d + 2 * s) ≤
          (volume : Measure (SpaceTime d)).real (centeredCylinder s Ω t x r) ∧
        (volume : Measure (SpaceTime d)).real (centeredCylinder s Ω t x r) ≤
          C * r ^ (d + 2 * s) := by
  have hnearest : ∃ z ∈ frontier Ω, boundaryDistance Ω x = dist x z := by
    rcases (closure_eq_self_union_frontier Ω ▸ hx) with hxΩ | hxfront
    · exact exists_nearest_frontier hxΩ hne
    · exact ⟨x, hxfront, by rw [boundaryDistance_zero_of_frontier hxfront, dist_self]⟩
  obtain ⟨z, hz, hdist⟩ := hnearest
  obtain ⟨chart⟩ := IsC1AlphaDomain.exists_graphChart hΩ z hz
  obtain ⟨K, hK⟩ := chart.graph_lipschitz
  refine ⟨(volume : Measure (Space d)).real (ball 0 1) / (32 * (2 + (K : ℝ))) ^ d,
    (volume : Measure (Space d)).real (ball 0 1), chart.radius,
    cylinder_density_constant_pos _ (by positivity), ?_, chart.radius_pos, ?_⟩
  · simpa using (cylinder_density_constant_pos (d := d) 1 (by norm_num))
  · intro s t a b r hr hrR ha hb
    refine ⟨?_, chart.centeredCylinder_volume_real_bounds K hK hd x hx hdist
      s t r hr (by linarith)⟩
    intro w hw
    exact ⟨⟨lt_of_le_of_lt ha hw.1.1, lt_of_lt_of_le hw.1.2 hb⟩, hw.2.1⟩

end MathLeanDirichletHeatKernelBounds.Internal.CylinderAverages
