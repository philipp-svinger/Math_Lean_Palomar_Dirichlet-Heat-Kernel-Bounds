/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.StationaryMassTailExcess
public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.StationaryAffineMassTail

/-! The volume factor for the ordinary stationary mass-tail excess. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open MeasureTheory Metric Set

/-- Both terms of the mass-tail excess have the same affine Jacobian. -/
theorem stationaryMassTail_comp_spatialAffine
    {d : ℕ} (hd : 0 < d) {s : ℝ} (hs : 0 < s) (v : Space d → ℝ) (hv : AEMeasurable v volume)
    (x₀ : Space d) (R : ℝ) (hR : 0 < R) (O : Space d ≃ₗᵢ[ℝ] Space d) (r : ℝ) (hr : 0 < r) :
    stationaryMassTail s (fun x => v (spatialAffine x₀ R hR O x)) 0 r =
      (R ^ d)⁻¹ * stationaryMassTail s v x₀ (R * r) := by
  obtain ⟨hMass, hTail⟩ := stationary_mass_tail_comp_spatialAffine hd hs v hv x₀ R hR O r hr
  dsimp only [stationaryMassTail]
  rw [hMass, hTail, mul_add, mul_pow]
  have hV : (R ^ d)⁻¹ * (R ^ d * r ^ d *
      (tail s (R * r) x₀ (fun z : SpaceTime d => v z.2) 0).toReal) =
      r ^ d * (tail s (R * r) x₀ (fun z : SpaceTime d => v z.2) 0).toReal := by
    rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ (pow_pos hR d).ne', one_mul]
  rw [hV]

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic
