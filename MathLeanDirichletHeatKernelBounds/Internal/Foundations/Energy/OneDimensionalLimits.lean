/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.EnergyCompactness
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.EnergyLowerOrder

/-! Limits in one-dimensional fractional Sobolev spaces. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.OneDimensionalLimits

open MeasureTheory Set Filter
open scoped ENNReal Topology

/-- The zero exterior condition passes to the strong limit. The limit has every finite Lᵖ bound,
including at `s = 1/2`. -/
theorem strong_limit_finiteLp (s p : ℝ) (hs : (1 / 2 : ℝ) ≤ s)
    (hs1 : s < 1) (hp : 2 ≤ p) :
    ∃ A : ℝ, 0 < A ∧ ∀ (D : Set (Space 1)) (u : ℕ → HsZero 1 s D)
      (v : Lp ℝ 2 (volume : Measure (Space 1))) (C : ℝ),
      Tendsto (fun n => Hs.toL2 s (u n : Hs 1 s)) atTop (𝓝 v) →
      (∀ n, ‖u n‖ ≤ C) →
      ∃ w : HsZero 1 s D,
        Hs.toL2 s (w : Hs 1 s) = v ∧
        fractionalEnergy s univ univ (v : Space 1 → ℝ) ≤ ENNReal.ofReal (C ^ 2) ∧
        MemLp (v : Space 1 → ℝ) (ENNReal.ofReal p) volume ∧
        (eLpNorm (v : Space 1 → ℝ) (ENNReal.ofReal p) volume).toReal ^ 2 ≤
          A * ((fractionalEnergy s univ univ (v : Space 1 → ℝ)).toReal +
            ∫ x : Space 1, (v x) ^ 2) := by
  obtain ⟨A, hA, hLp⟩ := oneDim_finiteLp_ge_two_bound s p hs hs1 hp
  refine ⟨A, hA, ?_⟩
  intro D u v C hconv hb
  obtain ⟨w, hw, hE⟩ := HsZero.of_L2_limit_of_norm_bound s D u v C hconv hb
  have hv : MemHs s (v : Space 1 → ℝ) := by
    rw [← hw]
    exact Hs.memHs_rep s (w : Hs 1 s)
  exact ⟨w, hw, hE, hLp _ hv⟩

end MathLeanDirichletHeatKernelBounds.Internal.OneDimensionalLimits
