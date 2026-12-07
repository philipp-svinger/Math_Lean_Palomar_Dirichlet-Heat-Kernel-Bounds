/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.EnergyCompactness

/-! Reusable mathematical consequences and concrete adapters. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.EnergyCompactness

open MeasureTheory MeasureTheory.Measure Filter
open scoped Topology
open scoped InnerProductSpace
open MathLeanDirichletHeatKernelBounds.Internal

attribute [local instance] Measure.Subtype.measureSpace

/-- A strongly convergent zero-exterior sequence has one subsequence and one limit for
its a.e. convergence, exterior trace, and Fatou energy bound. -/
theorem strong_L2_zeroExterior_limit {d : ℕ} (s : ℝ)
    (D : Set (Space d)) (u : ℕ → HsZero d s D)
    (v : Lp ℝ 2 (volume : Measure (Space d)))
    (hu : Tendsto (fun n => Hs.toL2 s (u n : Hs d s)) atTop (𝓝 v)) :
    ∃ k : ℕ → ℕ, StrictMono k ∧
      Tendsto (fun n => Hs.toL2 s (u (k n) : Hs d s)) atTop (𝓝 v) ∧
      (∀ᵐ x ∂(volume : Measure (Space d)),
        Tendsto (fun n => (Hs.toL2 s (u (k n) : Hs d s) : Space d → ℝ) x)
          atTop (𝓝 ((v : Space d → ℝ) x))) ∧
      ((v : Space d → ℝ) =ᵐ[(volume : Measure (Space d)).restrict Dᶜ] 0) ∧
      fractionalEnergy s Set.univ Set.univ (v : Space d → ℝ) ≤
        liminf (fun n => fractionalEnergy s Set.univ Set.univ
          (Hs.toL2 s (u (k n) : Hs d s) : Space d → ℝ)) atTop := by
  obtain ⟨k, hk, hstrong, hae⟩ := L2_exists_ae_subsequence
    (fun n => Hs.toL2 s (u n : Hs d s)) v hu
  refine ⟨k, hk, hstrong, hae,
    HsZero.exterior_ae_zero_of_L2_limit s D u v hu, ?_⟩
  apply fractionalEnergy_liminf_le_of_ae s
    (fun n => (Hs.toL2 s (u (k n) : Hs d s) : Space d → ℝ))
    (v : Space d → ℝ) ?_ hae
  intro n
  exact (Lp.aestronglyMeasurable
    (Hs.toL2 s (u (k n) : Hs d s))).aemeasurable

end MathLeanDirichletHeatKernelBounds.Internal.EnergyCompactness
