/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.IntersectionDensity
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.LocalDefiningGraph

/-! Uniform exterior density of the auxiliary barrier set from local regularity. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open Metric Set MeasureTheory
open scoped NNReal

/-- A bounded open set with regular local defining functions has one
exterior-density constant valid at every frontier point and every scale. -/
theorem exteriorMeasureDensityAllScales_of_local_defining_functions
    {d : ℕ} (hd : 0 < d) (D : Set (Space d)) (hD : IsOpen D)
    (hDb : Bornology.IsBounded D)
    (hDef : ∀ z ∈ frontier D, ∃ R > 0, ∃ φ : Space d → ℝ,
      ContDiffOn ℝ 1 φ (ball z R) ∧ φ z = 0 ∧ fderiv ℝ φ z ≠ 0 ∧
        ∀ y ∈ ball z R, y ∈ D ↔ φ y < 0) :
    ∃ c, ExteriorMeasureDensityAllScales D c := by
  classical
  let Z := frontier D
  have hGraph (z : Z) : ∃ (c : LipschitzGraphChart D z.val) (L : ℝ≥0),
      LipschitzOnWith L c.graph (ball 0 c.radius) := by
    obtain ⟨R, hR, φ, hφ, hzero, hreg, hside⟩ := hDef z.val z.property
    obtain ⟨c⟩ :=
      exists_lipschitzGraphChart_of_local_defining_function z.val hR φ hφ hzero hreg hside
    exact ⟨c, c.graph_lipschitz⟩
  choose c L hL using hGraph
  have hZ : IsCompact Z := hDb.isCompact_closure.of_isClosed_subset
    isClosed_frontier frontier_subset_closure
  have hcover : Z ⊆ ⋃ z : Z, ball z.val ((c z).radius / 2) := by
    intro z hz
    exact mem_iUnion.mpr ⟨⟨z, hz⟩, mem_ball_self (half_pos (c ⟨z, hz⟩).radius_pos)⟩
  obtain ⟨t, ht⟩ := hZ.elim_finite_subcover (fun z : Z => ball z.val ((c z).radius / 2))
    (fun _ => isOpen_ball) hcover
  have hRadius (T : Finset Z) : ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ T, δ ≤ (c z).radius / 4 := by
    induction T using Finset.induction_on with
    | empty => exact ⟨1, one_pos, by simp⟩
    | @insert z T hz ih =>
      obtain ⟨δ, hδ, hsmall⟩ := ih
      refine ⟨min δ ((c z).radius / 4), lt_min hδ (div_pos (c z).radius_pos (by norm_num)), ?_⟩
      intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hw
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (hsmall _ hw)
  obtain ⟨δ, hδ, hRadius⟩ := hRadius t
  let K := t.sup L
  let a : ℝ := 1 / (32 * (2 + (K : ℝ)))
  have ha : 0 < a := by dsimp [a]; positivity
  have hlocal : ExteriorMeasureDensity D a δ := by
    refine ⟨ha, hδ, ?_⟩
    intro w hw r hr hrδ
    obtain ⟨z, hz, hwz⟩ := mem_iUnion₂.mp (ht hw)
    have hLip := (hL z).weaken (show L z ≤ K from Finset.le_sup hz)
    obtain ⟨hr₁, hBall⟩ := (c z).exterior_corkscrew_at_frontier_in_half_ball
      hD K hLip w hw hwz r hr (hrδ.trans (hRadius z hz))
    let y := w + (-r / 8) • (c z).normal
    have hScale : a * r = r / (32 * (2 + (K : ℝ))) := by dsimp only [a]; ring
    calc
      (volume : Measure (Space d)) (ball 0 (a * r)) =
          (volume : Measure (Space d)) (ball y (a * r)) := by
        rw [ball_volume_eq_radius_pow hd 0 (mul_pos ha hr),
          ball_volume_eq_radius_pow hd y (mul_pos ha hr)]
      _ ≤ _ := by rw [hScale]; exact measure_mono hBall
  obtain ⟨R₀, hR₀, hSub⟩ := hDb.subset_ball_lt 0 (0 : Space d)
  exact ⟨_, hlocal.allScales_of_subset_ball hd (0 : Space d) R₀ hR₀ hSub⟩

end MathLeanDirichletHeatKernelBounds.Internal
