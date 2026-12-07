/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.DomainChartBounds
public import Mathlib.Topology.MetricSpace.Thickening

/-! Finite, uniformly bounded graph charts on compact portions of a boundary. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open Set Metric
open scoped NNReal

variable {d : ℕ} {α : ℝ} {Ω : Set (Space d)}

/-- A graph chart together with the three elementary quantitative bounds used
when selecting uniform constants from a finite family. -/
structure BoundaryChartData (α : ℝ) (Ω : Set (Space d)) (z : Space d) where
  chart : C1AlphaGraphChart α Ω z
  holder : ℝ≥0
  holder_bound : ∀ y ∈ ball (0 : TangentPlane chart.normal) chart.radius,
    ∀ y' ∈ ball (0 : TangentPlane chart.normal) chart.radius,
      ‖fderiv ℝ chart.graph y - fderiv ℝ chart.graph y'‖ ≤
        (holder : ℝ) * dist y y' ^ α
  lipschitz : ℝ≥0
  lipschitz_bound : LipschitzOnWith lipschitz chart.graph (ball 0 chart.radius)
  derivative : ℝ≥0
  derivative_bound : ∀ y ∈ ball (0 : TangentPlane chart.normal) chart.radius,
    ‖fderiv ℝ chart.graph y‖ ≤ (derivative : ℝ)

/-- The public defining-function hypothesis supplies finite chart data at
each boundary point. -/
theorem IsC1AlphaDomain.exists_boundaryChartData
    (hΩ : IsC1AlphaDomain α Ω) (hα : 0 < α)
    (z : Space d) (hz : z ∈ frontier Ω) :
    Nonempty (BoundaryChartData α Ω z) := by
  obtain ⟨c⟩ := IsC1AlphaDomain.exists_C1AlphaGraphChart hΩ hα z hz
  obtain ⟨C, hC⟩ := c.graph_holder
  obtain ⟨L, hL⟩ := c.graph_lipschitz
  obtain ⟨D, hD, hDbound⟩ := c.graph_derivative_bound
  exact ⟨{
    chart := c
    holder := C
    holder_bound := hC
    lipschitz := L
    lipschitz_bound := hL
    derivative := ⟨D, hD⟩
    derivative_bound := hDbound
  }⟩

/-- A finite atlas whose three bounds and neighborhood radius are fixed
before selecting a point of the compact set. Each moving-center ball remains
inside the original chart patch. -/
structure CompactBoundaryAtlas (α : ℝ) (Ω K : Set (Space d)) where
  centers : Finset (frontier Ω)
  data : ∀ z : frontier Ω, BoundaryChartData α Ω z.val
  radius : ℝ
  radius_pos : 0 < radius
  holder : ℝ≥0
  lipschitz : ℝ≥0
  derivative : ℝ≥0
  holder_le : ∀ z ∈ centers, (data z).holder ≤ holder
  lipschitz_le : ∀ z ∈ centers, (data z).lipschitz ≤ lipschitz
  derivative_le : ∀ z ∈ centers, (data z).derivative ≤ derivative
  covers : ∀ x ∈ K, ∃ z ∈ centers,
    ball x radius ⊆ ball z.val ((data z).chart.radius / 2)

theorem CompactBoundaryAtlas.chart_on_moving_ball
    (a : CompactBoundaryAtlas α Ω K) (x : Space d) (hx : x ∈ K) :
    ∃ z ∈ a.centers,
      ball x a.radius ⊆ ball z.val (a.data z).chart.radius ∧
      (a.data z).holder ≤ a.holder ∧
      (a.data z).lipschitz ≤ a.lipschitz ∧
      (a.data z).derivative ≤ a.derivative := by
  obtain ⟨z, hz, hball⟩ := a.covers x hx
  refine ⟨z, hz, ?_, a.holder_le z hz, a.lipschitz_le z hz,
    a.derivative_le z hz⟩
  exact hball.trans (ball_subset_ball (by linarith [(a.data z).chart.radius_pos]))

/-- Uniform charts on a specified compact boundary portion. The cover uses
half-radius chart patches before compactness is applied; a Lebesgue number
then makes the same moving-center radius work for every point. -/
theorem compactBoundary_uniformCharts
    (hΩ : IsC1AlphaDomain α Ω) (hα : 0 < α)
    {K : Set (Space d)} (hK : IsCompact K) (hKfront : K ⊆ frontier Ω) :
    Nonempty (CompactBoundaryAtlas α Ω K) := by
  let F : ∀ z : frontier Ω, BoundaryChartData α Ω z.val := fun z =>
    Classical.choice (IsC1AlphaDomain.exists_boundaryChartData hΩ hα z.val z.property)
  let U : frontier Ω → Set (Space d) := fun z =>
    ball z.val ((F z).chart.radius / 2)
  have hUopen : ∀ z, IsOpen (U z) := fun _ => isOpen_ball
  have hcover : K ⊆ ⋃ z, U z := by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x, hKfront hx⟩,
      mem_ball_self (half_pos (F ⟨x, hKfront hx⟩).chart.radius_pos)⟩
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover U hUopen hcover
  let V : {z // z ∈ t} → Set (Space d) := fun z => U z.val
  have hVcover : K ⊆ ⋃ z, V z := by
    intro x hx
    rcases mem_iUnion₂.mp (ht hx) with ⟨z, hz, hxz⟩
    exact mem_iUnion.mpr ⟨⟨z, hz⟩, hxz⟩
  obtain ⟨r, hr, hrcover⟩ :=
    lebesgue_number_lemma_of_metric hK (fun z => isOpen_ball) hVcover
  refine ⟨{
    centers := t
    data := F
    radius := r
    radius_pos := hr
    holder := t.sup (fun z => (F z).holder)
    lipschitz := t.sup (fun z => (F z).lipschitz)
    derivative := t.sup (fun z => (F z).derivative)
    holder_le := fun z hz => Finset.le_sup (f := fun w => (F w).holder) hz
    lipschitz_le := fun z hz => Finset.le_sup (f := fun w => (F w).lipschitz) hz
    derivative_le := fun z hz => Finset.le_sup (f := fun w => (F w).derivative) hz
    covers := ?_
  }⟩
  intro x hx
  obtain ⟨z, hzball⟩ := hrcover x hx
  exact ⟨z.val, z.property, hzball⟩

/-- The compact boundary portion in a fixed closed ball has one set of chart
constants, selected before the boundary point and its scale. -/
theorem compactBoundary_ball_uniformCharts
    (hΩ : IsC1AlphaDomain α Ω) (hα : 0 < α)
    (p : Space d) (R : ℝ) :
    Nonempty (CompactBoundaryAtlas α Ω (frontier Ω ∩ closedBall p R)) := by
  have hK : IsCompact (frontier Ω ∩ closedBall p R) :=
    (isCompact_closedBall p R).of_isClosed_subset
      (isClosed_frontier.inter isClosed_closedBall) inter_subset_right
  exact compactBoundary_uniformCharts hΩ hα hK inter_subset_left

/-- Bounded domains have a finite atlas on their entire boundary. -/
theorem boundedDomain_uniformCharts
    (hΩ : IsC1AlphaDomain α Ω) (hα : 0 < α)
    (hbounded : Bornology.IsBounded Ω) :
    Nonempty (CompactBoundaryAtlas α Ω (frontier Ω)) := by
  have hfront : IsCompact (frontier Ω) :=
    isCompact_iff_isClosed_bounded.mpr
      ⟨isClosed_frontier,
        (hbounded.closure).subset frontier_subset_closure⟩
  exact compactBoundary_uniformCharts hΩ hα hfront Subset.rfl

/-- The atlas and a positive uniform neighborhood margin can be fixed
together inside any specified open set containing the compact portion. -/
theorem compactBoundary_uniformCharts_with_margin
    (hΩ : IsC1AlphaDomain α Ω) (hα : 0 < α)
    {K U : Set (Space d)} (hK : IsCompact K)
    (hKfront : K ⊆ frontier Ω) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ _a : CompactBoundaryAtlas α Ω K, ∃ ε : ℝ, 0 < ε ∧
      ∀ x ∈ K, ball x ε ⊆ U := by
  obtain ⟨a⟩ := compactBoundary_uniformCharts hΩ hα hK hKfront
  obtain ⟨ε, hε, hmargin⟩ := hK.exists_cthickening_subset_open hU hKU
  refine ⟨a, ε, hε, ?_⟩
  intro x hx y hy
  exact hmargin (mem_cthickening_of_dist_le y x ε K hx (le_of_lt hy))

/-- For a bounded domain, the atlas and a neighborhood margin inside `U`
are uniform over the whole frontier. -/
theorem boundedDomain_uniformCharts_with_margin
    (hΩ : IsC1AlphaDomain α Ω) (hα : 0 < α)
    (hbounded : Bornology.IsBounded Ω)
    {U : Set (Space d)} (hU : IsOpen U) (hclosure : closure Ω ⊆ U) :
    ∃ _a : CompactBoundaryAtlas α Ω (frontier Ω), ∃ ε : ℝ, 0 < ε ∧
      ∀ x ∈ frontier Ω, ball x ε ⊆ U := by
  have hfront : IsCompact (frontier Ω) :=
    isCompact_iff_isClosed_bounded.mpr
      ⟨isClosed_frontier,
        (hbounded.closure).subset frontier_subset_closure⟩
  exact compactBoundary_uniformCharts_with_margin hΩ hα hfront Subset.rfl
    hU (frontier_subset_closure.trans hclosure)

end MathLeanDirichletHeatKernelBounds.Internal
