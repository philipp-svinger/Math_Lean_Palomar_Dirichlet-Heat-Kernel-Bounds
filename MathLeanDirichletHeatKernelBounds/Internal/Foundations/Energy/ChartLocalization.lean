/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.ZeroExteriorDensity

/-! Reusable mathematical consequences and concrete adapters. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.ZeroExteriorDensity

open MathLeanDirichletHeatKernelBounds.Internal
open Set
open Filter
open scoped Topology ContDiff

/-- A chart boundary piece and an interior piece are jointly approximated by a
single smooth compact function supported inside the actual domain. -/
theorem chart_and_interior_fullHs
    {d : ℕ} {Ω : Set (Space d)} {z : Space d}
    (hd : 0 < d) (s : ℝ) (hs : 0 < s) (hs1 : s < 1)
    (c : LipschitzGraphChart Ω z) (hΩ : IsOpen Ω) (R : ℝ)
    (hR : R < c.radius) (v u : Space d → ℝ)
    (hv : MemHs s v) (hzero : ∀ x ∉ chartClosedEpigraph c R, v x = 0)
    (hu : MemHs s u) (huc : HasCompactSupport u)
    (huinside : tsupport u ⊆ Ω) (η : ℝ) (hη : 0 < η) :
    ∃ w : Space d → ℝ, ∃ hw : MemHs s w,
      ContDiff ℝ ∞ w ∧ HasCompactSupport w ∧ tsupport w ⊆ Ω ∧
      ‖Hs.ofMemHs s w hw - Hs.ofMemHs s (v + u) (hv.add s hu)‖ < η := by
  have hsupport : Function.support v ⊆ chartClosedEpigraph c R := by
    intro x hx
    by_contra hnot
    exact hx (hzero x hnot)
  have hvc : HasCompactSupport v :=
    HasCompactSupport.of_support_subset_isCompact
      (chartClosedEpigraph_isCompact c R hR) hsupport
  exact chart_add_interior_exists_smooth_approximation hd s hs hs1 c hΩ R hR
    v u hv hvc (ChartSupported.of_support_subset c R hR v hsupport)
    hu huc huinside η hη

end MathLeanDirichletHeatKernelBounds.Internal.ZeroExteriorDensity
