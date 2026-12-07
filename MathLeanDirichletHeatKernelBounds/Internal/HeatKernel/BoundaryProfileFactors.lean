/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.BoundaryElapsedGeometry

/-! The two spatial boundary factors of the literal heat-kernel profile. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

open Metric Set

/-- The boundary factor at one endpoint in the public heat-kernel profile. -/
def heatKernelBoundaryFactor {d : ℕ} (s : ℝ) (Ω : Set (Space d))
    (t : ℝ) (x : Space d) : ℝ :=
  (min 1 (boundaryDistance Ω x / t ^ (1 / (2 * s)))) ^ s

theorem heatKernelProfile_eq_factors {d : ℕ} (s : ℝ) (Ω : Set (Space d))
    (t : ℝ) (x y : Space d) :
    heatKernelProfile s Ω t x y =
      heatKernelBoundaryFactor s Ω t x * heatKernelBoundaryFactor s Ω t y *
        wholeSpaceHeatKernelProfile s t x y := rfl

theorem heatKernelBoundaryFactor_nonneg {d : ℕ} (s : ℝ) (Ω : Set (Space d)) (t : ℝ)
    (ht : 0 < t) (x : Space d) : 0 ≤ heatKernelBoundaryFactor s Ω t x :=
  Real.rpow_nonneg (le_min zero_le_one
    (div_nonneg (boundaryDistance_nonneg Ω x) (Real.rpow_pos_of_pos ht _).le)) _

theorem heatKernelBoundaryFactor_pos {d : ℕ} {s t : ℝ} (ht : 0 < t) {Ω : Set (Space d)}
    {x : Space d} (hx : 0 < boundaryDistance Ω x) :
    0 < heatKernelBoundaryFactor s Ω t x :=
  Real.rpow_pos_of_pos (lt_min one_pos (div_pos hx (Real.rpow_pos_of_pos ht _))) _

theorem heatKernelBoundaryFactor_le_one {d : ℕ} {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (Ω : Set (Space d)) (x : Space d) : heatKernelBoundaryFactor s Ω t x ≤ 1 := by
  unfold heatKernelBoundaryFactor
  exact Real.rpow_le_one (le_min zero_le_one (div_nonneg (boundaryDistance_nonneg Ω x)
    (Real.rpow_pos_of_pos ht _).le)) (min_le_left _ _) hs.le

theorem heatKernelBoundaryFactor_le_depth_ratio {d : ℕ} {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (Ω : Set (Space d)) (x : Space d) :
    heatKernelBoundaryFactor s Ω t x ≤ (boundaryDistance Ω x / t ^ (1 / (2 * s))) ^ s :=
  Real.rpow_le_rpow (le_min zero_le_one (div_nonneg (boundaryDistance_nonneg Ω x)
    (Real.rpow_pos_of_pos ht _).le)) (min_le_right _ _) hs.le

theorem heatKernelBoundaryFactor_elapsed_antitone {d : ℕ} {s t t' : ℝ}
    (hs : 0 < s) (ht : 0 < t) (htt' : t ≤ t') (Ω : Set (Space d)) (x : Space d) :
    heatKernelBoundaryFactor s Ω t' x ≤ heatKernelBoundaryFactor s Ω t x := by
  have hL : 0 < t ^ (1 / (2 * s)) := Real.rpow_pos_of_pos ht _
  have hScale : t ^ (1 / (2 * s)) ≤ t' ^ (1 / (2 * s)) :=
    Real.rpow_le_rpow ht.le htt' (by positivity)
  have hDepth := boundaryDistance_nonneg Ω x
  exact Real.rpow_le_rpow
    (le_min zero_le_one (div_nonneg hDepth (hL.le.trans hScale)))
    (min_le_min le_rfl (div_le_div_of_nonneg_left hDepth hL hScale)) hs.le

theorem heatKernelBoundaryFactor_continuousOn {d : ℕ} {s : ℝ} (hs : 0 < s)
    (Ω : Set (Space d)) (x : Space d) :
    ContinuousOn (fun t => heatKernelBoundaryFactor s Ω t x) (Ioi 0) := by
  have hTime : Continuous (fun t : ℝ => t ^ (1 / (2 * s))) :=
    Real.continuous_rpow_const (by positivity)
  have hDepth : ContinuousOn (fun t : ℝ => boundaryDistance Ω x / t ^ (1 / (2 * s))) (Ioi 0) :=
    continuousOn_const.div hTime.continuousOn
      (fun _ ht => (Real.rpow_pos_of_pos (mem_Ioi.mp ht) _).ne')
  exact (Real.continuous_rpow_const hs.le).comp_continuousOn (ContinuousOn.inf continuousOn_const
    hDepth)

theorem wholeSpaceHeatKernelProfile_symm {d : ℕ} {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (x y : Space d) : wholeSpaceHeatKernelProfile s t x y = wholeSpaceHeatKernelProfile s t y x :=
      by
  rw [wholeSpaceHeatKernelProfile_eq_div_max hs ht, wholeSpaceHeatKernelProfile_eq_div_max hs ht,
    norm_sub_rev]

theorem wholeSpaceHeatKernelProfile_continuousOn {d : ℕ} {s : ℝ} (hs : 0 < s)
    (x y : Space d) : ContinuousOn (fun t => wholeSpaceHeatKernelProfile s t x y) (Ioi 0) := by
  let M (t : ℝ) := max (t ^ (1 / (2 * s))) ‖x - y‖
  have hScale : Continuous (fun t : ℝ => t ^ (1 / (2 * s))) :=
    Real.continuous_rpow_const (by positivity)
  have hM : Continuous M := hScale.max continuous_const
  have hMPow : Continuous (fun t => M t ^ ((d : ℝ) + 2 * s)) :=
    (Real.continuous_rpow_const (by positivity)).comp hM
  refine (continuous_id.continuousOn.div hMPow.continuousOn ?_).congr ?_
  · intro t ht
    exact (Real.rpow_pos_of_pos
      ((Real.rpow_pos_of_pos (mem_Ioi.mp ht) _).trans_le (le_max_left _ _)) _).ne'
  · intro t ht
    exact wholeSpaceHeatKernelProfile_eq_div_max hs (mem_Ioi.mp ht) x y

end MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

end
