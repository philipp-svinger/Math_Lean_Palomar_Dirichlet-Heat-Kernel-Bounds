/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.OneDimensionalSourceCoordinates

/-! Source and test integrals in real coordinates on the positive half-ball. -/

public section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open MeasureTheory Metric Set
open scoped ENNReal

private theorem halfline_single_measurableEmbedding :
    MeasurableEmbedding (fun t : ℝ => (PiLp.single 2 (0 : Fin 1) t : Space 1)) := by
  have hi : Isometry (fun t : ℝ => (PiLp.single 2 (0 : Fin 1) t : Space 1)) :=
    isometry_iff_dist_eq.mpr (fun x y => PiLp.dist_single_same ..)
  exact hi.isClosedEmbedding.measurableEmbedding

/-- Lebesgue measure on the open positive interval maps to the restricted spatial volume. -/
theorem halfline_single_preserves_interval (R : ℝ) :
    MeasurePreserving (fun t : ℝ => (PiLp.single 2 (0 : Fin 1) t : Space 1))
      (volume.restrict (Ioo 0 R)) (volume.restrict ({z : Space 1 | 0 < z 0} ∩ ball 0 R)) := by
  let D := {z : Space 1 | 0 < z 0} ∩ ball 0 R
  let e := fun t : ℝ => (PiLp.single 2 (0 : Fin 1) t : Space 1)
  have hD : e ⁻¹' D = Ioo 0 R := by
    ext t
    change 0 < e t 0 ∧ dist (e t) 0 < R ↔ 0 < t ∧ t < R
    simp only [e, PiLp.single_eq_same, dist_zero_right, PiLp.norm_single, Real.norm_eq_abs]
    exact and_congr_right fun ht => by rw [abs_of_pos ht]
  rw [← hD]
  exact one_dimensional_coordinate_measurePreserving.2.restrict_preimage_emb
    halfline_single_measurableEmbedding D

/-- The source space and its norm on the physical positive half-ball are the scalar ones. -/
theorem halfline_cap_source_norm (R : ℝ) (p : ℝ≥0∞) (f : Space 1 → ℝ) :
    let D := {z : Space 1 | 0 < z 0} ∩ ball 0 R
    let g := fun t : ℝ => f (PiLp.single 2 (0 : Fin 1) t)
    (MemLp f p (volume.restrict D) ↔ MemLp g p (volume.restrict (Ioo 0 R))) ∧
      eLpNorm f p (volume.restrict D) = eLpNorm g p (volume.restrict (Ioo 0 R)) := by
  intro D g
  rw [← (halfline_single_preserves_interval R).map_eq]
  exact ⟨halfline_single_measurableEmbedding.memLp_map_measure_iff,
    halfline_single_measurableEmbedding.eLpNorm_map_measure⟩

/-- The right-hand side of the weak equation on the positive cap, in scalar coordinates. -/
theorem halfline_source_test_integral (R : ℝ) (f w : Space 1 → ℝ) :
    (∫ z in {z : Space 1 | 0 < z 0} ∩ ball 0 R, f z * w z) =
      ∫ t in Ioo 0 R, f (PiLp.single 2 (0 : Fin 1) t) * w (PiLp.single 2 (0 : Fin 1) t) :=
  ((halfline_single_preserves_interval R).integral_comp halfline_single_measurableEmbedding
    (fun z => f z * w z)).symm

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic
