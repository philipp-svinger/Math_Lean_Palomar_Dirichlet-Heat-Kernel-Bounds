/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.BoundaryDistance
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.MeasureBasics

/-! Conversion of the parent-cylinder mass to depth-weighted mass in the
weighted freezing estimate. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.ReplacementEstimates

open MeasureTheory Set Metric Filter
open scoped ENNReal

/-- At radius (8R), the unweighted mass of the original zero-exterior
solution is controlled by its depth-weighted mass with the exact center
depth scale. -/
theorem frozen_parent_mass_le_depth_weighted_mass
    {d : ℕ} {s : ℝ} (hs : 0 < s) {Ω : Set (Space d)}
    (hΩ : IsOpen Ω) (hΩne : Ωᶜ.Nonempty)
    {t₀ : ℝ} {x₀ : Space d} {R : ℝ} (hR : 0 < R) (u : SpaceTime d → ℝ) :
    let I := backwardInterval s t₀ (8 * R)
    let B := ball x₀ (8 * R)
    let D := Ω ∩ B
    u =ᵐ[volume.restrict (I ×ˢ (B \ Ω))] 0 →
    IntegrableOn (fun z => |u z| / boundaryDistance Ω z.2 ^ s) (I ×ˢ D) volume →
      (∫ z in I ×ˢ B, |u z|) ≤
        (2 : ℝ) ^ s * (max (8 * R) (boundaryDistance Ω x₀)) ^ s *
          (∫ z in I ×ˢ D, |u z| / boundaryDistance Ω z.2 ^ s) := by
  intro I B D hzero hInt
  let L := max (8 * R) (boundaryDistance Ω x₀)
  have hL : 0 < L := (show 0 < 8 * R by positivity).trans_le (le_max_left ..)
  let W := fun z : SpaceTime d => |u z| / boundaryDistance Ω z.2 ^ s
  have hQmeas : MeasurableSet (I ×ˢ B) := measurableSet_Ioo.prod measurableSet_ball
  have hDmeas : MeasurableSet (I ×ˢ D) :=
    measurableSet_Ioo.prod (hΩ.measurableSet.inter measurableSet_ball)
  have hsub : I ×ˢ D ⊆ I ×ˢ B := fun _ hz => ⟨hz.1, hz.2.2⟩
  have hdiff : (I ×ˢ B) \ (I ×ˢ D) = I ×ˢ (B \ Ω) := by
    ext z
    simp only [Set.mem_sdiff, mem_prod, D, mem_inter_iff]
    tauto
  rw [setIntegral_eq_of_subset_of_ae_sdiff_eq_zero hQmeas.nullMeasurableSet hsub ?_]
  · have hmass : (∫ z in I ×ˢ D, |u z|) ≤ (2 * L) ^ s * ∫ z in I ×ˢ D, W z := by
      rw [← integral_const_mul]
      apply integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
        (hInt.const_mul _)
      filter_upwards [ae_restrict_mem hDmeas] with z hz
      have hδ : 0 < boundaryDistance Ω z.2 := boundaryDistance_pos hΩ hΩne hz.2.1
      have hd : dist z.2 x₀ < 8 * R := hz.2.2
      have hL₁ : 8 * R ≤ L := le_max_left ..
      have hL₂ : boundaryDistance Ω x₀ ≤ L := le_max_right ..
      have hbound := boundaryDistance_le_add_dist Ω z.2 x₀
      have hδL : boundaryDistance Ω z.2 ≤ 2 * L := by linarith only [hbound, hd, hL₁, hL₂]
      rw [← mul_div_assoc, le_div_iff₀ (Real.rpow_pos_of_pos hδ _)]
      rw [mul_comm |u z|]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow hδ.le hδL hs.le) (abs_nonneg _)
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hL.le] at hmass
    exact hmass
  · rw [hdiff]
    exact (ae_restrict_iff' (measurableSet_Ioo.prod (measurableSet_ball.diff hΩ.measurableSet))).mp
      (hzero.mono fun z hz => by simp [hz])

end MathLeanDirichletHeatKernelBounds.Internal.ReplacementEstimates
