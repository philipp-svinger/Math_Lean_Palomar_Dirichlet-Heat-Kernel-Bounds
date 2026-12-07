/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.BoundaryDistance
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Weighted L¹ mass is subadditive for the original comparison and correction. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open Filter MeasureTheory Metric Set

/-- Depth-weighted mass of the actual difference, including integrability
needed for the real integral. -/
theorem depthWeighted_abs_sub_integrable_and_le
    {d : ℕ} (s : ℝ) (Ω : Set (Space d)) (Q : Set (SpaceTime d))
    (u w : SpaceTime d → ℝ)
    (hu : IntegrableOn (fun z => |u z| / boundaryDistance Ω z.2 ^ s) Q volume)
    (hw : IntegrableOn (fun z => |w z| / boundaryDistance Ω z.2 ^ s) Q volume)
    (huM : AEStronglyMeasurable u (volume.restrict Q))
    (hwM : AEStronglyMeasurable w (volume.restrict Q)) :
    IntegrableOn (fun z => |u z - w z| / boundaryDistance Ω z.2 ^ s) Q volume ∧
      (∫ z in Q, |u z - w z| / boundaryDistance Ω z.2 ^ s) ≤
        (∫ z in Q, |u z| / boundaryDistance Ω z.2 ^ s) +
          ∫ z in Q, |w z| / boundaryDistance Ω z.2 ^ s := by
  let f (z : SpaceTime d) := |u z - w z| / boundaryDistance Ω z.2 ^ s
  have hPoint (z : SpaceTime d) :
      f z ≤ |u z| / boundaryDistance Ω z.2 ^ s + |w z| / boundaryDistance Ω z.2 ^ s := by
    have hb := Real.rpow_nonneg (boundaryDistance_nonneg Ω z.2) s
    have h := abs_add_le (u z) (-w z)
    rw [abs_neg, ← sub_eq_add_neg] at h
    exact (div_le_div_of_nonneg_right h hb).trans_eq (add_div _ _ _)
  have hNonneg (z : SpaceTime d) : 0 ≤ f z :=
    div_nonneg (abs_nonneg _) (Real.rpow_nonneg (boundaryDistance_nonneg Ω z.2) s)
  have hDepth : Measurable (fun z : SpaceTime d => boundaryDistance Ω z.2 ^ s) :=
    ((continuous_infDist_pt Ωᶜ).measurable.comp measurable_snd).pow_const s
  have hf : AEStronglyMeasurable f (volume.restrict Q) := by
    change AEStronglyMeasurable
      ((fun z => |(u - w) z|) / (fun z => boundaryDistance Ω z.2 ^ s)) (volume.restrict Q)
    simpa only [Real.norm_eq_abs] using
      (((huM.sub hwM).aemeasurable.norm).div hDepth.aemeasurable).aestronglyMeasurable
  have hIntegrable : IntegrableOn f Q volume := (hu.add hw).mono' hf
    (Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hNonneg z)]
      exact hPoint z)
  refine ⟨hIntegrable, ?_⟩
  exact (integral_mono_ae hIntegrable (hu.add hw) (Eventually.of_forall hPoint)).trans_eq
    (integral_add hu hw)

end MathLeanDirichletHeatKernelBounds.Internal
