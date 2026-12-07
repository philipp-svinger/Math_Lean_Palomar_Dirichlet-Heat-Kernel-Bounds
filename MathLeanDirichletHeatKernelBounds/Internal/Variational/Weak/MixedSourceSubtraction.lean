/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.MixedNorms

/-! Actual mixed-source subtraction, including infinite exponents. -/

@[expose] public section
noncomputable section
namespace MathLeanDirichletHeatKernelBounds.Internal.Variational
open MeasureTheory Set Filter
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ENNReal

/-- The mixed triangle inequality for jointly AE measurable scalar sources.
Measurable versions justify the iterated spatial norms, including q or r infinite. -/
theorem mixedLpNorm_sub_le {d : ℕ}
    (q r : ℝ≥0∞) (hq : 1 ≤ q) (hr : 1 ≤ r)
    (I : Set ℝ) (D : Set (Space d)) {u v : SpaceTime d → ℝ}
    (hu : AEStronglyMeasurable u (volume.restrict (I ×ˢ D)))
    (hv : AEStronglyMeasurable v (volume.restrict (I ×ˢ D))) :
    mixedLpNorm q r I D (fun z => u z - v z) ≤
      mixedLpNorm q r I D u + mixedLpNorm q r I D v := by
  have hU : Measurable (hu.mk u) := hu.measurable_mk
  have hV : Measurable (hv.mk v) := hv.measurable_mk
  have hUV : Measurable (fun z => hu.mk u z - hv.mk v z) := hU.sub hV
  have hsub : (fun z => u z - v z) =ᵐ[volume.restrict (I ×ˢ D)]
      (fun z => hu.mk u z - hv.mk v z) := hu.ae_eq_mk.sub hv.ae_eq_mk
  have hUeq : mixedLpNorm q r I D u = mixedLpNorm q r I D (hu.mk u) :=
    mixedLpNorm_congr_ae q r I D hu.ae_eq_mk
  have hVeq : mixedLpNorm q r I D v = mixedLpNorm q r I D (hv.mk v) :=
    mixedLpNorm_congr_ae q r I D hv.ae_eq_mk
  have htriangle :
      mixedLpNorm q r I D (fun z => hu.mk u z - hv.mk v z) ≤
        mixedLpNorm q r I D (hu.mk u) + mixedLpNorm q r I D (hv.mk v) := by
    unfold mixedLpNorm
    calc
      _ ≤ eLpNorm (fun t =>
          eLpNorm (fun x => hu.mk u (t, x)) r (volume.restrict D) +
            eLpNorm (fun x => hv.mk v (t, x)) r (volume.restrict D)) q
            (volume.restrict I) := by
        apply eLpNorm_mono_eNorm
          (measurable_spatial_eLpNorm r D
            (fun z => hu.mk u z - hv.mk v z) hUV).aestronglyMeasurable
        intro t
        simp only [eNorm_eq_self]
        exact eLpNorm_sub_le hr
      _ ≤ eLpNorm (fun t => eLpNorm (fun x => hu.mk u (t, x)) r
            (volume.restrict D)) q (volume.restrict I) +
          eLpNorm (fun t => eLpNorm (fun x => hv.mk v (t, x)) r
            (volume.restrict D)) q (volume.restrict I) := eLpNorm_add_le hq
  calc
    mixedLpNorm q r I D (fun z => u z - v z) =
        mixedLpNorm q r I D (fun z => hu.mk u z - hv.mk v z) :=
      mixedLpNorm_congr_ae q r I D hsub
    _ ≤ mixedLpNorm q r I D (hu.mk u) + mixedLpNorm q r I D (hv.mk v) := htriangle
    _ = mixedLpNorm q r I D u + mixedLpNorm q r I D v := by rw [← hUeq, ← hVeq]


/-- Subtracting two admissible sources with the same mixed exponents retains
finite norm. This applies to the actual residual forcing f minus a lift derivative. -/
theorem mixedLpNorm_sub_lt_top {d : ℕ}
    (q r : ℝ≥0∞) (hq : 1 ≤ q) (hr : 1 ≤ r)
    (I : Set ℝ) (D : Set (Space d)) {f g : SpaceTime d → ℝ}
    (hf : AEStronglyMeasurable f (volume.restrict (I ×ˢ D)))
    (hg : AEStronglyMeasurable g (volume.restrict (I ×ˢ D)))
    (hfN : mixedLpNorm q r I D f < ∞) (hgN : mixedLpNorm q r I D g < ∞) :
    mixedLpNorm q r I D (fun z => f z - g z) < ∞ :=
  (mixedLpNorm_sub_le q r hq hr I D hf hg).trans_lt (ENNReal.add_lt_top.mpr ⟨hfN, hgN⟩)

end MathLeanDirichletHeatKernelBounds.Internal.Variational
