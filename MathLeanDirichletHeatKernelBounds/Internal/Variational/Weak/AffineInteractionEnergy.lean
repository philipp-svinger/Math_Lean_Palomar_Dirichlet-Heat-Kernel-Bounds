/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.BufferedPositiveEnergy
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.Representatives

/-! Full interaction energy recovered from an actual affine energy correction.
This applies to the physical representatives returned by exterior evolution. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set Filter
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ENNReal

/-- An actual physical function with an L²-time HsZero correction to its exterior
lift inherits finite full interaction energy. No equation or trace is assumed. -/
theorem affineCorrection_integratedInteractionEnergy {d : ℕ} {s a b : ℝ}
    (D : Set (Space d)) (u g : SpaceTime d → ℝ)
    (hu : AEStronglyMeasurable u (volume.restrict (Ioo a b ×ˢ univ)))
    (hg : AEStronglyMeasurable g (volume.restrict (Ioo a b ×ˢ univ)))
    (hgE : (∫⁻ t in Ioo a b,
      fractionalEnergy s D univ (fun x => g (t, x))) < ∞)
    (W : ℝ → HsZero d s D) (hW : MemLp W 2 (volume.restrict (Ioo a b)))
    (hrep : ∀ᵐ t ∂volume.restrict (Ioo a b),
      (fun x => u (t, x) - g (t, x)) =ᵐ[volume]
        (Hs.toL2 s (W t : Hs d s) : Space d → ℝ)) :
    (∫⁻ t in Ioo a b,
      fractionalEnergy s D univ (fun x => u (t, x))) < ∞ := by
  have hWHs : MemLp (fun t => (W t : Hs d s)) 2 (volume.restrict (Ioo a b)) :=
    hW.of_le
      (continuous_subtypeVal.comp_aestronglyMeasurable hW.aestronglyMeasurable)
      (Eventually.of_forall fun _ => le_rfl)
  have hwE := (energyRepresentative_integratedEnergy
    (fun t => (W t : Hs d s)) hWHs (fun z => u z - g z) (hu.sub hg) hrep).2
  have hwD : (∫⁻ t in Ioo a b,
      fractionalEnergy s D univ (fun x => u (t, x) - g (t, x))) < ∞ := by
    apply lt_of_le_of_lt (lintegral_mono fun t => ?_) hwE
    exact fractionalEnergy_mono s _ (subset_univ D) Subset.rfl
  have hneg : ∀ t, fractionalEnergy s D univ (fun x => -g (t, x)) =
      fractionalEnergy s D univ (fun x => g (t, x)) := by
    intro t
    unfold fractionalEnergy
    apply lintegral_congr
    intro z
    congr 2
    ring
  have hbound := integrated_fractionalEnergy_sub_le s (Ioo a b) D univ
    (fun z => u z - g z) (fun z => -g z) (hu.sub hg) hg.neg
  simp only [sub_neg_eq_add, sub_add_cancel, hneg] at hbound
  exact lt_of_le_of_lt hbound (ENNReal.add_lt_top.mpr
    ⟨ENNReal.mul_lt_top (by norm_num) hwD,
      ENNReal.mul_lt_top (by norm_num) hgE⟩)

end MathLeanDirichletHeatKernelBounds.Internal.Variational
