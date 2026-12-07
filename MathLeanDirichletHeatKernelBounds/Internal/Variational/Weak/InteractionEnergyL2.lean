/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.FractionalEnergy

/-! The exact product L² interpretation of integrated interaction energy. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ENNReal

/-- The spacetime interaction difference field has exactly the integrated
fractional energy as its squared norm integral. The spatial functions need
not belong to global L² or Hˢ. -/
theorem lintegral_spacetime_interaction_gagliardo_sq {d : ℕ}
    (s : ℝ) (I : Set ℝ) (D : Set (Space d)) (u : SpaceTime d → ℝ)
    (hG : AEStronglyMeasurable
      (fun z : ℝ × Space d × Space d =>
        gagliardoDifference s (fun x => u (z.1, x)) z.2)
      (volume.restrict (I ×ˢ energyInteraction D univ))) :
    (∫⁻ z : ℝ × Space d × Space d,
      ‖gagliardoDifference s (fun x => u (z.1, x)) z.2‖ₑ ^ (2 : ℕ)
        ∂volume.restrict (I ×ˢ energyInteraction D univ)) =
      ∫⁻ t in I, fractionalEnergy s D univ (fun x => u (t, x)) := by
  have hmeasure : (volume : Measure (ℝ × Space d × Space d)).restrict
      (I ×ˢ energyInteraction D univ) =
      (volume.restrict I).prod ((volume : Measure (Space d × Space d)).restrict
        (energyInteraction D univ)) := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
  rw [hmeasure]
  rw [lintegral_prod _ (by simpa only [hmeasure] using hG.eNorm.pow_const 2)]
  apply lintegral_congr
  intro t
  unfold fractionalEnergy
  apply lintegral_congr
  intro z
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs,
    sq_abs, gagliardoDifference_sq]

/-- Product L² membership of the actual interaction difference field recovers
the original integrated fractional energy bound. -/
theorem integrated_fractionalEnergy_lt_top_of_memLp_gagliardo {d : ℕ}
    (s : ℝ) (I : Set ℝ) (D : Set (Space d)) (u : SpaceTime d → ℝ)
    (hG : MemLp (fun z : ℝ × Space d × Space d =>
      gagliardoDifference s (fun x => u (z.1, x)) z.2) 2
      (volume.restrict (I ×ˢ energyInteraction D univ))) :
    (∫⁻ t in I, fractionalEnergy s D univ (fun x => u (t, x))) < ∞ := by
  rw [← lintegral_spacetime_interaction_gagliardo_sq s I D u
    hG.aestronglyMeasurable]
  have hfin := (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top
    (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
    hG.aestronglyMeasurable).mp hG.eLpNorm_lt_top
  simpa only [ENNReal.toReal_ofNat, ENNReal.rpow_two] using hfin

end MathLeanDirichletHeatKernelBounds.Internal.Variational
