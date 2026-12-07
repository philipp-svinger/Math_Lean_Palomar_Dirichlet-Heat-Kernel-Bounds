/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Interface.Definitions
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Tactic.Ring

/-!
An exact symmetric-difference pairing under absolute joint first-difference
integrability. Intended for a positive symmetric jump cutoff. This does not
assert the integrability premise for an untruncated singular kernel.
-/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open MeasureTheory

variable {d : ℕ}

/-- An even displacement density converts the unhalved difference pairing into
the second-difference pairing. Both joint integrability conclusions, almost
everywhere inner-section integrability, and outer-integral integrability are
produced from the single absolute joint first-difference premise.

For a singular kernel the premise must be proved after a positive jump cutoff;
this theorem supplies no principal-value or cutoff-removal assertion. -/
theorem symmetricDifference_pairing_of_integrable
    (u phi j : Space d → ℝ) (hj : ∀ h, j (-h) = j h)
    (hP : Integrable
      (fun z : Space d × Space d =>
        u z.1 * (phi z.1 - phi (z.1 + z.2)) * j z.2)
      ((volume : Measure (Space d)).prod volume)) :
    Integrable
        (fun z : Space d × Space d =>
          (u z.1 - u (z.1 + z.2)) * (phi z.1 - phi (z.1 + z.2)) * j z.2)
        ((volume : Measure (Space d)).prod volume) ∧
      Integrable
        (fun z : Space d × Space d =>
          u z.1 * (2 * phi z.1 - phi (z.1 + z.2) - phi (z.1 - z.2)) * j z.2)
        ((volume : Measure (Space d)).prod volume) ∧
      (∀ᵐ x : Space d ∂volume, Integrable
        (fun h => (u x - u (x + h)) * (phi x - phi (x + h)) * j h) volume) ∧
      (∀ᵐ x : Space d ∂volume, Integrable
        (fun h => u x * (2 * phi x - phi (x + h) - phi (x - h)) * j h) volume) ∧
      Integrable
        (fun x : Space d => ∫ h : Space d,
          (u x - u (x + h)) * (phi x - phi (x + h)) * j h) volume ∧
      Integrable
        (fun x : Space d => ∫ h : Space d,
          u x * (2 * phi x - phi (x + h) - phi (x - h)) * j h) volume ∧
      (∫ x : Space d, ∫ h : Space d,
          (u x - u (x + h)) * (phi x - phi (x + h)) * j h) =
        ∫ x : Space d, ∫ h : Space d,
          u x * (2 * phi x - phi (x + h) - phi (x - h)) * j h := by
  let μ : Measure (Space d) := volume
  let P : Space d × Space d → ℝ :=
    fun z => u z.1 * (phi z.1 - phi (z.1 + z.2)) * j z.2
  let E : Space d × Space d → ℝ := fun z =>
    (u z.1 - u (z.1 + z.2)) * (phi z.1 - phi (z.1 + z.2)) * j z.2
  let Q : Space d × Space d → ℝ := fun z =>
    u z.1 * (2 * phi z.1 - phi (z.1 + z.2) - phi (z.1 - z.2)) * j z.2
  let T : Space d × Space d → Space d × Space d := fun z => (z.1 + z.2, -z.2)
  let R : Space d × Space d → Space d × Space d := fun z => (z.1, -z.2)
  have hT : MeasurePreserving T (μ.prod μ) (μ.prod μ) := by
    exact (measurePreserving_add_prod_neg μ μ).comp Measure.measurePreserving_swap
  have hR : MeasurePreserving R (μ.prod μ) (μ.prod μ) := by
    exact (MeasurePreserving.id μ).prod (Measure.measurePreserving_neg μ)
  have hP' : Integrable P (μ.prod μ) := hP
  have hPT : Integrable (fun z => P (T z)) (μ.prod μ) :=
    hT.integrable_comp_of_integrable hP'
  have hPR : Integrable (fun z => P (R z)) (μ.prod μ) :=
    hR.integrable_comp_of_integrable hP'
  have htransport (f : Space d × Space d → Space d × Space d)
      (hf : MeasurePreserving f (μ.prod μ) (μ.prod μ)) :
      (∫ z, P (f z) ∂μ.prod μ) = ∫ z, P z ∂μ.prod μ := by
    have hm : AEStronglyMeasurable P (Measure.map f (μ.prod μ)) := by
      rw [hf.map_eq]
      exact hP'.aestronglyMeasurable
    have hi := (integral_map hf.measurable.aemeasurable hm).symm
    simpa only [hf.map_eq] using hi
  have hEeq : E = fun z => P z + P (T z) := by
    funext z
    dsimp [E, P, T]
    simp only [hj, add_assoc, add_neg_cancel, add_zero]
    ring
  have hQeq : Q = fun z => P z + P (R z) := by
    funext z
    dsimp [Q, P, R]
    simp only [hj, sub_eq_add_neg]
    ring
  have hE : Integrable E (μ.prod μ) := by
    rw [hEeq]
    exact hP'.add hPT
  have hQ : Integrable Q (μ.prod μ) := by
    rw [hQeq]
    exact hP'.add hPR
  have hEQ : (∫ z, E z ∂μ.prod μ) = ∫ z, Q z ∂μ.prod μ := by
    rw [hEeq, hQeq, integral_add hP' hPT, integral_add hP' hPR,
      htransport T hT, htransport R hR]
  refine ⟨hE, hQ, hE.prod_right_ae, hQ.prod_right_ae,
    hE.integral_prod_left, hQ.integral_prod_left, ?_⟩
  change (∫ x, ∫ h, E (x, h) ∂μ ∂μ) = ∫ x, ∫ h, Q (x, h) ∂μ ∂μ
  rw [← integral_prod E hE, ← integral_prod Q hQ]
  exact hEQ

end MathLeanDirichletHeatKernelBounds.Internal
