/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.BufferCutoffTensorEquation
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.BufferedInteractionCutoff
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.UpperKernelPairing
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.LocalEnergyPairing

/-! Truncating a nonnegative stationary supersolution outside the comparison
buffer preserves its inequality and gives full interaction energy. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Metric Set Variational
open scoped ENNReal

/-- Exterior truncation adds a nonnegative kernel integral in the actual
spatial weak form. The cut profile has full interaction energy on the cap. -/
theorem stationary_nonnegative_ball_cutoff_supersolution
    {d : ℕ} (hd : 0 < d) {s lower upper R c : ℝ} (hs : 0 < s)
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (D : Set (Space d)) (hD : IsOpen D) (hDU : closure D ⊆ ball 0 R)
    (K₀ : Space d → Space d → ℝ≥0∞)
    (hK : IsEllipticKernel s lower upper (fun _ : ℝ => K₀))
    (u : Space d → ℝ) (hu : Continuous u) (huNonneg : ∀ x, 0 ≤ u x)
    (huLocal : MemLocalEnergy s (ball (0 : Space d) R) (ball 0 R) u)
    (huTail : weightedTailNorm s u < ∞)
    (huForm : ∀ p : HsZero d s D,
      (0 : Space d → ℝ) ≤ᵐ[volume] (Hs.toL2 s (p : Hs d s) : Space d → ℝ) →
      c * (∫ x in D, Hs.toL2 s (p : Hs d s) x) ≤
        energyForm (fun _ : ℝ => K₀) 0 u (Hs.toL2 s (p : Hs d s))) :
    let w : Space d → ℝ := (ball 0 R).indicator u
    Measurable w ∧ (∀ x, 0 ≤ w x) ∧ MemLocalEnergy s D univ w ∧
      weightedTailNorm s w < ∞ ∧
      ∀ p : HsZero d s D,
        (0 : Space d → ℝ) ≤ᵐ[volume] (Hs.toL2 s (p : Hs d s) : Space d → ℝ) →
        c * (∫ x in D, Hs.toL2 s (p : Hs d s) x) ≤
          energyForm (fun _ : ℝ => K₀) 0 w (Hs.toL2 s (p : Hs d s)) := by
  let U := ball (0 : Space d) R
  let w := U.indicator u
  have hDsub : D ⊆ U := subset_closure.trans hDU
  have hbD : Bornology.IsBounded D := isBounded_ball.subset hDsub
  have hw : Measurable w := hu.measurable.indicator measurableSet_ball
  have hwNonneg (x : Space d) : 0 ≤ w x := by
    by_cases hx : x ∈ U
    · rw [show w x = u x from indicator_of_mem hx _]
      exact huNonneg x
    · rw [show w x = 0 from indicator_of_notMem hx _]
  have hEq : w =ᵐ[(volume : Measure (Space d)).restrict U] u := by
    filter_upwards [ae_restrict_mem (measurableSet_ball : MeasurableSet U)] with x hx
    exact indicator_of_mem hx _
  have hL2 : MemLp u 2 ((volume : Measure (Space d)).restrict D) :=
    huLocal.2.1.mono_measure (Measure.restrict_mono_set volume hDsub)
  have hwL2 : MemLp w 2 ((volume : Measure (Space d)).restrict D) :=
    hL2.ae_eq (ae_restrict_of_ae_restrict_of_subset hDsub hEq.symm)
  have hLocalFinite : fractionalEnergy s D U u < ∞ :=
    (fractionalEnergy_mono s u hDsub Subset.rfl).trans_lt huLocal.2.2
  obtain ⟨δ, hδ, hSep⟩ := publicBuffer_separation hbD isOpen_ball hDU
  obtain ⟨A, _, hBound⟩ := bufferSupported_interactionEnergy_bound hd hs hD.measurableSet
    (measurableSet_ball : MeasurableSet U) hDsub hδ hSep
  have hBound' := hBound w hwL2 (fun x hx => indicator_of_notMem hx _)
  rw [fractionalEnergy_congr_ae_restrict s D U hEq] at hBound'
  have hMass : (∫⁻ x in D, ENNReal.ofReal (w x ^ 2)) < ∞ := by
    have hi := hwL2.integrable_sq
    exact lt_top_iff_ne_top.mpr ((lintegral_ofReal_ne_top_iff_integrable
      hi.aestronglyMeasurable (Eventually.of_forall fun x => sq_nonneg (w x))).mpr hi)
  have hwLocal : MemLocalEnergy s D univ w :=
    ⟨hw.aemeasurable, hwL2, hBound'.trans_lt (ENNReal.add_lt_top.mpr
      ⟨hLocalFinite, ENNReal.mul_lt_top ENNReal.ofReal_lt_top hMass⟩)⟩
  have hwTail : weightedTailNorm s w < ∞ := by
    apply lt_of_le_of_lt _ huTail
    unfold weightedTailNorm
    apply lintegral_mono
    intro x
    dsimp only
    by_cases hx : x ∈ U
    · rw [show w x = u x from indicator_of_mem hx _]
    · rw [show w x = 0 from indicator_of_notMem hx _, abs_zero, zero_div, ENNReal.ofReal_zero]
      exact bot_le
  refine ⟨hw, hwNonneg, hwLocal, hwTail, ?_⟩
  intro p hp
  let q := energyTestRep p
  have hq := energyTestRep_spec hD.measurableSet p
  have hqZero : q =ᵐ[(volume : Measure (Space d)).restrict Dᶜ] 0 :=
    ae_restrict_of_forall_mem hD.measurableSet.compl hq.2.2
  have hqNonneg : ∀ᵐ x ∂(volume : Measure (Space d)).restrict D, 0 ≤ q x := by
    apply ae_restrict_of_ae
    filter_upwards [hq.1, hp] with x hx hpx
    change 0 ≤ energyTestRep p x
    rw [hx]
    exact hpx
  have hLoc : MemLocalEnergy s D U u := ⟨hu.measurable.aemeasurable.restrict, hL2, hLocalFinite⟩
  have hRaw := localEnergy_testPair_integrable hd hs hK hlower hupper 0 D U hbD hD.measurableSet
    measurableSet_ball hDU δ hδ hSep u q hLoc
    hu.measurable.aemeasurable.restrict huTail hq.2.1 hqZero
  have hCut := localEnergy_supported_pair_integrable_upper
    (K := fun _ : ℝ => K₀) D hD.measurableSet
    (hlower.le.trans hupper) 0 (hK.1.comp ((measurable_const (a := (0 : ℝ))).prodMk measurable_id))
    (fun x y hxy => (hK.2.2 0 x y hxy).2) w q hwLocal hq.2.1 hqZero
  have hIdentity := (energyForm_buffer_cutoff_identity_of_integrable_pairings hK 0 D U
    hD.measurableSet measurableSet_ball hDsub u q hq.2.2 hCut hRaw).2
  have hNonneg : 0 ≤ ∫ x in D, (∫ y in Uᶜ, u y * (K₀ x y).toReal) * q x := by
    apply integral_nonneg_of_ae
    filter_upwards [hqNonneg] with x hx
    exact mul_nonneg (integral_nonneg (fun y => mul_nonneg (huNonneg y) ENNReal.toReal_nonneg)) hx
  have hOrder : energyForm (fun _ : ℝ => K₀) 0 u q ≤ energyForm (fun _ : ℝ => K₀) 0 w q :=
    sub_nonneg.mp (hIdentity.symm ▸ hNonneg)
  have hUForm := energyForm_congr_ae (fun _ : ℝ => K₀) 0 EventuallyEq.rfl hq.1
    (v := u) (v' := u)
  have hWForm := energyForm_congr_ae (fun _ : ℝ => K₀) 0 EventuallyEq.rfl hq.1
    (v := w) (v' := w)
  exact (huForm p hp).trans (hUForm.symm.trans_le (hOrder.trans_eq hWForm))

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic
