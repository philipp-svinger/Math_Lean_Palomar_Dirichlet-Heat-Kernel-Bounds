/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Interface.Definitions
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.ZeroExteriorSpace
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.BufferedRawFormTimeFunctional
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.BufferedPublicTensorTesting
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.BufferedExteriorTriple
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.InteractionPublicPairing
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.BufferCutoffData
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.L2SlicePath

/-! The public homogeneous equation from its buffered energy tensor identities. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open Filter MeasureTheory Set
open scoped ContDiff ENNReal

/-- Upgrade the actual buffered equation against energy tensors to the
frozen weak solution predicate, including absolute physical pair integrability. -/
theorem buffered_isWeakSolution_of_tensor
    {d : ℕ} (hd : 0 < d) {s lower upper a b : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hlower : 0 < lower) (hupper : lower ≤ upper)
    (hab : a < b) (D U : Set (Space d)) (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (hU : IsOpen U) (hDU : closure D ⊆ U)
    (K : Kernel d) (hK : IsEllipticKernel s lower upper K) (u : SpaceTime d → ℝ) :
    let I := Ioo a b
    AEStronglyMeasurable u (volume.restrict (I ×ˢ univ)) →
    MemLp u 2 (volume.restrict (I ×ˢ D)) →
    mixedLpNorm ∞ 2 I D u < ⊤ → mixedLpNorm 2 2 I D u < ⊤ →
    (∫⁻ t in I, fractionalEnergy s D U (fun x => u (t, x))) < ⊤ →
    (∫⁻ t in I, weightedTailNorm s (fun x => u (t, x))) < ⊤ →
    ∀ A : ℝ≥0∞, A < ⊤ →
    (∀ᵐ t ∂(volume : Measure ℝ).restrict I, weightedTailNorm s (fun x => u (t, x)) ≤ A) →
    (∀ (η : ℝ → ℝ), ContDiff ℝ ∞ η → HasCompactSupport η → tsupport η ⊆ I →
      ∀ p : HsZero d s D,
        -(∫ t in I, deriv η t * ∫ x in D, u (t, x) * Hs.toL2 s (p : Hs d s) x) +
          (∫ t in I, η t * energyForm K t (fun x => u (t, x)) (Hs.toL2 s (p : Hs d s))) = 0) →
    IsWeakSolution s K I D u 0 := by
  classical
  intro I hu huL2 huInf hu₂ hE hTail A hA hWeight hTensor
  have hI : (volume : Measure ℝ) I < ⊤ := measure_Ioo_lt_top
  have huProd := huL2
  rw [spacetime_restrict_eq_prod] at huProd
  obtain ⟨P, hP⟩ := exists_l2SlicePath_of_memLp (volume.restrict I) (volume.restrict D) u huProd
  obtain ⟨B, hB⟩ := buffered_raw_energyForm_l2_dual_exists hd hs hs₁ hlower hupper
    I hI D U hD hDb hU hDU K hK u hu huL2 hE A hA hWeight
  let w : SpaceTime d → ℝ := (univ ×ˢ U).indicator u
  have hCut := bufferCutoff_data_of_localEnergy_tail
    (I := I) (D := D) (U := U) hd hs hD hDb hU hDU u hu huL2 hE hTail
  have hw : AEStronglyMeasurable w (volume.restrict (I ×ˢ univ)) := hCut.1
  have hwE : (∫⁻ t in I, fractionalEnergy s D univ (fun x => w (t, x))) < ⊤ := hCut.2.2.1
  have hUpp : ∀ t x y, x ≠ y → K t x y ≤
      ENNReal.ofReal (upper / ‖x - y‖ ^ ((d : ℝ) + 2 * s)) :=
    fun t x y hxy => (hK.2.2 t x y hxy).2
  have hPos := hlower.le.trans hupper
  let : IsFiniteMeasure ((volume : Measure (SpaceTime d)).restrict (I ×ˢ D)) := by
    let : IsFiniteMeasure ((volume : Measure ℝ).restrict I) :=
      isFiniteMeasure_restrict.mpr hI.ne
    let : IsFiniteMeasure ((volume : Measure (Space d)).restrict D) :=
      isFiniteMeasure_restrict.mpr hDb.measure_lt_top.ne
    rw [spacetime_restrict_eq_prod]
    infer_instance
  obtain ⟨δ, hδ, hSep⟩ := publicBuffer_separation hDb hU hDU
  refine ⟨isOpen_Ioo, hD, hDb, hu, aestronglyMeasurable_zero, huInf, hu₂,
    ⟨U, hU, hDU, hE⟩, hTail, ?_⟩
  intro φ φt hφ
  have hφD : Integrable φ (volume.restrict (I ×ˢ D)) := by
    have hSub := Measure.restrict_mono (μ := (volume : Measure (SpaceTime d)))
      (prod_mono_right (subset_univ D) : I ×ˢ D ⊆ I ×ˢ univ) le_rfl
    exact memLp_one_iff_integrable.mp
      ((hφ.1.1.mono_measure hSub).mono_exponent (by norm_num : (1 : ℝ≥0∞) ≤ 2))
  have hForward := buffered_exterior_cross_integrable hd hs hPos I D U
    hDb hD.measurableSet hU.measurableSet δ hδ hSep K hK.1 hUpp u φ hu hφD A hA hWeight
  have hCutPair := publicTest_interactionFullPair_integrable hD.measurableSet hPos hK.1 hUpp hw
    hwE hφ
  have hwSlice (t : ℝ) : (fun x => w (t, x)) = U.indicator (fun x => u (t, x)) := by
    funext x
    by_cases hx : x ∈ U <;> simp [w, hx]
  have hCutForm : Integrable (fun z : ℝ × Space d × Space d =>
      energyIntegrand K z.1 (U.indicator (fun x => u (z.1, x)))
        (fun x => φ (z.1, x)) z.2) (volume.restrict (I ×ˢ univ)) := by
    apply hCutPair.congr
    filter_upwards [] with z
    change energyIntegrand K z.1 (fun x => w (z.1, x)) (fun x => φ (z.1, x)) z.2 = _
    exact congrArg (fun w : Space d → ℝ =>
      energyIntegrand K z.1 w (fun x => φ (z.1, x)) z.2) (hwSlice z.1)
  have hRawPair := buffered_raw_triple_integrable_of_cross I D U hD.measurableSet
    hU.measurableSet (subset_closure.trans hDU) K hK u φ hφ.2.1 hCutForm hForward
  have hEq := buffered_public_identity_of_tensor hd hs hs₁ hab D hD hDb
    K u P B hP hB hTensor φ φt hφ
  refine ⟨(publicTest_l2Pair_integrable huL2 (MemLp.zero) hφ).1, ?_, hRawPair, ?_⟩
  · simp only [Pi.zero_apply, zero_mul, integrable_fun_zero]
  · simpa only [Pi.zero_apply, zero_mul, integral_zero] using hEq

end MathLeanDirichletHeatKernelBounds.Internal.Variational
