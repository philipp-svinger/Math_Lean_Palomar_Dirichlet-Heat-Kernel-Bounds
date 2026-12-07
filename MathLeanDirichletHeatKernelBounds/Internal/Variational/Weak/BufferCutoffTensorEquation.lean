/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.BufferCutoffFormIdentity
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.BufferCutoffData
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.PublicTests
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.PublicBridge
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.LocalEnergyTailSections
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.UpperKernelPairing
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.InteractionTimePairing
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.BallCutoffFarSource
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.MixedL2Embedding

/-! The actual tensor equation after cutting off an original public solution
beyond its buffer. The far correction is constructed in L¹_t L²(D). -/

@[expose] public section
noncomputable section
namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set Filter
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ENNReal ContDiff InnerProductSpace

private theorem bufferCutoffTensor_form_const_mul_right {d : ℕ} (K : Kernel d) (t c : ℝ)
    (u w : Space d → ℝ) :
    energyForm K t u (fun x => c * w x) = c * energyForm K t u w := by
  unfold energyForm
  have hinner (x : Space d) :
      (∫ y, (u x - u y) * (c * w x - c * w y) * (K t x y).toReal) =
        c * ∫ y, (u x - u y) * (w x - w y) * (K t x y).toReal := by
    calc
      _ = ∫ y, c * ((u x - u y) * (w x - w y) * (K t x y).toReal) := by
        apply integral_congr_ae
        filter_upwards [] with y
        ring
      _ = _ := integral_const_mul _ _
  have houter :
      (fun x => ∫ y, (u x - u y) * (c * w x - c * w y) * (K t x y).toReal) =
        fun x => c * ∫ y, (u x - u y) * (w x - w y) * (K t x y).toReal :=
    funext hinner
  rw [houter, integral_const_mul]
  ring

/-- The literal buffer cutoff of an original public solution has full
interaction energy and an actual tensor equation with the positive far-field
correction. All spatial pairing integrabilities and the Bochner source are
derived; no trace, mixed forcing norm or full original energy is assumed. -/
theorem publicWeak_bufferCutoff_tensor_equation
    {d : ℕ} (hd : 0 < d) {s lambda Lambda a b : ℝ} (hs : 0 < s)
    {D U : Set (Space d)} {K : Kernel d} {u f : SpaceTime d → ℝ}
    (hu : IsWeakSolution s K (Ioo a b) D u f)
    (hU : IsOpen U) (hDU : closure D ⊆ U)
    (hE : (∫⁻ t in Ioo a b, fractionalEnergy s D U (fun x => u (t, x))) < (∞ : ℝ≥0∞))
    (hK : IsEllipticKernel s lambda Lambda K)
    (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda) :
    let w : SpaceTime d → ℝ := (univ ×ˢ U).indicator u
    AEStronglyMeasurable w (volume.restrict (Ioo a b ×ˢ univ)) ∧
      MemLp w 2 (volume.restrict (Ioo a b ×ˢ D)) ∧
      (∫⁻ t in Ioo a b, fractionalEnergy s D univ (fun x => w (t, x))) < (∞ : ℝ≥0∞) ∧
      (∫⁻ t in Ioo a b, weightedTailNorm s (fun x => w (t, x))) < (∞ : ℝ≥0∞) ∧
      ∃ k : ℝ → Lp ℝ 2 (volume.restrict D),
        Integrable k (volume.restrict (Ioo a b)) ∧
        (∀ᵐ t ∂volume.restrict (Ioo a b),
          (k t : Space d → ℝ) =ᵐ[volume.restrict D]
            (fun x => ∫ y in Uᶜ, u (t, y) * (K t x y).toReal)) ∧
        (∀ᵐ t ∂volume.restrict (Ioo a b), ∀ v : HsZero d s D,
          energyForm K t (fun x => w (t, x)) (energyTestRep v) -
            energyForm K t (fun x => u (t, x)) (energyTestRep v) =
              ⟪k t, HsZero.toL2Domain s D v⟫_ℝ) ∧
        ∀ (η : ℝ → ℝ), ContDiff ℝ ∞ η → HasCompactSupport η →
          tsupport η ⊆ Ioo a b → ∀ v : HsZero d s D,
          -(∫ t in Ioo a b, deriv η t * ∫ x in D, w (t, x) * energyTestRep v x) +
            (∫ t in Ioo a b, η t * energyForm K t (fun x => w (t, x))
              (energyTestRep v)) =
            (∫ t in Ioo a b, η t * ⟪k t, HsZero.toL2Domain s D v⟫_ℝ) +
              ∫ t in Ioo a b, η t * ∫ x in D, f (t, x) * energyTestRep v x := by
  classical
  let I : Set ℝ := Ioo a b
  let w : SpaceTime d → ℝ := (univ ×ˢ U).indicator u
  have hD := hu.2.1
  have hbD := hu.2.2.1
  have hum := hu.2.2.2.1
  have huL2 : MemLp u 2 (volume.restrict (I ×ˢ D)) :=
    memLp_two_of_finite_mixedLpNorm 2 2 le_rfl le_rfl I measure_Ioo_lt_top
      D hbD.measure_lt_top u
      (hum.mono_measure (Measure.restrict_mono
        (prod_mono_right (subset_univ D)) le_rfl)) hu.2.2.2.2.2.2.1
  have huTail := hu.2.2.2.2.2.2.2.2.1
  obtain ⟨hwm, hwL2, hwE, hwTail, hwD⟩ :=
    bufferCutoff_data_of_localEnergy_tail hd hs hD hbD hU hDU u hum huL2 hE huTail
  have hnonneg : 0 ≤ Lambda := hlambda.le.trans hLambda
  have hupper := fun t x y hxy => (hK.2.2 t x y hxy).2
  obtain ⟨C, hC, hsource⟩ := buffered_tailSource_bochnerL1 hd s hs D U hD hbD hU hDU
  obtain ⟨k, hk, hkRep, _, _, _⟩ := hsource I u K Lambda hK.1 hnonneg hupper hum huTail
  have huSections := localEnergy_tail_ae s I D U u hum huL2 hE huTail
  have hwSections := localEnergy_tail_ae s I D univ w hwm hwL2 hwE hwTail
  obtain ⟨δ, hδ, hsep⟩ := publicBuffer_separation hbD hU hDU
  have hwSlice (t : ℝ) : (fun x => w (t, x)) = U.indicator (fun x => u (t, x)) := by
    funext x
    by_cases hx : x ∈ U <;> simp [w, hx]
  have hform : ∀ᵐ t ∂volume.restrict I, ∀ v : HsZero d s D,
      energyForm K t (fun x => w (t, x)) (energyTestRep v) -
        energyForm K t (fun x => u (t, x)) (energyTestRep v) =
          ⟪k t, HsZero.toL2Domain s D v⟫_ℝ := by
    filter_upwards [huSections, hwSections, hkRep] with t hut hwt hkt
    intro v
    have hv := energyTestRep_spec hD.measurableSet v
    have hvzero : energyTestRep v =ᵐ[volume.restrict Dᶜ] (0 : Space d → ℝ) :=
      ae_restrict_of_forall_mem hD.measurableSet.compl hv.2.2
    have hraw := localEnergy_testPair_integrable hd hs hK hlambda hLambda t D U
      hbD hD.measurableSet hU.measurableSet hDU δ hδ hsep
      (fun x => u (t, x)) (energyTestRep v)
      ⟨hut.1.aemeasurable.restrict, hut.2.1, hut.2.2.1⟩
      hut.1.aemeasurable.restrict hut.2.2.2 hv.2.1 hvzero
    have hwlocal : MemLocalEnergy s D univ (fun x => w (t, x)) :=
      ⟨hwt.1.aemeasurable.restrict, hwt.2.1, hwt.2.2.1⟩
    have hcut := localEnergy_supported_pair_integrable_upper D hD.measurableSet hnonneg t
      (hK.1.comp (measurable_const.prodMk measurable_id))
      (hupper t) (fun x => w (t, x)) (energyTestRep v) hwlocal hv.2.1 hvzero
    have hidentity := energyForm_buffer_cutoff_identity_of_integrable_pairings hK t
      D U hD.measurableSet hU.measurableSet (subset_closure.trans hDU)
      (fun x => u (t, x)) (energyTestRep v) hv.2.2 (by rwa [← hwSlice t]) hraw
    have hpair := domainL2_energyTest_pairing hD.measurableSet (k t)
      (fun x => ∫ y in Uᶜ, u (t, y) * (K t x y).toReal) hkt v
    rw [hwSlice t]
    exact hidentity.2.trans hpair.2.symm
  refine ⟨hwm, hwL2, hwE, hwTail, k, hk, hkRep, hform, ?_⟩
  intro η hη hc hηI v
  have htest := energyTensor_isWeakTestFunction hD.measurableSet hbD I v η hη hc hηI
  have hOriginal := hu.2.2.2.2.2.2.2.2.2 _ _ htest
  have hrawTime := (energyForm_integrable_of_fullPair (K := K) (I := I) (u := u)
    (v := fun z => η z.1 * energyTestRep v z.2) hOriginal.2.2.1).1
  have hcutTime := (interaction_pair_time_energyForm (u := w)
    (p := fun z => η z.1 * energyTestRep v z.2) hD.measurableSet hnonneg
    hK.1 hupper hwm htest.1.1.aestronglyMeasurable hwE htest.2.2.2.2 htest.2.1).1
  simp_rw [bufferCutoffTensor_form_const_mul_right] at hrawTime hcutTime
  have hFarIntegral :
      (∫ t in I, η t * energyForm K t (fun x => w (t, x)) (energyTestRep v)) -
        (∫ t in I, η t * energyForm K t (fun x => u (t, x)) (energyTestRep v)) =
        ∫ t in I, η t * ⟪k t, HsZero.toL2Domain s D v⟫_ℝ := by
    rw [← integral_sub hcutTime hrawTime]
    apply integral_congr_ae
    filter_upwards [hform] with t ht
    rw [← mul_sub, ht v]
  have hTimeEq :
      (∫ t in I, deriv η t * ∫ x in D, w (t, x) * energyTestRep v x) =
        ∫ t in I, deriv η t * ∫ x in D, u (t, x) * energyTestRep v x := by
    apply integral_congr_ae
    filter_upwards [] with t
    congr 1
    apply setIntegral_congr_fun hD.measurableSet
    intro x hx
    exact congrArg (fun r : ℝ => r * energyTestRep v x) (hwD t x hx)
  have hEquation := publicWeak_tensor_identity hu v η hη hc hηI
  rw [hTimeEq]
  linarith only [hFarIntegral, hEquation]

end MathLeanDirichletHeatKernelBounds.Internal.Variational
