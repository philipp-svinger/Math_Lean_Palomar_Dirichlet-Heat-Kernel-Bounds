/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Hilbert.Triple
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.LocalEnergyPairing
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.BufferCutoffData
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.BufferCutoffFormIdentity
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.BallCutoffFarSource
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.LocalEnergyTailSections
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.UpperExteriorTimeFunctional
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.UpperKernelPairing
import Mathlib.Tactic.Linarith

/-! The full energy form of a function with local buffered energy and a
bounded weighted tail acts in the time-dependent dual of zero-exterior
tests. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace

private theorem buffered_form_sub_eq_pivot
    {d : ℕ} {s lower upper : ℝ} (hd : 0 < d)
    (hs : 0 < s) (hs₁ : s < 1) (hlower : 0 < lower) (hupper : lower ≤ upper)
    {t : ℝ} (D U : Set (Space d)) (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (hU : IsOpen U) (hDU : closure D ⊆ U)
    (δ : ℝ) (hδ : 0 < δ) (hSep : ∀ x ∈ D, ∀ y ∈ Uᶜ, δ ≤ ‖x - y‖)
    (K : Kernel d) (hK : IsEllipticKernel s lower upper K)
    (u : Space d → ℝ) (hu : MemLocalEnergy s D U u)
    (huM : AEMeasurable u (volume.restrict Uᶜ)) (huT : weightedTailNorm s u < ⊤)
    (hw : MemLocalEnergy s D univ (U.indicator u))
    (k : Lp ℝ 2 (volume.restrict D))
    (hk : (k : Space d → ℝ) =ᵐ[volume.restrict D]
      fun x => ∫ y in Uᶜ, u y * (K t x y).toReal)
    (p : HsZero d s D) :
    energyForm K t (U.indicator u) (Hs.toL2 s (p : Hs d s)) -
      energyForm K t u (Hs.toL2 s (p : Hs d s)) =
      (energyTriple hd s hs hs₁ D hD).pivotCLM k p := by
  let φ := energyTestRep p
  have hφ := energyTestRep_spec hD.measurableSet p
  have hZero : φ =ᵐ[volume.restrict Dᶜ] (0 : Space d → ℝ) :=
    ae_restrict_of_forall_mem hD.measurableSet.compl hφ.2.2
  have hRaw := localEnergy_testPair_integrable hd hs hK hlower hupper t D U
    hDb hD.measurableSet hU.measurableSet hDU δ hδ hSep u φ hu huM huT hφ.2.1 hZero
  have hPosU := hlower.le.trans hupper
  have hCut := localEnergy_supported_pair_integrable_upper D hD.measurableSet hPosU t
    (hK.1.comp (measurable_const.prodMk measurable_id))
    (fun x y hxy => (hK.2.2 t x y hxy).2) (U.indicator u) φ hw hφ.2.1 hZero
  have hIdentity := energyForm_buffer_cutoff_identity_of_integrable_pairings hK t
    D U hD.measurableSet hU.measurableSet (subset_closure.trans hDU) u φ hφ.2.2 hCut hRaw
  have hInner := domainL2_energyTest_pairing hD.measurableSet k
    (fun x => ∫ y in Uᶜ, u y * (K t x y).toReal) hk p
  have hCutRep := energyForm_congr_ae K t (EventuallyEq.rfl (f := U.indicator u)) hφ.1
  have hRawRep := energyForm_congr_ae K t (EventuallyEq.rfl (f := u)) hφ.1
  apply (congrArg₂ Sub.sub hCutRep hRawRep).symm.trans
  exact hIdentity.2.trans hInner.2.symm

private theorem buffered_separated_source_l2_exists
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ}
    (hs : 0 < s) (hlower : 0 < lower) (hupper : lower ≤ upper)
    (I : Set ℝ) (hI : (volume : Measure ℝ) I < ⊤)
    (D U : Set (Space d)) (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (hU : IsOpen U) (hDU : closure D ⊆ U)
    (K : Kernel d) (hK : IsEllipticKernel s lower upper K) (u : SpaceTime d → ℝ)
    (hu : AEStronglyMeasurable u (volume.restrict (I ×ˢ univ)))
    (hTail : (∫⁻ t in I, weightedTailNorm s (fun x => u (t, x))) < ⊤)
    (A : ℝ≥0∞) (hA : A < ⊤)
    (hWeight : ∀ᵐ t ∂(volume : Measure ℝ).restrict I, weightedTailNorm s (fun x => u (t, x)) ≤ A) :
    ∃ k : Lp (Lp ℝ 2 (volume.restrict D)) 2 (volume.restrict I),
      ∀ᵐ t ∂(volume : Measure ℝ).restrict I,
        (k t : Space d → ℝ) =ᵐ[volume.restrict D]
          (fun x => ∫ y in Uᶜ, u (t, y) * (K t x y).toReal) := by
  let μ := (volume : Measure ℝ).restrict I
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hI.ne
  have hPosU := hlower.le.trans hupper
  have hData := buffered_tailSource_bochnerL1 hd s hs D U hD hDb hU hDU
  let C : ℝ := Classical.choose hData
  have hC : 0 < C := (Classical.choose_spec hData).1
  have hSource := (Classical.choose_spec hData).2 I u K upper hK.1 hPosU
    (fun t x y hxy => (hK.2.2 t x y hxy).2) hu hTail
  let k : ℝ → Lp ℝ 2 (volume.restrict D) := Classical.choose hSource
  have hk := Classical.choose_spec hSource
  have hBound : ∀ᵐ t ∂μ, ‖k t‖ ≤ C * upper * Real.sqrt (volume D).toReal *
      (weightedTailNorm s (fun x => u (t, x))).toReal := hk.2.2.2.1
  let b : ℝ := C * upper * Real.sqrt (volume D).toReal * A.toReal
  have hkLp : MemLp k 2 μ := by
    apply MemLp.of_bound hk.1.aestronglyMeasurable b
    filter_upwards [hBound, hWeight] with t ht hwt
    exact ht.trans (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hA.ne hwt)
      (mul_nonneg (mul_nonneg hC.le hPosU) (Real.sqrt_nonneg _)))
  refine ⟨hkLp.toLp k, ?_⟩
  filter_upwards [hkLp.coeFn_toLp, hk.2.1] with t ht ht'
  have heq : ((hkLp.toLp k) t : Space d → ℝ) = (k t : Space d → ℝ) :=
    congrArg (fun q : Lp ℝ 2 (volume.restrict D) => (q : Space d → ℝ)) ht
  have hEq : ((hkLp.toLp k) t : Space d → ℝ) =ᵐ[volume.restrict D] (k t : Space d → ℝ) :=
    Eventually.of_forall (congrFun heq)
  exact hEq.trans ht'

private theorem interaction_cutoff_dual_exists
    {d : ℕ} {s lower upper : ℝ} (hUpper : 0 ≤ upper)
    (I : Set ℝ) (D : Set (Space d)) (hD : MeasurableSet D)
    (K : Kernel d) (hK : IsEllipticKernel s lower upper K) (w : SpaceTime d → ℝ)
    (hw : AEStronglyMeasurable w (volume.restrict (I ×ˢ univ)))
    (hwL2 : MemLp w 2 (volume.restrict (I ×ˢ D)))
    (hwE : (∫⁻ t in I, fractionalEnergy s D univ (fun x => w (t, x))) < ⊤) :
    ∃ L : Lp (HsZero d s D →L[ℝ] ℝ) 2 (volume.restrict I),
      ∀ᵐ t ∂(volume : Measure ℝ).restrict I, ∀ p : HsZero d s D,
        L t p = energyForm K t (fun x => w (t, x)) (Hs.toL2 s (p : Hs d s)) := by
  let : NormedAddCommGroup (HsZero d s D) := inferInstance
  let : InnerProductSpace ℝ (HsZero d s D) := inferInstance
  have hLift := interactionLift_timeFunctional_upper (s := s) (K := K) hUpper hK.1
    (fun t x y hxy => (hK.2.2 t x y hxy).2) I D hD w hw hwL2 hwE
  let L : Lp (HsZero d s D →L[ℝ] ℝ) 2 (volume.restrict I) := Classical.choose hLift
  refine ⟨L, ?_⟩
  exact (Classical.choose_spec (Classical.choose_spec hLift)).2.2.1.mono (fun _ ht => ht.1)

private theorem buffered_form_difference_ae
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hlower : 0 < lower) (hupper : lower ≤ upper)
    (I : Set ℝ) (D U : Set (Space d)) (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (hU : IsOpen U) (hDU : closure D ⊆ U)
    (K : Kernel d) (hK : IsEllipticKernel s lower upper K)
    (u w : SpaceTime d → ℝ)
    (hu : AEStronglyMeasurable u (volume.restrict (I ×ˢ univ)))
    (huL2 : MemLp u 2 (volume.restrict (I ×ˢ D)))
    (hE : (∫⁻ t in I, fractionalEnergy s D U (fun x => u (t, x))) < ⊤)
    (hTail : (∫⁻ t in I, weightedTailNorm s (fun x => u (t, x))) < ⊤)
    (hw : AEStronglyMeasurable w (volume.restrict (I ×ˢ univ)))
    (hwL2 : MemLp w 2 (volume.restrict (I ×ˢ D)))
    (hwE : (∫⁻ t in I, fractionalEnergy s D univ (fun x => w (t, x))) < ⊤)
    (hwTail : (∫⁻ t in I, weightedTailNorm s (fun x => w (t, x))) < ⊤)
    (hwSlice : ∀ t : ℝ, (fun x => w (t, x)) = U.indicator (fun x => u (t, x)))
    (k : Lp (Lp ℝ 2 (volume.restrict D)) 2 (volume.restrict I))
    (hkRep : ∀ᵐ t ∂(volume : Measure ℝ).restrict I, (k t : Space d → ℝ) =ᵐ[volume.restrict D]
      (fun x => ∫ y in Uᶜ, u (t, y) * (K t x y).toReal)) :
    ∀ᵐ t ∂(volume : Measure ℝ).restrict I, ∀ p : HsZero d s D,
      energyForm K t (fun x => w (t, x)) (Hs.toL2 s (p : Hs d s)) -
        energyForm K t (fun x => u (t, x)) (Hs.toL2 s (p : Hs d s)) =
          (energyTriple hd s hs hs₁ D hD).pivotCLM (k t) p := by
  have huSec := localEnergy_tail_ae s I D U u hu huL2 hE hTail
  have hwSec := localEnergy_tail_ae s I D univ w hw hwL2 hwE hwTail
  have hSepData := publicBuffer_separation (D := D) (U := U) hDb hU hDU
  let δ : ℝ := Classical.choose hSepData
  have hδ : 0 < δ := (Classical.choose_spec hSepData).1
  have hSep : ∀ x ∈ D, ∀ y ∈ Uᶜ, δ ≤ ‖x - y‖ := (Classical.choose_spec hSepData).2
  filter_upwards [huSec, hwSec, hkRep] with t hut hwt htReq
  intro p
  have hLocal : MemLocalEnergy s D U (fun x => u (t, x)) :=
    ⟨hut.1.aemeasurable.restrict, hut.2.1, hut.2.2.1⟩
  have hCut : MemLocalEnergy s D univ (fun x => w (t, x)) :=
    ⟨hwt.1.aemeasurable.restrict, hwt.2.1, hwt.2.2.1⟩
  have hCut' : MemLocalEnergy s D univ (U.indicator (fun x => u (t, x))) :=
    (congrArg (MemLocalEnergy s D univ) (hwSlice t)).mp hCut
  calc
    _ = energyForm K t (U.indicator (fun x => u (t, x))) (Hs.toL2 s (p : Hs d s)) -
        energyForm K t (fun x => u (t, x)) (Hs.toL2 s (p : Hs d s)) :=
      congrArg (fun g : Space d → ℝ => energyForm K t g (Hs.toL2 s (p : Hs d s)) -
        energyForm K t (fun x => u (t, x)) (Hs.toL2 s (p : Hs d s))) (hwSlice t)
    _ = _ := buffered_form_sub_eq_pivot hd hs hs₁ hlower hupper (t := t) D U hD hDb hU hDU
      δ hδ hSep K hK (fun x => u (t, x)) hLocal hut.1.aemeasurable.restrict hut.2.2.2 hCut'
      (k t) htReq p

private theorem subtract_pivot_lp_action
    {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [NormedSpace ℝ H] (μ : Measure ℝ)
    (T : H →L[ℝ] (V →L[ℝ] ℝ))
    (L : Lp (V →L[ℝ] ℝ) 2 μ) (k : Lp H 2 μ) :
    ∃ B : Lp (V →L[ℝ] ℝ) 2 μ,
      ∀ᵐ t ∂μ, ∀ p : V, B t p = L t p - T (k t) p := by
  let S : Lp (V →L[ℝ] ℝ) 2 μ := T.compLp k
  let B : Lp (V →L[ℝ] ℝ) 2 μ := L - S
  have hS : (S : ℝ → V →L[ℝ] ℝ) =ᵐ[μ] fun t => T (k t) :=
    T.coeFn_compLp k
  refine ⟨B, ?_⟩
  filter_upwards [Lp.coeFn_sub L S, hS] with t ht ht'
  intro p
  have h : B t = L t - T (k t) := ht.trans (congrArg (L t - ·) ht')
  exact congrArg (fun G : V →L[ℝ] ℝ => G p) h

private theorem raw_energy_dual_of_cutoff_and_source
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hlower : 0 < lower) (hupper : lower ≤ upper)
    (I : Set ℝ) (D U : Set (Space d)) (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (hU : IsOpen U) (hDU : closure D ⊆ U)
    (K : Kernel d) (hK : IsEllipticKernel s lower upper K)
    (u w : SpaceTime d → ℝ)
    (hu : AEStronglyMeasurable u (volume.restrict (I ×ˢ univ)))
    (huL2 : MemLp u 2 (volume.restrict (I ×ˢ D)))
    (hE : (∫⁻ t in I, fractionalEnergy s D U (fun x => u (t, x))) < ⊤)
    (hTail : (∫⁻ t in I, weightedTailNorm s (fun x => u (t, x))) < ⊤)
    (hw : AEStronglyMeasurable w (volume.restrict (I ×ˢ univ)))
    (hwL2 : MemLp w 2 (volume.restrict (I ×ˢ D)))
    (hwE : (∫⁻ t in I, fractionalEnergy s D univ (fun x => w (t, x))) < ⊤)
    (hwTail : (∫⁻ t in I, weightedTailNorm s (fun x => w (t, x))) < ⊤)
    (hwSlice : ∀ t : ℝ, (fun x => w (t, x)) = U.indicator (fun x => u (t, x)))
    (L : Lp (HsZero d s D →L[ℝ] ℝ) 2 (volume.restrict I))
    (hL : ∀ᵐ t ∂(volume : Measure ℝ).restrict I, ∀ p : HsZero d s D,
      L t p = energyForm K t (fun x => w (t, x)) (Hs.toL2 s (p : Hs d s)))
    (k : Lp (Lp ℝ 2 (volume.restrict D)) 2 (volume.restrict I))
    (hkRep : ∀ᵐ t ∂(volume : Measure ℝ).restrict I, (k t : Space d → ℝ) =ᵐ[volume.restrict D]
      (fun x => ∫ y in Uᶜ, u (t, y) * (K t x y).toReal)) :
    ∃ B : Lp (HsZero d s D →L[ℝ] ℝ) 2 (volume.restrict I),
      ∀ᵐ t ∂(volume : Measure ℝ).restrict I,
        ∀ p : HsZero d s D,
          B t p = energyForm K t (fun x => u (t, x)) (Hs.toL2 s (p : Hs d s)) := by
  let μ := (volume : Measure ℝ).restrict I
  let T := energyTriple hd s hs hs₁ D hD
  have hForm := buffered_form_difference_ae hd hs hs₁ hlower hupper I D U hD hDb hU hDU
    K hK u w hu huL2 hE hTail hw hwL2 hwE hwTail hwSlice k hkRep
  have hBData := subtract_pivot_lp_action μ T.pivotCLM L k
  refine hBData.elim fun B hB => ⟨B, ?_⟩
  filter_upwards [hB, hL, hForm] with t ht hLt hFt
  intro p
  calc
    _ = L t p - T.pivotCLM (k t) p := ht p
    _ = energyForm K t (fun x => w (t, x)) (Hs.toL2 s (p : Hs d s)) -
        T.pivotCLM (k t) p := congrArg (· - T.pivotCLM (k t) p) (hLt p)
    _ = _ := by linarith only [hFt p]

/-- Produce an actual L²-in-time dual representative of the raw form.
The tail correction removes the literal buffer cutoff, and every
spatial form uses the original solution. -/
theorem buffered_raw_energyForm_l2_dual_exists
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hlower : 0 < lower) (hupper : lower ≤ upper)
    (I : Set ℝ) (hI : (volume : Measure ℝ) I < ⊤)
    (D U : Set (Space d)) (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (hU : IsOpen U) (hDU : closure D ⊆ U)
    (K : Kernel d) (hK : IsEllipticKernel s lower upper K)
    (u : SpaceTime d → ℝ)
    (hu : AEStronglyMeasurable u (volume.restrict (I ×ˢ univ)))
    (huL2 : MemLp u 2 (volume.restrict (I ×ˢ D)))
    (hE : (∫⁻ t in I, fractionalEnergy s D U (fun x => u (t, x))) < ⊤)
    (A : ℝ≥0∞) (hA : A < ⊤)
    (hWeight : ∀ᵐ t ∂(volume : Measure ℝ).restrict I,
      weightedTailNorm s (fun x => u (t, x)) ≤ A) :
    ∃ B : Lp (HsZero d s D →L[ℝ] ℝ) 2 (volume.restrict I),
      ∀ᵐ t ∂(volume : Measure ℝ).restrict I,
        ∀ p : HsZero d s D,
          B t p = energyForm K t (fun x => u (t, x)) (Hs.toL2 s (p : Hs d s)) := by
  classical
  have hTail : (∫⁻ t in I, weightedTailNorm s (fun x => u (t, x))) < ⊤ :=
    (lintegral_mono_ae hWeight).trans_lt
      (by rw [lintegral_const, Measure.restrict_apply_univ]; exact ENNReal.mul_lt_top hA hI)
  let w : SpaceTime d → ℝ := (univ ×ˢ U).indicator u
  have hBuffered := bufferCutoff_data_of_localEnergy_tail
    (I := I) (D := D) (U := U) hd hs hD hDb hU hDU u hu huL2 hE hTail
  have hw : AEStronglyMeasurable w (volume.restrict (I ×ˢ univ)) := hBuffered.1
  have hwL2 : MemLp w 2 (volume.restrict (I ×ˢ D)) := hBuffered.2.1
  have hwE : (∫⁻ t in I, fractionalEnergy s D univ (fun x => w (t, x))) < ⊤ := hBuffered.2.2.1
  have hwTail : (∫⁻ t in I, weightedTailNorm s (fun x => w (t, x))) < ⊤ := hBuffered.2.2.2.1
  have hLData := interaction_cutoff_dual_exists (hlower.le.trans hupper)
    I D hD.measurableSet K hK w hw hwL2 hwE
  have hKData := buffered_separated_source_l2_exists hd hs hlower hupper I hI
    D U hD hDb hU hDU K hK u hu hTail A hA hWeight
  have hwSlice (t : ℝ) : (fun x => w (t, x)) = U.indicator (fun x => u (t, x)) := by
    funext x
    by_cases hx : x ∈ U <;> simp [w, hx]
  exact hLData.elim fun L hL => hKData.elim fun k hkRep =>
    raw_energy_dual_of_cutoff_and_source hd hs hs₁ hlower hupper I D U hD hDb hU hDU
      K hK u w hu huL2 hE hTail hw hwL2 hwE hwTail hwSlice L hL k hkRep

end MathLeanDirichletHeatKernelBounds.Internal.Variational
