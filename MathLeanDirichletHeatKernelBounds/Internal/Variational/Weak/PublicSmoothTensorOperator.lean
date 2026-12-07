/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.PublicTests
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.LocalSmoothKernelIdentity
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.MixedL2Embedding
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.EnergyTailScaling
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Tactic.Ring

/-! The public weak equation tested against an actual smooth time-space
tensor, with the symmetric operator acting on its spatial factor. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open Filter MeasureTheory Metric Set
open scoped ENNReal ContDiff

/-- The actual buffer in the public weak class gives the local energy and
weighted tail of almost every spatial section on a finite time strip. -/
theorem publicWeak_ae_spatial_buffered_energy
    {d : ℕ} {s : ℝ} {K : Kernel d} {I : Set ℝ} {D : Set (Space d)}
    (hI : (volume : Measure ℝ) I < ⊤)
    {u f : SpaceTime d → ℝ} (hu : IsWeakSolution s K I D u f) :
    ∃ U : Set (Space d), IsOpen U ∧ closure D ⊆ U ∧
      ∀ᵐ t ∂(volume : Measure ℝ).restrict I,
        AEMeasurable (fun x => u (t, x)) volume ∧
        MemLocalEnergy s D U (fun x => u (t, x)) ∧
        weightedTailNorm s (fun x => u (t, x)) < ⊤ := by
  have hMeas := hu.2.2.2.1
  have hDb : (volume : Measure (Space d)) D < ⊤ :=
    (measure_mono subset_closure).trans_lt hu.2.2.1.isCompact_closure.measure_lt_top
  have hMeasD := hMeas.mono_measure (Measure.restrict_mono
    (prod_mono_right (subset_univ D)) le_rfl)
  have hLp := memLp_two_of_finite_mixedLpNorm 2 2 le_rfl le_rfl
    I hI D hDb u hMeasD hu.2.2.2.2.2.2.1
  obtain ⟨U, hU, hDU, hE⟩ := hu.2.2.2.2.2.2.2.1
  let w := hMeas.mk u
  have hSec : ∀ᵐ t ∂(volume : Measure ℝ).restrict I,
      (fun x => u (t, x)) =ᵐ[(volume : Measure (Space d))] fun x => w (t, x) := by
    have h := ae_slices_of_ae_spacetime_restrict hMeas.ae_eq_mk
    simpa only [Measure.restrict_univ, Filter.EventuallyEq, w] using h
  have hGlobal : ∀ᵐ t ∂(volume : Measure ℝ).restrict I,
      AEStronglyMeasurable (fun x => u (t, x)) (volume : Measure (Space d)) := by
    rw [spacetime_restrict_eq_prod, Measure.restrict_univ] at hMeas
    exact hMeas.prodMk_left
  have hESec : AEMeasurable (fun t => fractionalEnergy s D U (fun x => u (t, x)))
      ((volume : Measure ℝ).restrict I) := by
    apply (measurable_fractionalEnergy_time s D U hMeas.measurable_mk).aemeasurable.congr
    filter_upwards [hSec] with t ht
    exact fractionalEnergy_congr_ae s D U ht.symm
  have hInt := hLp.integrable_sq
  rw [spacetime_restrict_eq_prod] at hInt
  have hTailMeas : AEMeasurable (fun t => weightedTailNorm s (fun x => u (t, x)))
      ((volume : Measure ℝ).restrict I) := by
    apply (measurable_weightedTailNorm_time s hMeas.measurable_mk).aemeasurable.congr
    filter_upwards [hSec] with t ht
    exact weightedTailNorm_congr_ae s ht.symm
  refine ⟨U, hU, hDU, ?_⟩
  filter_upwards [hGlobal, hInt.prod_right_ae, ae_lt_top' hESec hE.ne,
    ae_lt_top' hTailMeas hu.2.2.2.2.2.2.2.2.1.ne] with t ht hLt hEt hTail
  have htd : AEStronglyMeasurable (fun x => u (t, x))
      ((volume : Measure (Space d)).restrict D) := ht.restrict
  exact ⟨ht.aemeasurable, ⟨ht.aemeasurable.restrict,
    (memLp_two_iff_integrable_sq htd).mpr hLt, hEt⟩, hTail⟩

/-- The original public equation yields the smooth tensor pairing on a
finite time strip. The factor one half comes from the exact conversion
between the public energy form and the symmetric second difference. -/
theorem publicWeak_smooth_tensor_symmetric_identity
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hlower : 0 < lower) (hupper : lower ≤ upper)
    (K₀ : Space d → Space d → ℝ≥0∞)
    (hK : IsEllipticKernel s lower upper (fun _ : ℝ => K₀))
    (htrans : ∀ x y a : Space d, K₀ (x + a) (y + a) = K₀ x y)
    {I : Set ℝ} {D : Set (Space d)} (hI : (volume : Measure ℝ) I < ⊤)
    {u f : SpaceTime d → ℝ} (hu : IsWeakSolution s (fun _ => K₀) I D u f)
    (η : ℝ → ℝ) (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (hηI : tsupport η ⊆ I)
    (φ : Space d → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hφD : Function.support φ ⊆ D) :
    let L (x : Space d) := ∫ h : Space d,
      (2 * φ x - φ (x + h) - φ (x - h)) * (K₀ 0 h).toReal;
    -(∫ t in I, deriv η t * ∫ x : Space d, u (t, x) * φ x) +
      (1 / 2 : ℝ) * (∫ t in I, ∫ x : Space d, u (t, x) * η t * L x) =
      (∫ t in I, η t * ∫ x in D, f (t, x) * φ x) := by
  intro L
  have hDm := hu.2.1.measurableSet
  let p := HsZero.ofSmoothCompact hd s hs hs₁ D hDm φ hφ hφc hφD
  have hp : energyTestRep p =ᵐ[(volume : Measure (Space d))] φ :=
    (energyTestRep_spec hDm p).1.trans
      (HsZero.ofSmoothCompact_ae hd s hs hs₁ D hDm φ hφ hφc hφD)
  have hOriginal := publicWeak_tensor_identity hu p η hη hηc hηI
  obtain ⟨U, hU, hDU, hSec⟩ := publicWeak_ae_spatial_buffered_energy hI hu
  obtain ⟨δ, hδ, hδU⟩ := hu.2.2.1.isCompact_closure.exists_thickening_subset_open hU hDU
  have hSep (x : Space d) (hx : x ∈ D) (y : Space d) (hy : y ∈ Uᶜ) :
      δ ≤ ‖x - y‖ := by
    by_contra! h
    apply hy
    apply hδU
    exact mem_thickening_iff.mpr ⟨x, subset_closure hx, by rwa [dist_comm, dist_eq_norm]⟩
  have hTime (t : ℝ) :
      (∫ x in D, u (t, x) * energyTestRep p x) = ∫ x : Space d, u (t, x) * φ x := by
    calc
      _ = ∫ x in D, u (t, x) * φ x :=
        integral_congr_ae (EventuallyEq.rfl.mul (ae_restrict_of_ae hp))
      _ = _ := setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
        have hφx : φ x = 0 := by
          by_contra h
          exact hx (hφD h)
        rw [hφx, mul_zero]
  have hForce (t : ℝ) :
      (∫ x in D, f (t, x) * energyTestRep p x) = ∫ x in D, f (t, x) * φ x :=
    integral_congr_ae (EventuallyEq.rfl.mul (ae_restrict_of_ae hp))
  have hForm : (∫ t in I, η t * energyForm (fun _ => K₀) t
      (fun x => u (t, x)) (energyTestRep p)) =
      (1 / 2 : ℝ) * ∫ t in I, ∫ x : Space d, u (t, x) * η t * L x := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [hSec] with t ht
    have hAct := (local_energy_smooth_kernel_identity hd hs hs₁ hlower hupper
      D U hu.2.2.1 hDm hU.measurableSet hDU δ hδ hSep K₀ hK htrans
      (fun x => u (t, x)) φ ht.2.1 ht.1.restrict ht.2.2 hφ hφc hφD).2
    have hCongr := energyForm_congr_ae (fun _ => K₀) t
      (EventuallyEq.refl _ (fun x => u (t, x))) hp
    have hKernelTime : energyForm (fun _ : ℝ => K₀) t (fun x => u (t, x)) φ =
        energyForm (fun _ : ℝ => K₀) 0 (fun x => u (t, x)) φ := rfl
    have hRearrange : (∫ x : Space d, u (t, x) * η t * L x) =
        η t * ∫ x : Space d, u (t, x) * L x := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [] with x
      ring
    calc
      _ = η t * energyForm (fun _ : ℝ => K₀) 0 (fun x => u (t, x)) φ :=
        congrArg (η t * ·) (hCongr.trans hKernelTime)
      _ = (1 / 2 : ℝ) * (η t *
          (2 * energyForm (fun _ : ℝ => K₀) 0 (fun x => u (t, x)) φ)) := by ring
      _ = (1 / 2 : ℝ) * (∫ x : Space d, u (t, x) * η t * L x) :=
        congrArg ((1 / 2 : ℝ) * ·) ((congrArg (η t * ·) hAct).trans hRearrange.symm)
  rw [hForm] at hOriginal
  simp only [hTime, hForce] at hOriginal
  exact hOriginal

end MathLeanDirichletHeatKernelBounds.Internal.Variational
