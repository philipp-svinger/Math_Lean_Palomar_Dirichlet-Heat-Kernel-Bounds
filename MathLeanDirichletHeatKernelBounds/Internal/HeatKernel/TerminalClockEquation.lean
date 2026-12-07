/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Interface.Definitions
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.KernelScaling
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.MeasureBasics
import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.TerminalClockTests
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.Extension
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.PublicBridge
import Mathlib.MeasureTheory.Integral.Prod

/-! Physical-time weak equation for a terminal-load solution constructed in elapsed time. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

open MeasureTheory Set
open MathLeanDirichletHeatKernelBounds.Internal
open MathLeanDirichletHeatKernelBounds.Internal.Variational

private abbrev terminalClockRealEquiv (c : ℝ) := (Homeomorph.subLeft c).toMeasurableEquiv

private abbrev terminalClockProdEquiv (X : Type*) [MeasurableSpace X] (c : ℝ) :=
  (terminalClockRealEquiv c).prodCongr (MeasurableEquiv.refl X)

private theorem terminalClockProdEquiv_apply (X : Type*) [MeasurableSpace X] (c : ℝ)
    (z : ℝ × X) : terminalClockProdEquiv X c z = (c-z.1,z.2) := rfl

private theorem terminalClock_spacetime_integral_eq_iterated
    {d : ℕ} {I : Set ℝ} {D : Set (Space d)} {f : SpaceTime d → ℝ}
    (hf : Integrable f ((volume : Measure (SpaceTime d)).restrict (I ×ˢ D))) :
    (∫ t in I, ∫ x in D, f (t, x)) =
      ∫ z, f z ∂(volume : Measure (SpaceTime d)).restrict (I ×ˢ D) := by
  rw [spacetime_restrict_eq_prod] at hf
  rw [spacetime_restrict_eq_prod]
  exact (integral_prod f hf).symm

/-- The elapsed-time homogeneous equation of the reflected kernel gives the
actual physical adjoint equation. For every original physical weak test,
the physical function `v t x = u (b - t, x)` has an integrable time pairing,
an integrable full energy pairing, and an integrable energy form, with the
positive physical test-time derivative in the signed equation. -/
theorem adjoint_equation_on_reflected_strip
    {d : ℕ} {s a b c : ℝ}
    (Ω : Set (Space d)) (K : Kernel d) (u : SpaceTime d → ℝ)
    (hW : IsWeakSolution s (reverseKernel 0 c K) (Ioo (c - b) (c - a)) Ω u 0)
    {φ φt : SpaceTime d → ℝ}
    (hφ : IsWeakTestFunction s (Ioo a b) Ω φ φt) :
    Integrable (fun z : SpaceTime d => u (c - z.1, z.2) * φt z)
      ((volume : Measure (SpaceTime d)).restrict (Ioo a b ×ˢ Ω)) ∧
    Integrable (fun z : ℝ × (Space d × Space d) =>
      (u (c - z.1, z.2.1) - u (c - z.1, z.2.2)) *
        (φ (z.1, z.2.1) - φ (z.1, z.2.2)) * (K z.1 z.2.1 z.2.2).toReal)
      ((volume : Measure (ℝ × (Space d × Space d))).restrict (Ioo a b ×ˢ univ)) ∧
    Integrable (fun t => energyForm K t (fun x => u (c - t, x))
      (fun x => φ (t, x))) ((volume : Measure ℝ).restrict (Ioo a b)) ∧
    (∫ z, u (c - z.1, z.2) * φt z
      ∂(volume : Measure (SpaceTime d)).restrict (Ioo a b ×ˢ Ω)) +
      ∫ t in Ioo a b, energyForm K t (fun x => u (c - t, x))
        (fun x => φ (t, x)) = 0 := by
  let I : Set ℝ := Ioo a b
  let J : Set ℝ := Ioo (c-b) (c-a)
  let v : SpaceTime d → ℝ := fun z => u (c - z.1, z.2)
  let φE : SpaceTime d → ℝ := fun z => φ (c - z.1, z.2)
  let φtE : SpaceTime d → ℝ := fun z => -φt (c - z.1, z.2)
  let timeE : SpaceTime d → ℝ := fun z => u z * φtE z
  let energyE : ℝ → ℝ := fun t =>
    energyForm (reverseKernel 0 c K) t (fun x => u (t, x)) (fun x => φE (t, x))
  let pairingE : ℝ × (Space d × Space d) → ℝ := fun z =>
    (u (z.1, z.2.1) - u (z.1, z.2.2)) *
      (φE (z.1, z.2.1) - φE (z.1, z.2.2)) *
        (reverseKernel 0 c K z.1 z.2.1 z.2.2).toReal
  let energyP : ℝ → ℝ := fun t =>
    energyForm K t (fun x => v (t, x)) (fun x => φ (t, x))
  let pairingP : ℝ × (Space d × Space d) → ℝ := fun z =>
    (v (z.1, z.2.1) - v (z.1, z.2.2)) *
      (φ (z.1, z.2.1) - φ (z.1, z.2.2)) *
        (K z.1 z.2.1 z.2.2).toReal
  have hφE : IsWeakTestFunction s J Ω φE φtE := by
    simpa [J, φE, φtE] using weakTest_reflected_interval s a b c Ω hφ
  rcases hW with ⟨_, _, _, _, _, _, _, _, _, hWeakTests⟩
  obtain ⟨hTimeE, _, hPairE, hWeakEquation⟩ := hWeakTests φE φtE hφE
  have hTimeE' : Integrable timeE
      ((volume : Measure (SpaceTime d)).restrict (J ×ˢ Ω)) := by
    simpa [timeE, φtE] using hTimeE
  have hPairE' : Integrable pairingE
      ((volume : Measure (ℝ × (Space d × Space d))).restrict (J ×ˢ univ)) := by
    simpa [pairingE, φE] using hPairE
  have hWeakEquation' :
      -(∫ t in J, ∫ x in Ω, timeE (t, x)) + ∫ t in J, energyE t = 0 := by
    simpa [timeE, φtE, energyE, φE] using hWeakEquation
  have hEnergyFormE := energyForm_integrable_of_fullPair
    (K := reverseKernel 0 c K) (I := J) (u := u) (v := φE) hPairE'
  have hEnergyE : Integrable energyE (volume.restrict J) := by
    simpa [energyE] using hEnergyFormE.1
  have hMPspace : MeasurePreserving (terminalClockProdEquiv (Space d) c)
      ((volume : Measure (SpaceTime d)).restrict (I ×ˢ Ω))
      ((volume : Measure (SpaceTime d)).restrict (J ×ˢ Ω)) := by
    have h := terminalClock_prod_measurePreserving c (c-b) (c-a) Ω
    simp only [sub_sub_cancel] at h
    exact h
  have hMPpair : MeasurePreserving (terminalClockProdEquiv (Space d × Space d) c)
      ((volume : Measure (ℝ × (Space d × Space d))).restrict (I ×ˢ univ))
      ((volume : Measure (ℝ × (Space d × Space d))).restrict (J ×ˢ univ)) := by
    have h := terminalClock_prod_measurePreserving c (c-b) (c-a) (univ : Set (Space d × Space d))
    simp only [sub_sub_cancel] at h
    exact h
  have hMPtime : MeasurePreserving (terminalClockRealEquiv c)
      ((volume : Measure ℝ).restrict I) ((volume : Measure ℝ).restrict J) := by
    have h := energyTime_reflect_measurePreserving (c-b) (c-a) c
    simp only [sub_sub_cancel] at h
    exact h
  have hTimeCompEq : timeE ∘ terminalClockProdEquiv (Space d) c =
      (fun z => -(v z * φt z)) := by
    funext z
    rcases z with ⟨t, x⟩
    simp [timeE, φtE, terminalClockProdEquiv_apply, v, sub_sub_cancel]
  have hTimeComp : Integrable (timeE ∘ terminalClockProdEquiv (Space d) c)
      ((volume : Measure (SpaceTime d)).restrict (I ×ˢ Ω)) :=
    memLp_one_iff_integrable.mp
      ((memLp_one_iff_integrable.mpr hTimeE').comp_measurePreserving hMPspace)
  have hTimeNegP : Integrable (fun z => -(v z * φt z))
      ((volume : Measure (SpaceTime d)).restrict (I ×ˢ Ω)) :=
    hTimeComp.congr (Filter.Eventually.of_forall fun z => congrFun hTimeCompEq z)
  have hTimeP : Integrable (fun z => v z * φt z)
      ((volume : Measure (SpaceTime d)).restrict (I ×ˢ Ω)) := by
    exact hTimeNegP.neg.congr (Filter.Eventually.of_forall fun z => neg_neg (v z * φt z))
  have hTimeChange :
      (∫ z, timeE z ∂(volume : Measure (SpaceTime d)).restrict (J ×ˢ Ω)) =
        -(∫ z, v z * φt z ∂(volume : Measure (SpaceTime d)).restrict (I ×ˢ Ω)) := by
    calc
      _ = ∫ z, timeE (terminalClockProdEquiv (Space d) c z)
          ∂(volume : Measure (SpaceTime d)).restrict (I ×ˢ Ω) :=
        (hMPspace.integral_comp (terminalClockProdEquiv (Space d) c).measurableEmbedding timeE).symm
      _ = ∫ z, -(v z * φt z)
          ∂(volume : Measure (SpaceTime d)).restrict (I ×ˢ Ω) := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun z => congrFun hTimeCompEq z
      _ = _ := by rw [integral_neg]
  have hPairCompEq : pairingE ∘ terminalClockProdEquiv (Space d × Space d) c = pairingP := by
    funext z
    rcases z with ⟨t, xy⟩
    rcases xy with ⟨x, y⟩
    simp [pairingE, pairingP, φE, terminalClockProdEquiv_apply, v,
      reverseKernel, sub_sub_cancel]
  have hPairComp : Integrable (pairingE ∘ terminalClockProdEquiv (Space d × Space d) c)
      ((volume : Measure (ℝ × (Space d × Space d))).restrict (I ×ˢ univ)) :=
    memLp_one_iff_integrable.mp
      ((memLp_one_iff_integrable.mpr hPairE').comp_measurePreserving hMPpair)
  have hPairP : Integrable pairingP
      ((volume : Measure (ℝ × (Space d × Space d))).restrict (I ×ˢ univ)) :=
    hPairComp.congr (Filter.Eventually.of_forall fun z => congrFun hPairCompEq z)
  have hEnergyFormP := energyForm_integrable_of_fullPair
    (K := K) (I := I) (u := v) (v := φ) hPairP
  have hEnergyP : Integrable energyP (volume.restrict I) := by
    simpa [energyP] using hEnergyFormP.1
  have hEnergyPoint (t : ℝ) : energyE (c - t) = energyP t := by
    simp [energyE, energyP, φE, v, reverseKernel, energyForm, sub_sub_cancel]
  have hEnergyChange : (∫ t in J, energyE t) = ∫ t in I, energyP t := by
    calc
      _ = ∫ t in I, energyE (terminalClockRealEquiv c t) :=
        (hMPtime.integral_comp (terminalClockRealEquiv c).measurableEmbedding energyE).symm
      _ = ∫ t in I, energyP t := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall hEnergyPoint
  have hTimeIterated := terminalClock_spacetime_integral_eq_iterated hTimeE'
  rw [hTimeIterated] at hWeakEquation'
  rw [hTimeChange] at hWeakEquation'
  simp only [neg_neg] at hWeakEquation'
  rw [hEnergyChange] at hWeakEquation'
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [I, v] using hTimeP
  · simpa [I, pairingP, v] using hPairP
  · simpa [I, energyP, v] using hEnergyP
  · simpa [I, energyP, v] using hWeakEquation'

/-- Original-time adjoint equation from an elapsed interval starting at zero. -/
theorem dirichlet_interval_adjoint_terminal_clock_equation
    {d : ℕ} {s a b : ℝ}
    (Ω : Set (Space d)) (K : Kernel d) (u : SpaceTime d → ℝ)
    (hW : IsWeakSolution s (reverseKernel 0 b K) (Ioo 0 (b - a)) Ω u 0)
    {φ φt : SpaceTime d → ℝ}
    (hφ : IsWeakTestFunction s (Ioo a b) Ω φ φt) :
    Integrable (fun z : SpaceTime d => u (b - z.1, z.2) * φt z)
      ((volume : Measure (SpaceTime d)).restrict (Ioo a b ×ˢ Ω)) ∧
    Integrable (fun z : ℝ × (Space d × Space d) =>
      (u (b - z.1, z.2.1) - u (b - z.1, z.2.2)) *
        (φ (z.1, z.2.1) - φ (z.1, z.2.2)) * (K z.1 z.2.1 z.2.2).toReal)
      ((volume : Measure (ℝ × (Space d × Space d))).restrict (Ioo a b ×ˢ univ)) ∧
    Integrable (fun t => energyForm K t (fun x => u (b - t, x))
      (fun x => φ (t, x))) ((volume : Measure ℝ).restrict (Ioo a b)) ∧
    (∫ z, u (b - z.1, z.2) * φt z
      ∂(volume : Measure (SpaceTime d)).restrict (Ioo a b ×ˢ Ω)) +
      ∫ t in Ioo a b, energyForm K t (fun x => u (b - t, x))
        (fun x => φ (t, x)) = 0 := by
  have hw : IsWeakSolution s (reverseKernel 0 b K) (Ioo (b-b) (b-a)) Ω u 0 := by
    simpa only [sub_self] using hW
  exact adjoint_equation_on_reflected_strip (a := a) (b := b) (c := b) Ω K u hw hφ

end MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

end
