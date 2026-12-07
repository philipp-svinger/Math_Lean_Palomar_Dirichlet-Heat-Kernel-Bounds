/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.TerminalClockMeasure
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.KernelScaling

/-! The energy class of a terminal solution expressed in physical time. -/

public section
noncomputable section
namespace MathLeanDirichletHeatKernelBounds.Internal.HeatKernel
open MeasureTheory Set
open scoped ENNReal

variable {d : ℕ}

/-- Physical-time profile of an elapsed-time trajectory. -/
@[expose] def terminalClockPhysicalProfile (b : ℝ) (u : SpaceTime d → ℝ) (z : SpaceTime d) : ℝ :=
  u (b-z.1,z.2)

theorem measurePreserving_reflected_interval (a b c : ℝ) :
    MeasurePreserving (fun t : ℝ => c-t) (volume.restrict (Ioo a b))
      (volume.restrict (Ioo (c-b) (c-a))) := by
  simpa only [sub_sub_cancel, sub_zero] using
    Variational.energyTime_reflect_measurePreserving (c-b) (c-a) c

/-- Reflection preserves every mixed space-time norm. -/
theorem mixedLpNorm_reflected_interval (q r : ℝ≥0∞) (a b c : ℝ) (D : Set (Space d))
    (u : SpaceTime d → ℝ) :
    mixedLpNorm q r (Ioo a b) D (terminalClockPhysicalProfile c u) =
      mixedLpNorm q r (Ioo (c-b) (c-a)) D u := by
  let g := fun t : ℝ => eLpNorm (fun x => u (t,x)) r (volume.restrict D)
  have h := (Homeomorph.subLeft c).measurableEmbedding.eLpNorm_map_measure
    (g := g) (p := q) (μ := (volume : Measure ℝ).restrict (Ioo a b))
  have hm := (measurePreserving_reflected_interval a b c).map_eq
  change Measure.map (Homeomorph.subLeft c) _ = _ at hm
  rw [hm] at h
  exact h.symm

/-- The integrated regional fractional energy is unchanged by physical-time reflection. -/
theorem fractionalEnergy_reflected_interval
    (s a b c : ℝ) (D U : Set (Space d)) (u : SpaceTime d → ℝ) :
    (∫⁻ t in Ioo a b,
      fractionalEnergy s D U (fun x => terminalClockPhysicalProfile c u (t, x))) =
    (∫⁻ t in Ioo (c-b) (c-a), fractionalEnergy s D U (fun x => u (t, x))) := by
  change (∫⁻ t,
      (fun τ => fractionalEnergy s D U (fun x => u (τ, x)))
        (c - t)
        ∂((volume : Measure ℝ).restrict (Ioo a b))) =
    (∫⁻ t, fractionalEnergy s D U (fun x => u (t, x))
        ∂((volume : Measure ℝ).restrict (Ioo (c-b) (c-a))))
  exact (measurePreserving_reflected_interval a b c).lintegral_comp_emb
    (Homeomorph.subLeft c).measurableEmbedding
    (fun t => fractionalEnergy s D U (fun x => u (t, x)))

/-- The integrated weighted tail is unchanged by physical-time reflection. -/
theorem weightedTail_reflected_interval
    (s a b c : ℝ) (u : SpaceTime d → ℝ) :
    (∫⁻ t in Ioo a b, weightedTailNorm s (fun x => terminalClockPhysicalProfile c u (t, x))) =
    (∫⁻ t in Ioo (c-b) (c-a), weightedTailNorm s (fun x => u (t, x))) := by
  change (∫⁻ t,
      (fun τ => weightedTailNorm s (fun x => u (τ, x)))
        (c - t)
        ∂((volume : Measure ℝ).restrict (Ioo a b))) =
    (∫⁻ t, weightedTailNorm s (fun x => u (t, x))
        ∂((volume : Measure ℝ).restrict (Ioo (c-b) (c-a))))
  exact (measurePreserving_reflected_interval a b c).lintegral_comp_emb
    (Homeomorph.subLeft c).measurableEmbedding
    (fun t => weightedTailNorm s (fun x => u (t, x)))

/-- Every energy-class datum in elapsed time gives the same energy-class datum in physical time.
The open buffer `U` is the very same witness supplied by `IsWeakSolution`. -/
theorem energyClass_reflected_interval
    (s a b c : ℝ) (K : Kernel d) (Ω : Set (Space d)) (u : SpaceTime d → ℝ)
    (hweak : IsWeakSolution s (reverseKernel 0 c K) (Ioo (c - b) (c - a)) Ω u 0) :
    AEStronglyMeasurable (terminalClockPhysicalProfile c u)
      ((volume : Measure (SpaceTime d)).restrict (Ioo a b ×ˢ univ)) ∧
    mixedLpNorm ∞ 2 (Ioo a b) Ω (terminalClockPhysicalProfile c u) < ∞ ∧
    mixedLpNorm 2 2 (Ioo a b) Ω (terminalClockPhysicalProfile c u) < ∞ ∧
    (∃ U : Set (Space d), IsOpen U ∧ closure Ω ⊆ U ∧
      (∫⁻ t in Ioo a b,
        fractionalEnergy s Ω U (fun x => terminalClockPhysicalProfile c u (t, x))) < ∞) ∧
    (∫⁻ t in Ioo a b,
      weightedTailNorm s (fun x => terminalClockPhysicalProfile c u (t, x))) < ∞ := by
  rcases hweak with ⟨_, _, _, hu, _, hSup, h₂, ⟨U, hU, hclosure, henergy⟩, htail, _⟩
  have hspacetime := terminalClock_prod_measurePreserving c (c-b) (c-a) (univ : Set (Space d))
  simp only [sub_sub_cancel] at hspacetime
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact hu.comp_quasiMeasurePreserving hspacetime.quasiMeasurePreserving
  · rw [mixedLpNorm_reflected_interval ∞ 2 a b c Ω u]
    exact hSup
  · rw [mixedLpNorm_reflected_interval 2 2 a b c Ω u]
    exact h₂
  · refine ⟨U, hU, hclosure, ?_⟩
    rw [fractionalEnergy_reflected_interval s a b c Ω U u]
    exact henergy
  · rw [weightedTail_reflected_interval s a b c u]
    exact htail


theorem terminalClockReflectionTime_measurePreserving_physical (a b : ℝ) :
    MeasurePreserving (fun t : ℝ => b-t) (volume.restrict (Ioo a b))
      (volume.restrict (Ioo 0 (b-a))) := by
  simpa only [sub_self] using measurePreserving_reflected_interval a b b

theorem terminalClock_mixedLpNorm_eq (q r : ℝ≥0∞) (a b : ℝ) (D : Set (Space d))
    (u : SpaceTime d → ℝ) :
    mixedLpNorm q r (Ioo a b) D (terminalClockPhysicalProfile b u) =
      mixedLpNorm q r (Ioo 0 (b-a)) D u := by
  simpa only [sub_self] using mixedLpNorm_reflected_interval q r a b b D u

theorem terminalClock_fractionalEnergy_integral_eq
    (s a b : ℝ) (D U : Set (Space d)) (u : SpaceTime d → ℝ) :
    (∫⁻ t in Ioo a b,
      fractionalEnergy s D U (fun x => terminalClockPhysicalProfile b u (t, x))) =
    (∫⁻ t in Ioo 0 (b - a), fractionalEnergy s D U (fun x => u (t, x))) := by
  simpa only [sub_self] using fractionalEnergy_reflected_interval s a b b D U u

theorem terminalClock_weightedTail_integral_eq
    (s a b : ℝ) (u : SpaceTime d → ℝ) :
    (∫⁻ t in Ioo a b, weightedTailNorm s (fun x => terminalClockPhysicalProfile b u (t, x))) =
    (∫⁻ t in Ioo 0 (b - a), weightedTailNorm s (fun x => u (t, x))) := by
  simpa only [sub_self] using weightedTail_reflected_interval s a b b u

theorem terminalClock_energyClass
    (s a b : ℝ) (K : Kernel d) (Ω : Set (Space d)) (u : SpaceTime d → ℝ)
    (hweak : IsWeakSolution s (reverseKernel 0 b K) (Ioo 0 (b - a)) Ω u 0) :
    AEStronglyMeasurable (terminalClockPhysicalProfile b u)
      ((volume : Measure (SpaceTime d)).restrict (Ioo a b ×ˢ univ)) ∧
    mixedLpNorm ∞ 2 (Ioo a b) Ω (terminalClockPhysicalProfile b u) < ∞ ∧
    mixedLpNorm 2 2 (Ioo a b) Ω (terminalClockPhysicalProfile b u) < ∞ ∧
    (∃ U : Set (Space d), IsOpen U ∧ closure Ω ⊆ U ∧
      (∫⁻ t in Ioo a b,
        fractionalEnergy s Ω U (fun x => terminalClockPhysicalProfile b u (t, x))) < ∞) ∧
    (∫⁻ t in Ioo a b,
      weightedTailNorm s (fun x => terminalClockPhysicalProfile b u (t, x))) < ∞ := by
  have hw : IsWeakSolution s (reverseKernel 0 b K) (Ioo (b-b) (b-a)) Ω u 0 := by
    simpa only [sub_self] using hweak
  simpa only [sub_self] using energyClass_reflected_interval s a b b K Ω u hw

end MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

end
