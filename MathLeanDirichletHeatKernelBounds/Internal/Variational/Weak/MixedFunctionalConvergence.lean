/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.MixedPairingBoundedConvergence
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.EnergyMollificationConvergence

/-! Convergence of an actual mixed-source functional on bounded energy paths
and on their transposed time averages. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set Filter
open scoped Topology ENNReal

/-- A functional characterized by its actual strict mixed source converges on
bounded energy paths with strongly convergent first components. Representatives
are constructed internally; no convergence of the full intersection norm is used. -/
theorem mixedSource_functional_tendsto_of_first
    {d : ℕ} {s : ℝ} (hs : 0 < s ∧ s < 1) (hd : 2 * s < (d : ℝ))
    (q r : ℝ≥0∞) (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hgap : 2 * s * invExponent q + (d : ℝ) * invExponent r < 2 * s)
    (R : ℝ) (hR : 0 < R) (t₀ : ℝ) (x₀ : Space d)
    (D : Set (Space d)) (hD : MeasurableSet D)
    (hDB : D ⊆ Metric.ball x₀ R)
    (I : Set ℝ) (hI : MeasurableSet I)
    (hIR : I ⊆ Ioo (t₀ - R ^ (2 * s)) t₀)
    (f : SpaceTime d → ℝ)
    (hf : AEStronglyMeasurable f (volume.restrict (I ×ˢ D)))
    (hN : mixedLpNorm q r I D f < ∞)
    (F : ParabolicEnergy d s D I →L[ℝ] ℝ)
    (hF : ∀ (U : ParabolicEnergy d s D I) (w : SpaceTime d → ℝ),
      ParabolicEnergy.Represents U w → F U = ∫ z in I ×ˢ D, f z * w z)
    (U : ℕ → ParabolicEnergy d s D I) (U₀ : ParabolicEnergy d s D I)
    (M : ℝ) (hM : 0 ≤ M) (hU : ∀ n, ‖U n‖ ≤ M)
    (hfirst : Tendsto (fun n => (U n).val.1) atTop (𝓝 U₀.val.1)) :
    Tendsto (fun n => F (U n)) atTop (𝓝 (F U₀)) := by
  classical
  choose w hw using fun n =>
    EnergyIntersection.exists_representative (parabolicEnergyInclusion d s D) (U n)
  obtain ⟨w₀, hw₀⟩ :=
    EnergyIntersection.exists_representative (parabolicEnergyInclusion d s D) U₀
  have hlim := (mixedSource_pairing_tendsto_of_first hs hd q r hq hr hgap
    R hR t₀ x₀ D hD hDB I hI hIR f hf hN U U₀ w w₀ hw hw₀ M hM hU hfirst).2.2
  simpa only [← hF U₀ w₀ hw₀, ← hF _ _ (hw _)] using hlim

/-- The same actual mixed-source functional passes to the limit after the
measurable time cutoff and transposed mollification used in the balance law. -/
theorem mixedSource_functional_timeIndicator_mollify_tendsto
    {d : ℕ} {s : ℝ} (hs : 0 < s ∧ s < 1) (hd : 2 * s < (d : ℝ))
    (q r : ℝ≥0∞) (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hgap : 2 * s * invExponent q + (d : ℝ) * invExponent r < 2 * s)
    (R : ℝ) (hR : 0 < R) (t₀ : ℝ) (x₀ : Space d)
    (D : Set (Space d)) (hD : MeasurableSet D)
    (hDB : D ⊆ Metric.ball x₀ R)
    (I : Set ℝ) (hI : MeasurableSet I)
    (hIR : I ⊆ Ioo (t₀ - R ^ (2 * s)) t₀)
    (f : SpaceTime d → ℝ)
    (hf : AEStronglyMeasurable f (volume.restrict (I ×ˢ D)))
    (hN : mixedLpNorm q r I D f < ∞)
    (F : ParabolicEnergy d s D I →L[ℝ] ℝ)
    (hF : ∀ (U : ParabolicEnergy d s D I) (w : SpaceTime d → ℝ),
      ParabolicEnergy.Represents U w → F U = ∫ z in I ×ˢ D, f z * w z)
    (U : ℕ → ParabolicEnergy d s D I) (U₀ : ParabolicEnergy d s D I)
    (M : ℝ) (hM : 0 ≤ M) (hU : ∀ n, ‖U n‖ ≤ M)
    (hfirst : Tendsto (fun n => (U n).val.1) atTop (𝓝 U₀.val.1))
    (S : Set ℝ) (hS : MeasurableSet S) :
    Tendsto (fun n => F (energyTimeMollifyCLM (parabolicEnergyInclusion d s D)
      I hI (timeMollifyRadius n) (timeMollifyRadius_pos n)
      (EnergyIntersection.timeIndicator (U n) S hS))) atTop
      (𝓝 (F (EnergyIntersection.timeIndicator U₀ S hS))) := by
  let : NormedAddCommGroup (HsZero d s D) := inferInstance
  let : InnerProductSpace ℝ (HsZero d s D) := inferInstance
  apply mixedSource_functional_tendsto_of_first hs hd q r hq hr hgap
    R hR t₀ x₀ D hD hDB I hI hIR f hf hN F hF _ _ M hM
  · exact EnergyIntersection.timeIndicator_energyTimeMollify_norm_le_of_bound
      hI U S hS M hU
  · exact EnergyIntersection.timeIndicator_energyTimeMollify_fst_tendsto
      hI U U₀ S hS hfirst

end MathLeanDirichletHeatKernelBounds.Internal.Variational
