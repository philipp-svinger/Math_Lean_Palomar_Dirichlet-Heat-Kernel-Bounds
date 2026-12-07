/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.MixedSourceEnergyFunctional

/-! Strict mixed-source approximation and localized energy-dual absorption.
These estimates require no time derivative of the represented energy path. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set Filter
open scoped Topology ENNReal

set_option backward.isDefEq.respectTransparency false in
/-- The measurable time cutoff, with its concrete cached energy-space instances. -/
def ParabolicEnergy.timeIndicator {d : ℕ} {s : ℝ} {D : Set (Space d)} {I : Set ℝ}
    (U : ParabolicEnergy d s D I) (S : Set ℝ) (hS : MeasurableSet S) :
    ParabolicEnergy d s D I :=
  EnergyIntersection.timeIndicator U S hS

set_option backward.isDefEq.respectTransparency false in
/-- A concrete energy cutoff represents the corresponding spacetime cutoff. -/
theorem ParabolicEnergy.represents_timeIndicator
    {d : ℕ} {s : ℝ} {D : Set (Space d)} {I : Set ℝ}
    {U : ParabolicEnergy d s D I} {w : SpaceTime d → ℝ}
    (hw : ParabolicEnergy.Represents U w) (S : Set ℝ) (hS : MeasurableSet S) :
    ParabolicEnergy.Represents (U.timeIndicator S hS) ((S ×ˢ univ).indicator w) :=
  EnergyIntersection.represents_timeIndicator (parabolicEnergyInclusion d s D) hw S hS

private theorem sourcePair_timeIndicator {d : ℕ} {I S : Set ℝ}
    (hS : MeasurableSet S) (hSI : S ⊆ I) (D : Set (Space d))
    (f w : SpaceTime d → ℝ) :
    (∫ z in I ×ˢ D, f z * ((S ×ˢ univ).indicator w) z) =
      ∫ z in S ×ˢ D, f z * w z := by
  have heq : (fun z => f z * ((S ×ˢ univ).indicator w) z) =
      (S ×ˢ univ).indicator (fun z => f z * w z) := by
    funext z
    by_cases ht : z.1 ∈ S <;> simp [Set.indicator, ht]
  have hset : (I ×ˢ D) ∩ (S ×ˢ univ) = S ×ˢ D := by
    ext z
    simp only [mem_inter_iff, mem_prod, mem_univ, and_true]
    constructor
    · rintro ⟨⟨_, hz⟩, ht⟩
      exact ⟨ht, hz⟩
    · rintro ⟨ht, hz⟩
      exact ⟨⟨hSI ht, hz⟩, ht⟩
  rw [heq, setIntegral_indicator (hS.prod MeasurableSet.univ), hset]

set_option maxHeartbeats 800000 in
-- The local absorption proof elaborates restricted mixed-norm estimates.
set_option maxSynthPendingDepth 5 in
set_option backward.isDefEq.respectTransparency false in
/-- A single vanishing two-index remainder absorbs source differences on
every measurable time subset, in the norm of the actual cut-off energy path.
The remainder is chosen before the paths and time subsets; neither a prior
uniform path bound nor a time-derivative hypothesis is required. -/
theorem mixedSource_energyFunctional_local_cauchy_absorption {d : ℕ} {s : ℝ}
    (hs : 0 < s ∧ s < 1) (hd : 2 * s < (d : ℝ)) (q r : ℝ≥0∞)
    (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hgap : 2 * s * invExponent q + (d : ℝ) * invExponent r < 2 * s)
    (R : ℝ) (hR : 0 < R) (t₀ : ℝ) (x₀ : Space d)
    (D : Set (Space d)) (hDB : D ⊆ Metric.ball x₀ R)
    (f : SpaceTime d → ℝ)
    (hf : AEStronglyMeasurable f
      (volume.restrict (Ioo (t₀ - R ^ (2 * s)) t₀ ×ˢ D)))
    (hN : mixedLpNorm q r (Ioo (t₀ - R ^ (2 * s)) t₀) D f < ∞)
    (ε : ℝ) (hε : 0 < ε) :
    let I := Ioo (t₀ - R ^ (2 * s)) t₀
    ∃ e : ℕ × ℕ → ℝ, (∀ k, 0 ≤ e k) ∧
      Tendsto e (atTop ×ˢ atTop) (𝓝 0) ∧
      ∀ (n m : ℕ) (U : ParabolicEnergy d s D I) (w : SpaceTime d → ℝ),
        ParabolicEnergy.Represents U w →
        Integrable (fun z =>
          (boundedSourceApprox (hf.mk f) n z - boundedSourceApprox (hf.mk f) m z) * w z)
          (volume.restrict (I ×ˢ D)) ∧
        ∀ (S : Set ℝ) (hS : MeasurableSet S), S ⊆ I →
          Integrable (fun z =>
            (boundedSourceApprox (hf.mk f) n z - boundedSourceApprox (hf.mk f) m z) * w z)
            (volume.restrict (S ×ˢ D)) ∧
          |∫ z in S ×ˢ D,
            (boundedSourceApprox (hf.mk f) n z - boundedSourceApprox (hf.mk f) m z) * w z| ≤
            ε * ‖(ParabolicEnergy.timeIndicator U S hS : ParabolicEnergy d s D I)‖ ^ 2 +
              e (n, m) := by
  intro I
  let : NormedAddCommGroup (HsZero d s D) := inferInstance
  let : InnerProductSpace ℝ (HsZero d s D) := inferInstance
  -- Keep the cached concrete norm instance, rather than asking elaboration to
  -- compare the expanded spatial graph-space instances of EnergyIntersection.
  obtain ⟨e, he, ht, hb⟩ := mixedSource_energyFunctional_cauchy_absorption (d := d) (s := s)
    hs hd q r hq hr hgap R hR t₀ x₀ D hDB f hf hN ε hε
  refine ⟨e, he, ht, ?_⟩
  intro n m U w hw
  have hi := (hb n m U w hw).1
  refine ⟨hi, ?_⟩
  intro S hS hSI
  refine ⟨(show IntegrableOn (fun z =>
    (boundedSourceApprox (hf.mk f) n z - boundedSourceApprox (hf.mk f) m z) * w z)
    (I ×ˢ D) volume from hi).mono_set (Set.prod_mono hSI (Subset.refl D)), ?_⟩
  let Ucut : ParabolicEnergy d s D I := ParabolicEnergy.timeIndicator U S hS
  have hwS : ParabolicEnergy.Represents Ucut ((S ×ˢ univ).indicator w) :=
    ParabolicEnergy.represents_timeIndicator hw S hS
  have hbound := (hb n m Ucut ((S ×ˢ univ).indicator w) hwS).2
  rw [sourcePair_timeIndicator hS hSI] at hbound
  exact hbound

end MathLeanDirichletHeatKernelBounds.Internal.Variational
