/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.EnergySourceFunctionals
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.InteriorL1Pairing
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.EnergyMollificationConvergence

/-! Convergence of the actual dual and pivot source functionals on compatible
energy paths, including time-indicator mollifications. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Filter Set
open scoped ENNReal Topology InnerProductSpace

/-- An actual temporal L²-dual functional is continuous under strong
convergence of the first energy component. -/
theorem energyDualFunctional_tendsto_of_first
    {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    {Q : V →L[ℝ] H} {I : Set ℝ}
    (G : Lp (V →L[ℝ] ℝ) 2 (volume.restrict I))
    (Uₙ : ℕ → EnergyIntersection Q I) (U₀ : EnergyIntersection Q I)
    (hfirst : Tendsto (fun n => (Uₙ n).val.1) atTop (𝓝 U₀.val.1)) :
    Tendsto (fun n => energyDualFunctional Q I G (Uₙ n)) atTop
      (𝓝 (energyDualFunctional Q I G U₀)) := by
  exact ((dualPairFunctional G).continuous.tendsto U₀.val.1).comp hfirst

/-- An actual integrable pivot source functional converges from first-component
convergence and a uniform bound on the full compatible energy norm. -/
theorem energyL1Functional_tendsto_of_first
    {V H K : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
    {Q : V →L[ℝ] H} {R : H →L[ℝ] K} {a b : ℝ}
    (k : ℝ → K) (hk : Integrable k (volume.restrict (Ioo a b)))
    (Uₙ : ℕ → EnergyIntersection Q (Ioo a b))
    (U₀ : EnergyIntersection Q (Ioo a b))
    (M : ℝ) (hM : 0 ≤ M) (hUₙ : ∀ n, ‖Uₙ n‖ ≤ M)
    (hfirst : Tendsto (fun n => (Uₙ n).val.1) atTop (𝓝 U₀.val.1)) :
    Tendsto
      (fun n => energyL1Functional Q (Ioo a b) R k hk (Uₙ n)) atTop
      (𝓝 (energyL1Functional Q (Ioo a b) R k hk U₀)) := by
  have hpair := energyIntersection_l1Pairing_restrictCLM_tendsto
    (Q := Q) (R := R) k hk Uₙ U₀ M hM hUₙ hfirst
  simpa only [energyL1Functional_apply] using hpair.2.2

/-- The actual L²-dual functional converges on time-indicator averages under
strong first-component convergence. The time set `I` need only be measurable. -/
theorem energyDualFunctional_timeIndicator_mollify_tendsto
    {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace V] [NormedAddCommGroup H] [NormedSpace ℝ H]
    [CompleteSpace H] {Q : V →L[ℝ] H} {I : Set ℝ}
    (hI : MeasurableSet I)
    (G : Lp (V →L[ℝ] ℝ) 2 (volume.restrict I))
    (Uₙ : ℕ → EnergyIntersection Q I) (U₀ : EnergyIntersection Q I)
    (S : Set ℝ) (hS : MeasurableSet S)
    (hfirst : Tendsto (fun n => (Uₙ n).val.1) atTop (𝓝 U₀.val.1)) :
    Tendsto
      (fun n => energyDualFunctional Q I G
        (energyTimeMollifyCLM Q I hI (timeMollifyRadius n)
          (timeMollifyRadius_pos n) (EnergyIntersection.timeIndicator (Uₙ n) S hS)))
      atTop
      (𝓝 (energyDualFunctional Q I G
        (EnergyIntersection.timeIndicator U₀ S hS))) := by
  have hW := EnergyIntersection.timeIndicator_energyTimeMollify_fst_tendsto
    hI Uₙ U₀ S hS hfirst
  exact energyDualFunctional_tendsto_of_first G _ _ hW

/-- The actual integrable pivot source functional converges on time-indicator
averages from first-component convergence and a uniform full energy bound. -/
theorem energyL1Functional_timeIndicator_mollify_tendsto
    {V H K : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace V] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    [CompleteSpace K] {Q : V →L[ℝ] H} {R : H →L[ℝ] K} {a b : ℝ}
    (k : ℝ → K) (hk : Integrable k (volume.restrict (Ioo a b)))
    (Uₙ : ℕ → EnergyIntersection Q (Ioo a b))
    (U₀ : EnergyIntersection Q (Ioo a b))
    (S : Set ℝ) (hS : MeasurableSet S)
    (M : ℝ) (hM : 0 ≤ M) (hUₙ : ∀ n, ‖Uₙ n‖ ≤ M)
    (hfirst : Tendsto (fun n => (Uₙ n).val.1) atTop (𝓝 U₀.val.1)) :
    Tendsto
      (fun n => energyL1Functional Q (Ioo a b) R k hk
        (energyTimeMollifyCLM Q (Ioo a b) measurableSet_Ioo
          (timeMollifyRadius n) (timeMollifyRadius_pos n)
          (EnergyIntersection.timeIndicator (Uₙ n) S hS)))
      atTop
      (𝓝 (energyL1Functional Q (Ioo a b) R k hk
        (EnergyIntersection.timeIndicator U₀ S hS))) := by
  have hfirstW := EnergyIntersection.timeIndicator_energyTimeMollify_fst_tendsto
    (I := Ioo a b) measurableSet_Ioo Uₙ U₀ S hS hfirst
  have hboundW := EnergyIntersection.timeIndicator_energyTimeMollify_norm_le_of_bound
    (I := Ioo a b) measurableSet_Ioo Uₙ S hS M hUₙ
  exact energyL1Functional_tendsto_of_first (Q := Q) (R := R) k hk
    (fun n => energyTimeMollifyCLM Q (Ioo a b) measurableSet_Ioo
      (timeMollifyRadius n) (timeMollifyRadius_pos n)
      (EnergyIntersection.timeIndicator (Uₙ n) S hS))
    (EnergyIntersection.timeIndicator U₀ S hS) M hM hboundW hfirstW

end MathLeanDirichletHeatKernelBounds.Internal.Variational
