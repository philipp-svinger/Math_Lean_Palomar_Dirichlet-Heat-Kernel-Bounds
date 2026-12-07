/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.ConvexChain
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Hilbert.RestrictedPairingConvergence

/-! Restricted nonlinear dual and form pairings under strong energy convergence.
Only continuity and bounds on individual nonlinear values are used. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set Filter
open scoped Topology Interval

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Restricting the integral preserves convergence of genuine nonlinear tests. -/
theorem normDecreasingComposition_pair_setIntegral_tendsto
    {α ι : Type*} [MeasurableSpace α] {μ : Measure α} {l : Filter ι}
    (S : Set α) (P : V → V) (hP : Continuous P)
    (hbound : ∀ v, ‖P v‖ ≤ ‖v‖)
    (G : ι → Lp (V →L[ℝ] ℝ) 2 μ) (U : ι → Lp V 2 μ)
    (g : Lp (V →L[ℝ] ℝ) 2 μ) (u : Lp V 2 μ)
    (hG : Tendsto G l (𝓝 g)) (hU : Tendsto U l (𝓝 u)) :
    Tendsto (fun n => ∫ x in S, G n x (P (U n x)) ∂μ) l
      (𝓝 (∫ x in S, g x (P (u x)) ∂μ)) := by
  have hcomp := ((normDecreasingCompositionLp_continuous
    (μ := μ) P hP hbound).tendsto u).comp hU
  have hp := dualPair_setIntegral_tendsto S G
    (fun n => normDecreasingCompositionLp P hP hbound (U n))
    g (normDecreasingCompositionLp P hP hbound u) hG hcomp
  have heq (f : Lp (V →L[ℝ] ℝ) 2 μ) (v : Lp V 2 μ) :
      (∫ x in S, f x (normDecreasingCompositionLp P hP hbound v x) ∂μ) =
        ∫ x in S, f x (P (v x)) ∂μ := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae
      (normDecreasingCompositionLp_ae P hP hbound v)] with x hx
    exact congrArg (f x) hx
  simpa only [heq] using hp

/-- Nonlinear pairings converge on every ordered closed time subinterval. -/
theorem normDecreasingComposition_pair_intervalIntegral_tendsto
    {ι : Type*} {l : Filter ι} (a b : ℝ)
    (P : V → V) (hP : Continuous P) (hbound : ∀ v, ‖P v‖ ≤ ‖v‖)
    (G : ι → Lp (V →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b)))
    (U : ι → Lp V 2 (volume.restrict (Ioo a b)))
    (g : Lp (V →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b)))
    (u : Lp V 2 (volume.restrict (Ioo a b)))
    (hG : Tendsto G l (𝓝 g)) (hU : Tendsto U l (𝓝 u))
    (r t : ℝ) (hr : r ∈ Icc a b) (ht : t ∈ Icc a b) (hrt : r ≤ t) :
    Tendsto (fun n => ∫ τ in r..t, G n τ (P (U n τ))) l
      (𝓝 (∫ τ in r..t, g τ (P (u τ)))) := by
  have hsub : Ioo r t ⊆ Ioo a b :=
    fun _ hx => ⟨hr.1.trans_lt hx.1, hx.2.trans_le ht.2⟩
  have hp := normDecreasingComposition_pair_setIntegral_tendsto
    (Ioo r t) P hP hbound G U g u hG hU
  rw [Measure.restrict_restrict_of_subset hsub] at hp
  simpa only [intervalIntegral.integral_of_le hrt, integral_Ioc_eq_integral_Ioo] using hp

/-- The actual form integrand with a nonlinear test is integrable. -/
theorem measurableEnergyForm_nonlinear_pair_integrable
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : HilbertTriple V H) (A : MeasurableEnergyForm T) (μ : Measure ℝ)
    (P : V → V) (hP : Continuous P) (hbound : ∀ v, ‖P v‖ ≤ ‖v‖)
    (u : Lp V 2 μ) :
    Integrable (fun t => A.formOperator t (u t) (P (u t))) μ := by
  apply (normDecreasingComposition_pair_integrable
    P hP hbound u (A.timeAction μ u)).congr
  filter_upwards [A.timeAction_apply_ae u] with t ht
  exact congrArg (fun f : V →L[ℝ] ℝ => f (P (u t))) ht

/-- Strong convergence of energy paths passes their actual nonlinear form
pairings to the limit on every subinterval. -/
theorem measurableEnergyForm_nonlinear_intervalIntegral_tendsto
    {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : HilbertTriple V H) (A : MeasurableEnergyForm T)
    {l : Filter ι} (a b : ℝ)
    (P : V → V) (hP : Continuous P) (hbound : ∀ v, ‖P v‖ ≤ ‖v‖)
    (U : ι → Lp V 2 (volume.restrict (Ioo a b)))
    (u : Lp V 2 (volume.restrict (Ioo a b)))
    (hU : Tendsto U l (𝓝 u))
    (r t : ℝ) (hr : r ∈ Icc a b) (ht : t ∈ Icc a b) (hrt : r ≤ t) :
    Tendsto (fun n => ∫ τ in r..t, A.formOperator τ (U n τ) (P (U n τ))) l
      (𝓝 (∫ τ in r..t, A.formOperator τ (u τ) (P (u τ)))) := by
  let μ : Measure ℝ := volume.restrict (Ioo a b)
  have htime := ((A.timeAction μ).continuous.tendsto u).comp hU
  have hp := normDecreasingComposition_pair_intervalIntegral_tendsto a b
    P hP hbound (fun n => A.timeAction μ (U n)) U (A.timeAction μ u) u
    htime hU r t hr ht hrt
  have hsub : Ioo r t ⊆ Ioo a b :=
    fun _ hx => ⟨hr.1.trans_lt hx.1, hx.2.trans_le ht.2⟩
  have heq (v : Lp V 2 μ) :
      (∫ τ in r..t, A.timeAction μ v τ (P (v τ))) =
        ∫ τ in r..t, A.formOperator τ (v τ) (P (v τ)) := by
    simp only [intervalIntegral.integral_of_le hrt, integral_Ioc_eq_integral_Ioo]
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub
      (A.timeAction_apply_ae v)] with τ hτ
    exact congrArg (fun f : V →L[ℝ] ℝ => f (P (v τ))) hτ
  simpa only [heq] using hp

end MathLeanDirichletHeatKernelBounds.Internal.Variational
