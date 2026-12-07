/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Hilbert.Forms
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.EnergyIdentityCore

/-! Strong L² convergence and restricted dual-pairing integrals. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Filter
open scoped ENNReal Interval Topology

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Strong L² convergence of both factors passes their actual representative
pairing integrals over any set to the limit. The restriction maps identify the
representatives on the restricted measure. -/
theorem dualPair_setIntegral_tendsto
    {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    {l : Filter ι} (S : Set α)
    (F : ι → Lp (V →L[ℝ] ℝ) 2 μ) (U : ι → Lp V 2 μ)
    (g : Lp (V →L[ℝ] ℝ) 2 μ) (u : Lp V 2 μ)
    (hF : Filter.Tendsto F l (nhds g))
    (hU : Filter.Tendsto U l (nhds u)) :
    Filter.Tendsto (fun n => ∫ x in S, F n x (U n x) ∂μ) l
      (nhds (∫ x in S, g x (u x) ∂μ)) := by
  let restrictDual : Lp (V →L[ℝ] ℝ) 2 μ →L[ℝ]
      Lp (V →L[ℝ] ℝ) 2 (μ.restrict S) :=
    LpToLpRestrictCLM α (V →L[ℝ] ℝ) ℝ μ 2 S
  let restrictVector : Lp V 2 μ →L[ℝ] Lp V 2 (μ.restrict S) :=
    LpToLpRestrictCLM α V ℝ μ 2 S
  have hF' : Filter.Tendsto (fun n => restrictDual (F n)) l
      (nhds (restrictDual g)) :=
    (restrictDual.continuous.tendsto g).comp hF
  have hU' : Filter.Tendsto (fun n => restrictVector (U n)) l
      (nhds (restrictVector u)) :=
    (restrictVector.continuous.tendsto u).comp hU
  have hpair := dualPair_integral_tendsto
    (fun n => restrictDual (F n)) (fun n => restrictVector (U n))
    (restrictDual g) (restrictVector u) hF' hU'
  have heq (G : Lp (V →L[ℝ] ℝ) 2 μ) (v : Lp V 2 μ) :
      (∫ x, restrictDual G x (restrictVector v x) ∂μ.restrict S) =
        ∫ x in S, G x (v x) ∂μ := by
    apply integral_congr_ae
    filter_upwards [LpToLpRestrictCLM_coeFn ℝ S G,
      LpToLpRestrictCLM_coeFn ℝ S v] with x hG hv
    rw [hG, hv]
  simpa only [heq] using hpair

/-- A measurable energy form's quadratic set-integrals converge under strong
L² convergence of the energy paths. The action is the actual representative
provided by `timeAction_apply_ae`. -/
theorem measurableEnergyForm_quadratic_setIntegral_tendsto
    {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : HilbertTriple V H) (A : MeasurableEnergyForm T) (μ : Measure ℝ)
    {l : Filter ι} (S : Set ℝ)
    (U : ι → Lp V 2 μ) (u : Lp V 2 μ)
    (hU : Filter.Tendsto U l (nhds u)) :
    Filter.Tendsto
      (fun n => ∫ t in S, A.formOperator t (U n t) (U n t) ∂μ) l
      (nhds (∫ t in S, A.formOperator t (u t) (u t) ∂μ)) := by
  have htime : Filter.Tendsto (fun n => A.timeAction μ (U n)) l
      (nhds (A.timeAction μ u)) :=
    ((A.timeAction μ).continuous.tendsto u).comp hU
  have hpair := dualPair_setIntegral_tendsto S
    (fun n => A.timeAction μ (U n)) U (A.timeAction μ u) u htime hU
  have heq (v : Lp V 2 μ) :
      (∫ t in S, A.timeAction μ v t (v t) ∂μ) =
        ∫ t in S, A.formOperator t (v t) (v t) ∂μ := by
    apply integral_congr_ae
    exact (A.timeAction_apply_ae v).filter_mono
      (ae_mono Measure.restrict_le_self) |>.mono fun t ht =>
        congrArg (fun f : V →L[ℝ] ℝ => f (v t)) ht
  simpa only [heq] using hpair

/-- The quadratic convergence lemma on a restricted open time interval gives
the corresponding actual interval-integral convergence on every closed
subinterval. -/
theorem measurableEnergyForm_quadratic_intervalIntegral_tendsto
    {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : HilbertTriple V H) (A : MeasurableEnergyForm T)
    {l : Filter ι} (a b : ℝ)
    (U : ι → Lp V 2 (volume.restrict (Set.Ioo a b)))
    (u : Lp V 2 (volume.restrict (Set.Ioo a b)))
    (hU : Filter.Tendsto U l (nhds u))
    (r t : ℝ) (hr : r ∈ Set.Icc a b) (ht : t ∈ Set.Icc a b)
    (hrt : r ≤ t) :
    Filter.Tendsto
      (fun n => ∫ s in r..t, A.formOperator s (U n s) (U n s)) l
      (nhds (∫ s in r..t, A.formOperator s (u s) (u s))) := by
  have hsubset : Set.Ioo r t ⊆ Set.Ioo a b := by
    intro s hs
    exact ⟨lt_of_le_of_lt hr.1 hs.1, lt_of_lt_of_le hs.2 ht.2⟩
  have hset := measurableEnergyForm_quadratic_setIntegral_tendsto
    T A (volume.restrict (Set.Ioo a b)) (Set.Ioo r t) U u hU
  have hset' : Filter.Tendsto
      (fun n => ∫ s, A.formOperator s (U n s) (U n s) ∂
        ((volume.restrict (Set.Ioo a b)).restrict (Set.Ioo r t))) l
      (nhds (∫ s, A.formOperator s (u s) (u s) ∂
        ((volume.restrict (Set.Ioo a b)).restrict (Set.Ioo r t)))) := hset
  rw [Measure.restrict_restrict_of_subset hsubset] at hset'
  have hset'' : Filter.Tendsto
      (fun n => ∫ s in Set.Ioo r t, A.formOperator s (U n s) (U n s)) l
      (nhds (∫ s in Set.Ioo r t, A.formOperator s (u s) (u s))) := hset'
  have heq (v : Lp V 2 (volume.restrict (Set.Ioo a b))) :
      (∫ s in Set.Ioo r t, A.formOperator s (v s) (v s)) =
        ∫ s in r..t, A.formOperator s (v s) (v s) := by
    rw [intervalIntegral.integral_of_le hrt, integral_Ioc_eq_integral_Ioo]
  simpa only [heq] using hset''

end MathLeanDirichletHeatKernelBounds.Internal.Variational
