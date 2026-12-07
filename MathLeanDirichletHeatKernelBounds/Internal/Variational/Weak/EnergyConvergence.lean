/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.ParabolicEnergy
public import Mathlib.Topology.MetricSpace.Pseudo.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

/-! Convergence lemmas for energy intersections and their scalar actions. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace EnergyIntersection

/-- The measurable time indicator is linear on the compatible energy
intersection. The proof identifies both Lp components through their actual
almost-everywhere representatives. -/
theorem timeIndicator_sub {V H : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    {Q : V →L[ℝ] H} {I : Set ℝ}
    (U W : EnergyIntersection Q I) (S : Set ℝ) (hS : MeasurableSet S) :
    timeIndicator (U - W) S hS = timeIndicator U S hS - timeIndicator W S hS := by
  apply Subtype.ext
  apply Prod.ext
  · apply Lp.ext
    filter_upwards [timeIndicator_fst_ae (U - W) S hS,
      timeIndicator_fst_ae U S hS, timeIndicator_fst_ae W S hS,
      Lp.coeFn_sub U.val.1 W.val.1,
      Lp.coeFn_sub (timeIndicator U S hS).val.1
        (timeIndicator W S hS).val.1] with t hsub hU hW hcoeff hcut
    rw [hsub]
    change S.indicator ((U.val.1 - W.val.1 : Lp V 2 (volume.restrict I)) : ℝ → V) t =
      ((timeIndicator U S hS).val.1 - (timeIndicator W S hS).val.1 :
        Lp V 2 (volume.restrict I)) t
    rw [hcut]
    simp only [Pi.sub_apply]
    rw [hU, hW]
    by_cases ht : t ∈ S
    · simp only [indicator_of_mem ht]
      exact hcoeff
    · simp only [indicator_of_notMem ht, sub_self]
  · apply Lp.ext
    filter_upwards [timeIndicator_snd_ae (U - W) S hS,
      timeIndicator_snd_ae U S hS, timeIndicator_snd_ae W S hS,
      Lp.coeFn_sub U.val.2 W.val.2,
      Lp.coeFn_sub (timeIndicator U S hS).val.2
        (timeIndicator W S hS).val.2] with t hsub hU hW hcoeff hcut
    rw [hsub]
    change S.indicator ((U.val.2 - W.val.2 : Lp H ∞ (volume.restrict I)) : ℝ → H) t =
      ((timeIndicator U S hS).val.2 - (timeIndicator W S hS).val.2 :
        Lp H ∞ (volume.restrict I)) t
    rw [hcut]
    simp only [Pi.sub_apply]
    rw [hU, hW]
    by_cases ht : t ∈ S
    · simp only [indicator_of_mem ht]
      exact hcoeff
    · simp only [indicator_of_notMem ht, sub_self]

/-- Cutting off a difference is contractive in the maximum energy norm. -/
theorem norm_timeIndicator_sub_le {V H : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    {Q : V →L[ℝ] H} {I : Set ℝ}
    (U W : EnergyIntersection Q I) (S : Set ℝ) (hS : MeasurableSet S) :
    ‖timeIndicator U S hS - timeIndicator W S hS‖ ≤ ‖U - W‖ := by
  rw [← timeIndicator_sub U W S hS]
  exact norm_timeIndicator_le (U - W) S hS

/-- For fixed measurable `S`, the time-indicator operator is 1-Lipschitz. -/
theorem timeIndicator_lipschitzWith {V H : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    {Q : V →L[ℝ] H} {I : Set ℝ}
    (S : Set ℝ) (hS : MeasurableSet S) :
    LipschitzWith 1 (fun U : EnergyIntersection Q I => timeIndicator U S hS) := by
  apply LipschitzWith.of_dist_le_mul
  intro U W
  simpa only [dist_eq_norm, NNReal.coe_one, one_mul] using
    norm_timeIndicator_sub_le U W S hS

/-- Continuity of the time-indicator operator. -/
theorem continuous_timeIndicator {V H : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    {Q : V →L[ℝ] H} {I : Set ℝ}
    (S : Set ℝ) (hS : MeasurableSet S) :
    Continuous (fun U : EnergyIntersection Q I => timeIndicator U S hS) :=
  (timeIndicator_lipschitzWith S hS).continuous

/-- A convergent family of energy paths remains convergent after a fixed
measurable time cutoff. -/
theorem tendsto_timeIndicator {V H ι : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    {Q : V →L[ℝ] H} {I : Set ℝ} {l : Filter ι}
    (U : ι → EnergyIntersection Q I) (W : EnergyIntersection Q I)
    (S : Set ℝ) (hS : MeasurableSet S)
    (hU : Tendsto U l (𝓝 W)) :
    Tendsto (fun i => timeIndicator (U i) S hS) l
      (𝓝 (timeIndicator W S hS)) :=
    ((continuous_timeIndicator S hS).tendsto W).comp hU

end EnergyIntersection

/-- Evaluation of normed continuous linear maps passes simultaneous operator
norm convergence and vector convergence to scalar convergence. -/
theorem continuousLinearMap_apply_tendsto {E ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {l : Filter ι}
    (Fₙ : ι → E →L[ℝ] ℝ) (F : E →L[ℝ] ℝ)
    (Uₙ : ι → E) (U : E)
    (hF : Tendsto Fₙ l (𝓝 F)) (hU : Tendsto Uₙ l (𝓝 U)) :
    Tendsto (fun i => Fₙ i (Uₙ i)) l (𝓝 (F U)) := by
  have hEval : Continuous (fun p : (E →L[ℝ] ℝ) × E => p.1 p.2) :=
    Continuous.clm_apply continuous_fst continuous_snd
  have hPair : Tendsto (fun i => (Fₙ i, Uₙ i)) l (𝓝 (F, U)) :=
    hF.prodMk_nhds hU
  simpa only [Function.comp_def] using (hEval.tendsto (F, U)).comp hPair

/-- Actual scalar actions converge when both the energy paths and their
continuous-linear functionals converge. The functional hypothesis is
operator-norm convergence in the continuous-linear-map topology. -/
theorem energyAction_tendsto {V H ι : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    {Q : V →L[ℝ] H} {I : Set ℝ} {l : Filter ι}
    (Fₙ : ι → EnergyIntersection Q I →L[ℝ] ℝ)
    (F : EnergyIntersection Q I →L[ℝ] ℝ)
    (Uₙ : ι → EnergyIntersection Q I) (U : EnergyIntersection Q I)
    (hF : Tendsto Fₙ l (𝓝 F)) (hU : Tendsto Uₙ l (𝓝 U)) :
    Tendsto (fun i => Fₙ i (Uₙ i)) l (𝓝 (F U)) :=
  continuousLinearMap_apply_tendsto Fₙ F Uₙ U hF hU

/-- Scalar actions of actual convergent energy paths after time localization. -/
theorem timeIndicator_energyAction_tendsto {V H ι : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    {Q : V →L[ℝ] H} {I : Set ℝ} {l : Filter ι}
    (S : Set ℝ) (hS : MeasurableSet S)
    (Fₙ : ι → EnergyIntersection Q I →L[ℝ] ℝ)
    (F : EnergyIntersection Q I →L[ℝ] ℝ)
    (Uₙ : ι → EnergyIntersection Q I) (U : EnergyIntersection Q I)
    (hF : Tendsto Fₙ l (𝓝 F)) (hU : Tendsto Uₙ l (𝓝 U)) :
    Tendsto (fun i => Fₙ i (EnergyIntersection.timeIndicator (Uₙ i) S hS)) l
      (𝓝 (F (EnergyIntersection.timeIndicator U S hS))) := by
  exact energyAction_tendsto Fₙ F
    (fun i => EnergyIntersection.timeIndicator (Uₙ i) S hS)
    (EnergyIntersection.timeIndicator U S hS)
    hF (EnergyIntersection.tendsto_timeIndicator Uₙ U S hS hU)

/-- Convergence in the parabolic energy norm follows from convergence of the
L²-in-time energy component and uniform convergence of arbitrary compatible
domain Hilbert traces. Compatibility is only almost everywhere; the uniform
trace bound is used only on the restricted measure. -/
theorem parabolicEnergy_tendsto_of_trace
    {d : ℕ} {s : ℝ} {D : Set (Space d)} {I : Set ℝ}
    (hD : MeasurableSet D) (hI : MeasurableSet I)
    (Uₙ : ℕ → ParabolicEnergy d s D I) (U : ParabolicEnergy d s D I)
    (hₙ : ℕ → ℝ → Lp ℝ 2 (volume.restrict D))
    (h : ℝ → Lp ℝ 2 (volume.restrict D))
    (haeₙ : ∀ n, hₙ n =ᵐ[volume.restrict I]
      (fun t => HsZero.toL2Domain s D (((Uₙ n).val.1 : ℝ → HsZero d s D) t)))
    (hae : h =ᵐ[volume.restrict I]
      (fun t => HsZero.toL2Domain s D ((U.val.1 : ℝ → HsZero d s D) t)))
    (hfst : Tendsto (fun n => (Uₙ n).val.1) atTop (𝓝 U.val.1))
    (htrace : TendstoUniformlyOn hₙ h atTop I) :
    Tendsto Uₙ atTop (𝓝 U) := by
  let : NormedAddCommGroup (HsZero d s D) := inferInstance
  let : InnerProductSpace ℝ (HsZero d s D) := inferInstance
  let Q : HsZero d s D →L[ℝ] Lp ℝ 2 (volume : Measure (Space d)) :=
    parabolicEnergyInclusion d s D
  let L : EnergyIntersection Q I →L[ℝ] Lp (HsZero d s D) 2 (volume.restrict I) :=
    (ContinuousLinearMap.fst ℝ (Lp (HsZero d s D) 2 (volume.restrict I))
      (Lp (Lp ℝ 2 (volume : Measure (Space d))) ∞ (volume.restrict I))).comp
      (energyIntersection Q I).subtypeL
  have hfstSub (n : ℕ) : (Uₙ n - U).val.1 = (Uₙ n).val.1 - U.val.1 :=
    map_sub L (Uₙ n) U
  have hfstNorm : Tendsto (fun n => ‖(Uₙ n - U).val.1‖) atTop (𝓝 (0 : ℝ)) := by
    simpa only [hfstSub] using tendsto_iff_norm_sub_tendsto_zero.mp hfst
  have htraceDiff (n : ℕ) :
      (fun t => hₙ n t - h t) =ᵐ[volume.restrict I]
      (fun t => HsZero.toL2Domain s D
        (((Uₙ n - U).val.1 : ℝ → HsZero d s D) t)) := by
    have hpoint : ((Uₙ n - U).val.1 : ℝ → HsZero d s D) =ᵐ[volume.restrict I]
        (fun t => ((Uₙ n).val.1 : ℝ → HsZero d s D) t -
          (U.val.1 : ℝ → HsZero d s D) t) := by
      have heq := congrArg
        (fun v : Lp (HsZero d s D) 2 (volume.restrict I) =>
          (v : ℝ → HsZero d s D)) (hfstSub n)
      exact heq.eventuallyEq.trans (Lp.coeFn_sub (Uₙ n).val.1 U.val.1)
    filter_upwards [haeₙ n, hae, hpoint] with t hnt ht hpt
    have hv := (congrArg (HsZero.toL2DomainCLM s D) hpt).trans
      (map_sub (HsZero.toL2DomainCLM s D) _ _)
    exact (congrArg₂ (fun x y : Lp ℝ 2 (volume.restrict D) => x - y) hnt ht).trans
      hv.symm
  have hnorm : Tendsto (fun n => ‖Uₙ n - U‖) atTop (𝓝 (0 : ℝ)) := by
    apply Metric.tendsto_nhds.2
    intro ε hε
    let δ : ℝ := ε / 2
    have hδ : 0 < δ := by dsimp [δ]; linarith
    have hfirstSmall : ∀ᶠ n : ℕ in atTop, ‖(Uₙ n - U).val.1‖ < δ :=
      hfstNorm.eventually (gt_mem_nhds hδ)
    have htraceSmall : ∀ᶠ n : ℕ in atTop, ∀ t ∈ I, dist (h t) (hₙ n t) < δ :=
      Metric.tendstoUniformlyOn_iff.mp htrace δ hδ
    filter_upwards [hfirstSmall, htraceSmall] with n hnFirst hnTrace
    have hbound : ∀ᵐ t ∂volume.restrict I,
        ‖hₙ n t - h t‖ ≤ δ := by
      filter_upwards [ae_restrict_mem hI] with t ht
      have hsmall : ‖hₙ n t - h t‖ < δ := by
        rw [← dist_eq_norm, dist_comm]
        exact hnTrace t ht
      exact hsmall.le
    have henergy := parabolicEnergy_norm_le_of_trace_bound hD (Uₙ n - U)
      (fun t => hₙ n t - h t) (htraceDiff n) δ hδ.le hbound
    have hmax : max ‖(Uₙ n - U).val.1‖ δ ≤ δ :=
      max_le hnFirst.le le_rfl
    have hsmall : ‖Uₙ n - U‖ < ε := by
      calc
        ‖Uₙ n - U‖ ≤ max ‖(Uₙ n - U).val.1‖ δ := henergy
        _ ≤ δ := hmax
        _ < ε := by dsimp [δ]; linarith
    simpa only [dist_eq_norm, sub_zero, Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg (Uₙ n - U))] using hsmall
  exact tendsto_iff_norm_sub_tendsto_zero.mpr hnorm

end MathLeanDirichletHeatKernelBounds.Internal.Variational
