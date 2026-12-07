/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.EnergyMollification
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.EnergyIntersectionComplete
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.L2IntegralRepresentation
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.ReflectedTensorCurve

/-! Transposition of the actual time mollifier against energy tests. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set
open scoped ENNReal

/-- The normalized time bump is even, so its two reflected kernel expressions
agree. -/
theorem timeMollifier_sub_symm (ε : ℝ) (hε : 0 < ε) (t x : ℝ) :
    timeMollifier ε hε (t - x) = timeMollifier ε hε (x - t) := by
  change (timeBump ε hε).normed volume (t - x) =
    (timeBump ε hε).normed volume (x - t)
  simpa only [neg_sub] using (timeBump ε hε).normed_neg (μ := volume) (x - t)

/-- Averaging a literal indicator is integration of the reflected kernel over
the indicated set. -/
theorem timeMollify_indicator_eq_reflected_integral {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ε : ℝ) (hε : 0 < ε) (S : Set ℝ) (hS : MeasurableSet S)
    (f : ℝ → E) (x : ℝ) :
    timeMollify ε hε (S.indicator f) x =
      ∫ t in S, timeMollifier ε hε (t - x) • f t := by
  rw [timeMollify, convolution_lsmul_swap, ← integral_indicator hS]
  apply integral_congr_ae
  filter_upwards with t
  rw [timeMollifier_sub_symm ε hε x t]
  by_cases ht : t ∈ S
  · simp only [indicator_of_mem ht]
  · simp only [indicator_of_notMem ht, smul_zero]

/-- The reflected kernel times an integrable vector path is jointly Bochner
integrable when the second time measure is finite. -/
theorem integrable_reflected_timeMollifier_smul {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ε : ℝ) (hε : 0 < ε) (μ ν : Measure ℝ) [IsFiniteMeasure μ]
    (f : ℝ → E) (hf : Integrable f ν) :
    Integrable (fun z : ℝ × ℝ => timeMollifier ε hε (z.1 - z.2) • f z.1)
      (ν.prod μ) := by
  obtain ⟨C, hC⟩ := (timeMollifier_compact ε hε).exists_bound_of_continuous
    (timeMollifier_smooth ε hε).continuous
  have hk : AEStronglyMeasurable
      (fun z : ℝ × ℝ => timeMollifier ε hε (z.1 - z.2)) (ν.prod μ) :=
    ((timeMollifier_smooth ε hε).continuous.comp
      (continuous_fst.sub continuous_snd)).aestronglyMeasurable
  exact (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] E →L[ℝ] E).integrable_of_bilin_of_bdd_left
    C hk (Filter.Eventually.of_forall fun z => hC _)
      (hf.comp_fst μ)

/-- The first component of the averaged time cutoff has the literal reflected
kernel representative, on any measurable original time set. -/
theorem energyTimeMollify_timeIndicator_fst_ae
    {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    (Q : V →L[ℝ] H) (I : Set ℝ) (hI : MeasurableSet I)
    (ε : ℝ) (hε : 0 < ε) (U : EnergyIntersection Q I)
    (S : Set ℝ) (hS : MeasurableSet S) (hSI : S ⊆ I) :
    ((energyTimeMollifyCLM Q I hI ε hε
      (EnergyIntersection.timeIndicator U S hS)).val.1 : ℝ → V) =ᵐ[volume.restrict I]
        fun x => ∫ t in S, timeMollifier ε hε (t - x) • U.val.1 t := by
  let W := EnergyIntersection.timeIndicator U S hS
  have hW : ∀ᵐ t ∂volume, t ∈ I →
      W.val.1 t = S.indicator (U.val.1 : ℝ → V) t :=
    (ae_restrict_iff' hI).1 (EnergyIntersection.timeIndicator_fst_ae U S hS)
  have hext : I.indicator (W.val.1 : ℝ → V) =ᵐ[volume]
      S.indicator (U.val.1 : ℝ → V) := by
    filter_upwards [hW] with t ht
    by_cases hti : t ∈ I
    · simpa only [indicator_of_mem hti] using ht hti
    · have hts : t ∉ S := fun h => hti (hSI h)
      simp only [indicator_of_notMem hti, indicator_of_notMem hts]
  have hm : timeMollify ε hε (I.indicator (W.val.1 : ℝ → V)) =
      timeMollify ε hε (S.indicator (U.val.1 : ℝ → V)) :=
    timeMollify_congr_ae ε hε hext
  have hout := energyTimeMollify_fst_ae Q I hI ε hε W
  filter_upwards [hout] with x hx
  change (energyTimeMollify Q I hI ε hε W).val.1 x = _
  exact hx.trans ((congrFun hm x).trans
    (timeMollify_indicator_eq_reflected_integral ε hε S hS _ x))

private theorem energyTimeMollify_eq_integral_of_curve
    {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    (Q : V →L[ℝ] H) (I : Set ℝ) (hI : MeasurableSet I)
    [IsFiniteMeasure (volume.restrict I)]
    (ε : ℝ) (hε : 0 < ε) (U : EnergyIntersection Q I)
    (S : Set ℝ) (hS : MeasurableSet S) (hSI : S ⊆ I)
    (R : ℝ → EnergyIntersection Q I) (hR : Integrable R (volume.restrict S))
    (hrep : ∀ᵐ t ∂volume.restrict S,
      ((R t).val.1 : ℝ → V) =ᵐ[volume.restrict I]
        fun x => timeMollifier ε hε (t - x) • U.val.1 t) :
    (∫ t in S, R t) = energyTimeMollifyCLM Q I hI ε hε
      (EnergyIntersection.timeIndicator U S hS) := by
  let π : EnergyIntersection Q I →L[ℝ] Lp V 2 (volume.restrict I) :=
    (ContinuousLinearMap.fst ℝ (Lp V 2 (volume.restrict I))
      (Lp H ∞ (volume.restrict I))).comp (energyIntersection Q I).subtypeL
  have hU : Integrable (U.val.1 : ℝ → V) (volume.restrict S) :=
    ((Lp.memLp U.val.1).integrable (by norm_num)).mono_measure
      (Measure.restrict_mono hSI le_rfl)
  have hprod := integrable_reflected_timeMollifier_smul ε hε
    (volume.restrict I) (volume.restrict S) (U.val.1 : ℝ → V) hU
  have hfirst : (∫ t in S, π (R t)) =
      (energyTimeMollifyCLM Q I hI ε hε
        (EnergyIntersection.timeIndicator U S hS)).val.1 :=
    l2_integral_eq_of_rep (volume.restrict I) (volume.restrict S)
      (fun t => π (R t)) (π.integrable_comp hR)
      (fun z : ℝ × ℝ => timeMollifier ε hε (z.1 - z.2) • U.val.1 z.1)
      hprod hrep _ (energyTimeMollify_timeIndicator_fst_ae Q I hI ε hε U S hS hSI)
  apply EnergyIntersection.ext_of_first_eq
  exact ((π.integral_comp_comm hR).symm).trans hfirst

/-- Integrating the actual reflected tensors gives exactly the energy average
of the time-cutoff test, in both compatible path components. -/
theorem integral_reflectedTensorOperator_eq_energyTimeMollify
    {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    (Q : V →L[ℝ] H) (I : Set ℝ) (hI : MeasurableSet I)
    [IsFiniteMeasure (volume.restrict I)]
    (ε : ℝ) (hε : 0 < ε) (U : EnergyIntersection Q I)
    (S : Set ℝ) (hS : MeasurableSet S) (hSI : S ⊆ I) :
    (∫ t in S, reflectedTensorOperator Q I ε hε t (U.val.1 t)) =
      energyTimeMollifyCLM Q I hI ε hε (EnergyIntersection.timeIndicator U S hS) := by
  apply energyTimeMollify_eq_integral_of_curve Q I hI ε hε U S hS hSI
  · exact reflectedTensorOperator_integrable_L2 Q I S hSI ε hε U.val.1
  · apply Filter.Eventually.of_forall
    intro t
    rw [reflectedTensorOperator_apply]
    exact EnergyIntersection.smoothTensor_fst_ae Q I _ _ _ _

/-- A continuous source functional commutes with the integrated reflected
tensor test. The right-hand side acts on the actual transposed mollification. -/
theorem integral_energyFunctional_reflectedTensorOperator
    {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    (Q : V →L[ℝ] H) (I : Set ℝ) (hI : MeasurableSet I)
    [IsFiniteMeasure (volume.restrict I)]
    (ε : ℝ) (hε : 0 < ε) (U : EnergyIntersection Q I)
    (S : Set ℝ) (hS : MeasurableSet S) (hSI : S ⊆ I)
    (F : EnergyIntersection Q I →L[ℝ] ℝ) :
    Integrable (fun t => F (reflectedTensorOperator Q I ε hε t (U.val.1 t)))
        (volume.restrict S) ∧
      (∫ t in S, F (reflectedTensorOperator Q I ε hε t (U.val.1 t))) =
        F (energyTimeMollifyCLM Q I hI ε hε (EnergyIntersection.timeIndicator U S hS)) := by
  have hR := reflectedTensorOperator_integrable_L2 Q I S hSI ε hε U.val.1
  refine ⟨F.integrable_comp hR, ?_⟩
  rw [F.integral_comp_comm hR,
    integral_reflectedTensorOperator_eq_energyTimeMollify Q I hI ε hε U S hS hSI]

end MathLeanDirichletHeatKernelBounds.Internal.Variational
