/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.Mollification
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.BoundedEnergyPath
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.EnergyTimeExtension

/-! Bounded time averaging on the compatible energy intersection, for an
arbitrary measurable time set. Both components retain their literal
zero-extended mollification representatives. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set
open scoped ENNReal

private theorem lp_integral_sq_eq_norm_sq {E : Type*}
    [NormedAddCommGroup E] {μ : Measure ℝ} (f : Lp E 2 μ) :
    ∫ t, ‖f t‖ ^ 2 ∂μ = ‖f‖ ^ 2 := by
  have hi : 0 ≤ ∫ t, ‖f t‖ ^ 2 ∂μ := integral_nonneg (fun _ => sq_nonneg _)
  have hn : ‖f‖ = (∫ t, ‖f t‖ ^ 2 ∂μ) ^ (2 : ℝ)⁻¹ := by
    rw [Lp.norm_def, (Lp.memLp f).eLpNorm_eq_integral_rpow_norm (by norm_num)
      (by simp)]
    simp [ENNReal.toReal_ofReal, Real.rpow_nonneg hi]
  rw [hn, ← Real.rpow_natCast, ← Real.rpow_mul hi]
  norm_num

private theorem timeMollify_add_path {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (ε : ℝ) (hε : 0 < ε) (f g : ℝ → E)
    (hf : LocallyIntegrable f volume) (hg : LocallyIntegrable g volume) (t : ℝ) :
    timeMollify ε hε (fun x => f x + g x) t =
      timeMollify ε hε f t + timeMollify ε hε g t := by
  have hi (k : ℝ → E) (hk : LocallyIntegrable k volume) :
      Integrable (fun x => timeMollifier ε hε x • k (t - x)) volume :=
    (timeMollifier_compact ε hε).convolutionExists_left
      (ContinuousLinearMap.lsmul ℝ ℝ) (timeMollifier_smooth ε hε).continuous hk t
  simpa only [timeMollify, convolution_def, ContinuousLinearMap.lsmul_apply,
    smul_add] using integral_add (hi f hf) (hi g hg)

private theorem timeMollify_smul_path {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (ε : ℝ) (hε : 0 < ε) (c : ℝ) (f : ℝ → E)
    (hf : LocallyIntegrable f volume) (t : ℝ) :
    timeMollify ε hε (fun x => c • f x) t = c • timeMollify ε hε f t := by
  have hi : Integrable (fun x => timeMollifier ε hε x • f (t - x)) volume :=
    (timeMollifier_compact ε hε).convolutionExists_left
      (ContinuousLinearMap.lsmul ℝ ℝ) (timeMollifier_smooth ε hε).continuous hf t
  change (∫ x, timeMollifier ε hε x • (c • f (t - x))) =
    c • ∫ x, timeMollifier ε hε x • f (t - x)
  calc
    _ = ∫ x, c • (timeMollifier ε hε x • f (t - x)) := by
      apply integral_congr_ae
      filter_upwards with x
      simp [smul_smul, mul_comm]
    _ = _ := integral_smul c _

/-- For every positive radius, the literal zero-extended averages of a
compatible pair again form a compatible pair. The output components are the
actual Bochner averages, and its maximum norm does not increase. -/
theorem exists_energyTimeMollify
    {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    (Q : V →L[ℝ] H) (I : Set ℝ) (hI : MeasurableSet I)
    (ε : ℝ) (hε : 0 < ε) (U : EnergyIntersection Q I) :
    ∃ W : EnergyIntersection Q I,
      (W.val.1 : ℝ → V) =ᵐ[volume.restrict I]
        timeMollify ε hε (I.indicator (U.val.1 : ℝ → V)) ∧
      (W.val.2 : ℝ → H) =ᵐ[volume.restrict I]
        timeMollify ε hε (I.indicator (U.val.2 : ℝ → H)) ∧
      ‖W‖ ≤ ‖U‖ := by
  let f : ℝ → V := I.indicator (U.val.1 : ℝ → V)
  let g : ℝ → H := I.indicator (U.val.2 : ℝ → H)
  have hf : MemLp f 2 volume :=
    (memLp_indicator_iff_restrict hI.nullMeasurableSet).2 (Lp.memLp U.val.1)
  have hg : MemLp g ∞ volume :=
    (memLp_indicator_iff_restrict hI.nullMeasurableSet).2 (Lp.memLp U.val.2)
  have hUcompat : ∀ᵐ t ∂volume.restrict I, Q (U.val.1 t) = U.val.2 t := U.property
  have hcompatOnI : ∀ᵐ t ∂volume, t ∈ I → Q (U.val.1 t) = U.val.2 t :=
    (ae_restrict_iff' hI).1 hUcompat
  have hcompat : (fun t => Q (f t)) =ᵐ[volume] g := by
    filter_upwards [hcompatOnI] with t ht
    by_cases hti : t ∈ I
    · simpa only [f, g, Set.indicator_of_mem hti] using ht hti
    · simp only [f, g, Set.indicator_of_notMem hti, map_zero]
  let hVmem : MemLp (timeMollify ε hε f) 2 volume :=
    timeMollify_memLp ε hε f hf
  let v : Lp V 2 (volume.restrict I) :=
    (hVmem.mono_measure Measure.restrict_le_self).toLp (timeMollify ε hε f)
  have hv : (v : ℝ → V) =ᵐ[volume.restrict I] timeMollify ε hε f :=
    (hVmem.mono_measure Measure.restrict_le_self).coeFn_toLp
  let vGlobal : Lp V 2 volume := hVmem.toLp (timeMollify ε hε f)
  have hvGlobal : (vGlobal : ℝ → V) =ᵐ[volume] timeMollify ε hε f :=
    hVmem.coeFn_toLp
  let fGlobal : Lp V 2 volume := hf.toLp f
  have hfGlobal : (fGlobal : ℝ → V) =ᵐ[volume] f := hf.coeFn_toLp
  have hfGlobalNorm : ‖fGlobal‖ = ‖U.val.1‖ := by
    rw [Lp.norm_toLp, Lp.norm_def]
    exact congrArg ENNReal.toReal (eLpNorm_indicator_eq_eLpNorm_restrict hI.nullMeasurableSet)
  have hvGlobalSq : ‖vGlobal‖ ^ 2 =
      ∫ t, ‖timeMollify ε hε f t‖ ^ 2 := by
    calc
      ‖vGlobal‖ ^ 2 = ∫ t, ‖vGlobal t‖ ^ 2 :=
        (lp_integral_sq_eq_norm_sq vGlobal).symm
      _ = ∫ t, ‖timeMollify ε hε f t‖ ^ 2 := by
        apply integral_congr_ae
        filter_upwards [hvGlobal] with t ht
        rw [ht]
  have hfGlobalSq : ∫ t, ‖f t‖ ^ 2 = ‖fGlobal‖ ^ 2 := by
    calc
      ∫ t, ‖f t‖ ^ 2 = ∫ t, ‖fGlobal t‖ ^ 2 := by
        apply integral_congr_ae
        filter_upwards [hfGlobal] with t ht
        rw [← ht]
      _ = ‖fGlobal‖ ^ 2 := lp_integral_sq_eq_norm_sq fGlobal
  have hvGlobalNorm : ‖vGlobal‖ ≤ ‖U.val.1‖ := by
    have hsquare : ‖vGlobal‖ ^ 2 ≤ ‖U.val.1‖ ^ 2 := by
      calc
        ‖vGlobal‖ ^ 2 = ∫ t, ‖timeMollify ε hε f t‖ ^ 2 := hvGlobalSq
        _ ≤ ∫ t, ‖f t‖ ^ 2 := timeMollify_integral_sq_le ε hε f hf
        _ = ‖fGlobal‖ ^ 2 := hfGlobalSq
        _ = ‖U.val.1‖ ^ 2 := congrArg (fun x : ℝ => x ^ 2) hfGlobalNorm
    nlinarith [norm_nonneg vGlobal, norm_nonneg U.val.1]
  have hvNorm : ‖v‖ ≤ ‖vGlobal‖ := by
    rw [Lp.norm_toLp, Lp.norm_toLp]
    exact ENNReal.toReal_mono hVmem.eLpNorm_ne_top
      (eLpNorm_mono_measure (timeMollify ε hε f) Measure.restrict_le_self)
  have hvBound : ‖v‖ ≤ ‖U.val.1‖ := hvNorm.trans hvGlobalNorm
  have hboundRestr : ∀ᵐ t ∂volume.restrict I, ‖U.val.2 t‖ ≤ ‖U.val.2‖ :=
    ae_le_lpNorm_exponent_top (Lp.memLp U.val.2)
  have hboundOnI : ∀ᵐ t ∂volume, t ∈ I → ‖U.val.2 t‖ ≤ ‖U.val.2‖ :=
    (ae_restrict_iff' hI).1 hboundRestr
  have hboundG : ∀ᵐ t ∂volume, ‖g t‖ ≤ ‖U.val.2‖ := by
    filter_upwards [hboundOnI] with t ht
    by_cases hti : t ∈ I
    · simpa only [g, Set.indicator_of_mem hti] using ht hti
    · simp only [g, Set.indicator_of_notMem hti, norm_zero]
      exact norm_nonneg _
  have havgBound (t : ℝ) :
      ‖timeMollify ε hε g t‖ ≤ ‖U.val.2‖ :=
    timeMollify_norm_le_of_ae ε hε g hg.aestronglyMeasurable
      ‖U.val.2‖ (norm_nonneg _) hboundG t
  have havgCompat (t : ℝ) :
      Q (timeMollify ε hε f t) = timeMollify ε hε g t := by
    have hm := timeMollify_map ε hε Q f (hf.locallyIntegrable (by norm_num)) t
    exact hm.symm.trans (congrFun (timeMollify_congr_ae ε hε hcompat) t)
  have hboundImage : ∀ᵐ t ∂volume.restrict I,
      ‖Q (v t)‖ ≤ ‖U.val.2‖ := by
    filter_upwards [hv] with t ht
    calc
      ‖Q (v t)‖ = ‖Q (timeMollify ε hε f t)‖ := by rw [ht]
      _ = ‖timeMollify ε hε g t‖ := congrArg norm (havgCompat t)
      _ ≤ ‖U.val.2‖ := havgBound t
  obtain ⟨W, hWfst, hWnorm⟩ :=
    EnergyIntersection.exists_of_ae_bound Q I v ‖U.val.2‖ (norm_nonneg _) hboundImage
  have hfirst : (W.val.1 : ℝ → V) =ᵐ[volume.restrict I]
      timeMollify ε hε f := by
    filter_upwards [hv] with t ht
    exact (congrArg (fun x : Lp V 2 (volume.restrict I) => x t) hWfst).trans ht
  have hsecond : (W.val.2 : ℝ → H) =ᵐ[volume.restrict I]
      timeMollify ε hε g := by
    filter_upwards [W.property, hv] with t hw ht
    calc
      W.val.2 t = Q (W.val.1 t) := hw.symm
      _ = Q (timeMollify ε hε f t) :=
        congrArg Q ((congrArg (fun x : Lp V 2 (volume.restrict I) => x t) hWfst).trans ht)
      _ = timeMollify ε hε g t := havgCompat t
  have hnorm : ‖W‖ ≤ ‖U‖ := by
    calc
      ‖W‖ ≤ max ‖v‖ ‖U.val.2‖ := hWnorm
      _ ≤ max ‖U.val.1‖ ‖U.val.2‖ := max_le_max hvBound le_rfl
      _ = ‖U‖ := rfl
  exact ⟨W, hfirst, hsecond, hnorm⟩

/-- The bounded energy-intersection representative of the literal zero-extended
time average. -/
noncomputable def energyTimeMollify
    {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    (Q : V →L[ℝ] H) (I : Set ℝ) (hI : MeasurableSet I)
    (ε : ℝ) (hε : 0 < ε) (U : EnergyIntersection Q I) :
    EnergyIntersection Q I :=
  Classical.choose (exists_energyTimeMollify Q I hI ε hε U)

theorem energyTimeMollify_fst_ae
    {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    (Q : V →L[ℝ] H) (I : Set ℝ) (hI : MeasurableSet I)
    (ε : ℝ) (hε : 0 < ε) (U : EnergyIntersection Q I) :
    (energyTimeMollify Q I hI ε hε U).val.1 =ᵐ[volume.restrict I]
      timeMollify ε hε (I.indicator (U.val.1 : ℝ → V)) := by
  exact (Classical.choose_spec (exists_energyTimeMollify Q I hI ε hε U)).1

theorem energyTimeMollify_snd_ae
    {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    (Q : V →L[ℝ] H) (I : Set ℝ) (hI : MeasurableSet I)
    (ε : ℝ) (hε : 0 < ε) (U : EnergyIntersection Q I) :
    (energyTimeMollify Q I hI ε hε U).val.2 =ᵐ[volume.restrict I]
      timeMollify ε hε (I.indicator (U.val.2 : ℝ → H)) := by
  exact (Classical.choose_spec (exists_energyTimeMollify Q I hI ε hε U)).2.1

theorem energyTimeMollify_norm_le
    {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    (Q : V →L[ℝ] H) (I : Set ℝ) (hI : MeasurableSet I)
    (ε : ℝ) (hε : 0 < ε) (U : EnergyIntersection Q I) :
    ‖energyTimeMollify Q I hI ε hε U‖ ≤ ‖U‖ :=
  (Classical.choose_spec (exists_energyTimeMollify Q I hI ε hε U)).2.2

namespace EnergyIntersection

/-- Compatibility determines the pivot class uniquely from the energy class. -/
theorem ext_of_first_eq
    {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    {Q : V →L[ℝ] H} {I : Set ℝ} {U W : EnergyIntersection Q I}
    (h : U.val.1 = W.val.1) : U = W := by
  apply Subtype.ext
  apply Prod.ext
  · exact h
  · apply Lp.ext
    have hfun : ∀ t, U.val.1 t = W.val.1 t :=
      fun t => congrArg (fun f : Lp V 2 (volume.restrict I) => f t) h
    filter_upwards [U.property, W.property] with t hU hW
    exact hU.symm.trans ((congrArg Q (hfun t)).trans hW)

end EnergyIntersection

theorem energyTimeMollify_fst_add
    {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    (Q : V →L[ℝ] H) (I : Set ℝ) (hI : MeasurableSet I)
    (ε : ℝ) (hε : 0 < ε) (U W : EnergyIntersection Q I) :
    (energyTimeMollify Q I hI ε hε (U + W)).val.1 =
      (energyTimeMollify Q I hI ε hε U).val.1 +
        (energyTimeMollify Q I hI ε hε W).val.1 := by
  let f : ℝ → V := I.indicator (U.val.1 : ℝ → V)
  let g : ℝ → V := I.indicator (W.val.1 : ℝ → V)
  let h : ℝ → V := I.indicator ((U + W).val.1 : ℝ → V)
  have hf : MemLp f 2 volume :=
    (memLp_indicator_iff_restrict hI.nullMeasurableSet).2 (Lp.memLp U.val.1)
  have hg : MemLp g 2 volume :=
    (memLp_indicator_iff_restrict hI.nullMeasurableSet).2 (Lp.memLp W.val.1)
  have hsource : h =ᵐ[volume] fun t => f t + g t := by
    have hinput := (ae_restrict_iff' hI).1 (Lp.coeFn_add U.val.1 W.val.1)
    filter_upwards [hinput] with t ht
    by_cases hti : t ∈ I
    · simpa only [h, f, g, Set.indicator_of_mem hti,
        Submodule.coe_add, Prod.fst_add, Pi.add_apply] using ht hti
    · simp only [h, f, g, Set.indicator_of_notMem hti, add_zero]
  have hconv : timeMollify ε hε h =ᵐ[volume]
      (fun t => timeMollify ε hε f t + timeMollify ε hε g t) := by
    have hsame := timeMollify_congr_ae ε hε hsource
    filter_upwards [Filter.Eventually.of_forall (fun t =>
      timeMollify_add_path ε hε f g (hf.locallyIntegrable (by norm_num))
        (hg.locallyIntegrable (by norm_num)) t)] with t ht
    exact (congrFun hsame t).trans ht
  apply Lp.ext
  filter_upwards [energyTimeMollify_fst_ae Q I hI ε hε (U + W),
    energyTimeMollify_fst_ae Q I hI ε hε U,
    energyTimeMollify_fst_ae Q I hI ε hε W,
    ae_restrict_of_ae hconv,
    Lp.coeFn_add (energyTimeMollify Q I hI ε hε U).val.1
      (energyTimeMollify Q I hI ε hε W).val.1] with t hsum hU hW havg hadd
  calc
    (energyTimeMollify Q I hI ε hε (U + W)).val.1 t = timeMollify ε hε h t := hsum
    _ = timeMollify ε hε f t + timeMollify ε hε g t := havg
    _ = (energyTimeMollify Q I hI ε hε U).val.1 t +
        (energyTimeMollify Q I hI ε hε W).val.1 t := by rw [hU, hW]
    _ = ((energyTimeMollify Q I hI ε hε U).val.1 +
        (energyTimeMollify Q I hI ε hε W).val.1) t := hadd.symm

theorem energyTimeMollify_fst_smul
    {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    (Q : V →L[ℝ] H) (I : Set ℝ) (hI : MeasurableSet I)
    (ε : ℝ) (hε : 0 < ε) (c : ℝ) (U : EnergyIntersection Q I) :
    (energyTimeMollify Q I hI ε hε (c • U)).val.1 =
      c • (energyTimeMollify Q I hI ε hε U).val.1 := by
  let f : ℝ → V := I.indicator (U.val.1 : ℝ → V)
  let g : ℝ → V := I.indicator ((c • U).val.1 : ℝ → V)
  have hf : MemLp f 2 volume :=
    (memLp_indicator_iff_restrict hI.nullMeasurableSet).2 (Lp.memLp U.val.1)
  have hsource : g =ᵐ[volume] fun t => c • f t := by
    have hinput := (ae_restrict_iff' hI).1 (Lp.coeFn_smul c U.val.1)
    filter_upwards [hinput] with t ht
    by_cases hti : t ∈ I
    · simp only [g, f, Set.indicator_of_mem hti, Submodule.coe_smul]
      change (c • U.val.1 : Lp V 2 (volume.restrict I)) t = c • U.val.1 t
      exact ht hti
    · simp only [g, f, Set.indicator_of_notMem hti, smul_zero]
  have hconv : timeMollify ε hε g =ᵐ[volume]
      (fun t => c • timeMollify ε hε f t) := by
    have hsame := timeMollify_congr_ae ε hε hsource
    filter_upwards [Filter.Eventually.of_forall (fun t =>
      timeMollify_smul_path ε hε c f (hf.locallyIntegrable (by norm_num)) t)] with t ht
    exact (congrFun hsame t).trans ht
  apply Lp.ext
  filter_upwards [energyTimeMollify_fst_ae Q I hI ε hε (c • U),
    energyTimeMollify_fst_ae Q I hI ε hε U, ae_restrict_of_ae hconv,
    Lp.coeFn_smul c (energyTimeMollify Q I hI ε hε U).val.1] with t hscaled hU havg hsmul
  calc
    (energyTimeMollify Q I hI ε hε (c • U)).val.1 t = timeMollify ε hε g t := hscaled
    _ = c • timeMollify ε hε f t := havg
    _ = c • (energyTimeMollify Q I hI ε hε U).val.1 t := by rw [hU]
    _ = (c • (energyTimeMollify Q I hI ε hε U).val.1) t := hsmul.symm

/-- The literal bounded time averages act linearly on the full compatible
energy intersection. -/
def energyTimeMollifyLinearMap
    {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    (Q : V →L[ℝ] H) (I : Set ℝ) (hI : MeasurableSet I)
    (ε : ℝ) (hε : 0 < ε) :
    EnergyIntersection Q I →ₗ[ℝ] EnergyIntersection Q I where
  toFun := energyTimeMollify Q I hI ε hε
  map_add' := by
    intro U W
    apply EnergyIntersection.ext_of_first_eq
    exact energyTimeMollify_fst_add Q I hI ε hε U W
  map_smul' := by
    intro c U
    apply EnergyIntersection.ext_of_first_eq
    exact energyTimeMollify_fst_smul Q I hI ε hε c U

/-- A continuous linear contraction on the full maximum-norm energy
intersection, for every positive radius and measurable time set. -/
def energyTimeMollifyCLM
    {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    (Q : V →L[ℝ] H) (I : Set ℝ) (hI : MeasurableSet I)
    (ε : ℝ) (hε : 0 < ε) :
    EnergyIntersection Q I →L[ℝ] EnergyIntersection Q I := by
  apply (energyTimeMollifyLinearMap Q I hI ε hε).mkContinuous 1
  intro U
  change ‖energyTimeMollify Q I hI ε hε U‖ ≤ 1 * ‖U‖
  simpa only [one_mul] using energyTimeMollify_norm_le Q I hI ε hε U

@[simp] theorem energyTimeMollifyCLM_apply
    {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    (Q : V →L[ℝ] H) (I : Set ℝ) (hI : MeasurableSet I)
    (ε : ℝ) (hε : 0 < ε) (U : EnergyIntersection Q I) :
    energyTimeMollifyCLM Q I hI ε hε U = energyTimeMollify Q I hI ε hε U := rfl

theorem energyTimeMollifyCLM_norm_le_one
    {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    (Q : V →L[ℝ] H) (I : Set ℝ) (hI : MeasurableSet I)
    (ε : ℝ) (hε : 0 < ε) :
    ‖energyTimeMollifyCLM Q I hI ε hε‖ ≤ 1 := by
  exact (energyTimeMollifyLinearMap Q I hI ε hε).mkContinuous_norm_le
    (by norm_num) (fun U => by
      change ‖energyTimeMollify Q I hI ε hε U‖ ≤ 1 * ‖U‖
      simpa only [one_mul] using energyTimeMollify_norm_le Q I hI ε hε U)

end MathLeanDirichletHeatKernelBounds.Internal.Variational
end

