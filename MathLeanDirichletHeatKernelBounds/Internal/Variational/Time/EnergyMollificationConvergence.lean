/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.EnergyMollification
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.MollificationLp
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.EnergyConvergence

/-! Strong first-component convergence for the actual compatible energy-time
mollification operator. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Filter Set
open scoped ENNReal Topology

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

/-- The first component of the actual compatible time average is an L²
contraction, independently of the pivot component in the maximum norm. -/
theorem energyTimeMollify_fst_norm_le
    {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    (Q : V →L[ℝ] H) (I : Set ℝ) (hI : MeasurableSet I)
    (ε : ℝ) (hε : 0 < ε) (U : EnergyIntersection Q I) :
    ‖(energyTimeMollifyCLM Q I hI ε hε U).val.1‖ ≤ ‖U.val.1‖ := by
  let f : ℝ → V := I.indicator (U.val.1 : ℝ → V)
  have hf : MemLp f 2 volume :=
    (memLp_indicator_iff_restrict hI.nullMeasurableSet).2 (Lp.memLp U.val.1)
  have hVmem : MemLp (timeMollify ε hε f) 2 volume :=
    timeMollify_memLp ε hε f hf
  let vGlobal : Lp V 2 volume := hVmem.toLp (timeMollify ε hε f)
  have hvGlobal : (vGlobal : ℝ → V) =ᵐ[volume] timeMollify ε hε f :=
    hVmem.coeFn_toLp
  have hVrestrict : MemLp (timeMollify ε hε f) 2 (volume.restrict I) :=
    hVmem.mono_measure Measure.restrict_le_self
  let v : Lp V 2 (volume.restrict I) := hVrestrict.toLp (timeMollify ε hε f)
  have hv : (v : ℝ → V) =ᵐ[volume.restrict I] timeMollify ε hε f :=
    hVrestrict.coeFn_toLp
  have hactual : (energyTimeMollify Q I hI ε hε U).val.1 = v := by
    apply Lp.ext
    filter_upwards [energyTimeMollify_fst_ae Q I hI ε hε U, hv] with t ht hv
    exact ht.trans hv.symm
  have hfGlobal : (hf.toLp f : ℝ → V) =ᵐ[volume] f := hf.coeFn_toLp
  have hfGlobalNorm : ‖hf.toLp f‖ = ‖U.val.1‖ := by
    rw [Lp.norm_toLp, Lp.norm_def]
    exact congrArg ENNReal.toReal (eLpNorm_indicator_eq_eLpNorm_restrict hI.nullMeasurableSet)
  have hvGlobalSq : ‖vGlobal‖ ^ 2 = ∫ t, ‖timeMollify ε hε f t‖ ^ 2 := by
    calc
      ‖vGlobal‖ ^ 2 = ∫ t, ‖vGlobal t‖ ^ 2 :=
        (lp_integral_sq_eq_norm_sq vGlobal).symm
      _ = ∫ t, ‖timeMollify ε hε f t‖ ^ 2 := by
        apply integral_congr_ae
        filter_upwards [hvGlobal] with t ht
        rw [ht]
  have hfGlobalSq : ∫ t, ‖f t‖ ^ 2 = ‖hf.toLp f‖ ^ 2 := by
    calc
      ∫ t, ‖f t‖ ^ 2 = ∫ t, ‖(hf.toLp f) t‖ ^ 2 := by
        apply integral_congr_ae
        filter_upwards [hfGlobal] with t ht
        rw [← ht]
      _ = ‖hf.toLp f‖ ^ 2 := lp_integral_sq_eq_norm_sq (hf.toLp f)
  have hvGlobalNorm : ‖vGlobal‖ ≤ ‖U.val.1‖ := by
    have hsquare : ‖vGlobal‖ ^ 2 ≤ ‖U.val.1‖ ^ 2 := by
      calc
        ‖vGlobal‖ ^ 2 = ∫ t, ‖timeMollify ε hε f t‖ ^ 2 := hvGlobalSq
        _ ≤ ∫ t, ‖f t‖ ^ 2 := timeMollify_integral_sq_le ε hε f hf
        _ = ‖hf.toLp f‖ ^ 2 := hfGlobalSq
        _ = ‖U.val.1‖ ^ 2 := congrArg (fun x : ℝ => x ^ 2) hfGlobalNorm
    nlinarith [norm_nonneg vGlobal, norm_nonneg U.val.1]
  have hvRestrNorm : ‖v‖ ≤ ‖vGlobal‖ := by
    rw [Lp.norm_toLp, Lp.norm_toLp]
    exact ENNReal.toReal_mono hVmem.eLpNorm_ne_top
      (eLpNorm_mono_measure (timeMollify ε hε f) Measure.restrict_le_self)
  calc
    ‖(energyTimeMollifyCLM Q I hI ε hε U).val.1‖ = ‖v‖ := by
      simpa only [energyTimeMollifyCLM_apply] using congrArg norm hactual
    _ ≤ ‖vGlobal‖ := hvRestrNorm
    _ ≤ ‖U.val.1‖ := hvGlobalNorm

/-- For a fixed compatible path, the first component of the actual averaged
paths converges strongly in L² on every measurable time set. -/
theorem energyTimeMollify_fst_tendsto
    {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    (Q : V →L[ℝ] H) (I : Set ℝ) (hI : MeasurableSet I)
    (U : EnergyIntersection Q I) :
    Tendsto
      (fun n : ℕ =>
        (energyTimeMollifyCLM Q I hI (timeMollifyRadius n)
          (timeMollifyRadius_pos n) U).val.1)
      atTop (𝓝 U.val.1) := by
  obtain ⟨F, hF, hFconv⟩ := exists_timeMollify_L2_approximation I hI U.val.1
  have hactual (n : ℕ) :
      (energyTimeMollifyCLM Q I hI (timeMollifyRadius n)
        (timeMollifyRadius_pos n) U).val.1 =ᵐ[volume.restrict I]
        timeMollify (timeMollifyRadius n) (timeMollifyRadius_pos n)
          (I.indicator (U.val.1 : ℝ → V)) := by
    simpa only [energyTimeMollifyCLM_apply] using
      energyTimeMollify_fst_ae Q I hI (timeMollifyRadius n)
        (timeMollifyRadius_pos n) U
  have hEq (n : ℕ) :
      (energyTimeMollifyCLM Q I hI (timeMollifyRadius n)
        (timeMollifyRadius_pos n) U).val.1 = F n := by
    apply Lp.ext
    filter_upwards [hactual n, hF n] with t ht hFt
    exact ht.trans hFt.symm
  exact Filter.Tendsto.congr' (Eventually.of_forall fun n => (hEq n).symm) hFconv

/-- Strong first-component convergence passes through the actual averaged
operator when its radius tends to zero, without full energy-norm convergence. -/
theorem energyTimeMollify_fst_tendsto_of_tendsto
    {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    (Q : V →L[ℝ] H) (I : Set ℝ) (hI : MeasurableSet I)
    (Uₙ : ℕ → EnergyIntersection Q I) (U₀ : EnergyIntersection Q I)
    (hUₙ : Tendsto (fun n => (Uₙ n).val.1) atTop (𝓝 U₀.val.1)) :
    Tendsto
      (fun n : ℕ =>
        (energyTimeMollifyCLM Q I hI (timeMollifyRadius n)
          (timeMollifyRadius_pos n) (Uₙ n)).val.1)
      atTop (𝓝 U₀.val.1) := by
  let A (n : ℕ) := energyTimeMollifyCLM Q I hI
    (timeMollifyRadius n) (timeMollifyRadius_pos n)
  have hdiff : Tendsto (fun n : ℕ => (Uₙ n - U₀).val.1) atTop
      (𝓝 (0 : Lp V 2 (volume.restrict I))) := by
    have hsub : Tendsto (fun n : ℕ => (Uₙ n).val.1 - U₀.val.1) atTop
        (𝓝 (0 : Lp V 2 (volume.restrict I))) := by
      simpa only [sub_self] using hUₙ.sub
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => U₀.val.1) atTop (𝓝 U₀.val.1))
    exact hsub.congr' (Eventually.of_forall fun n => (show
      (Uₙ n - U₀).val.1 = (Uₙ n).val.1 - U₀.val.1 by rfl).symm)
  have hdiffNorm : Tendsto (fun n : ℕ => ‖(Uₙ n - U₀).val.1‖) atTop (𝓝 0) := by
    simpa only [sub_zero] using (tendsto_iff_norm_sub_tendsto_zero).1 hdiff
  have hfixed : Tendsto (fun n : ℕ => (A n U₀).val.1) atTop (𝓝 U₀.val.1) := by
    exact energyTimeMollify_fst_tendsto Q I hI U₀
  have hfixedNorm : Tendsto (fun n : ℕ => ‖(A n U₀).val.1 - U₀.val.1‖)
      atTop (𝓝 0) := (tendsto_iff_norm_sub_tendsto_zero).1 hfixed
  have hsplit (n : ℕ) : (A n (Uₙ n)).val.1 = (A n U₀).val.1 +
      (A n (Uₙ n - U₀)).val.1 := by
    calc
      (A n (Uₙ n)).val.1 = (A n (U₀ + (Uₙ n - U₀))).val.1 := by
        exact congrArg (fun W : EnergyIntersection Q I => (A n W).val.1)
          (by abel : Uₙ n = U₀ + (Uₙ n - U₀))
      _ = (A n U₀).val.1 + (A n (Uₙ n - U₀)).val.1 := by
        simpa only [A, energyTimeMollifyCLM_apply] using
          energyTimeMollify_fst_add Q I hI (timeMollifyRadius n)
            (timeMollifyRadius_pos n) U₀ (Uₙ n - U₀)
  have hbound (n : ℕ) :
      ‖(A n (Uₙ n)).val.1 - U₀.val.1‖ ≤
        ‖(A n U₀).val.1 - U₀.val.1‖ + ‖(Uₙ n - U₀).val.1‖ := by
    calc
      ‖(A n (Uₙ n)).val.1 - U₀.val.1‖ =
          ‖((A n U₀).val.1 - U₀.val.1) + (A n (Uₙ n - U₀)).val.1‖ := by
        rw [hsplit n]
        congr 1
        abel
      _ ≤ ‖(A n U₀).val.1 - U₀.val.1‖ + ‖(A n (Uₙ n - U₀)).val.1‖ :=
        norm_add_le _ _
      _ ≤ _ := add_le_add le_rfl
        (energyTimeMollify_fst_norm_le Q I hI (timeMollifyRadius n)
          (timeMollifyRadius_pos n) (Uₙ n - U₀))
  have hsum : Tendsto
      (fun n : ℕ => ‖(A n U₀).val.1 - U₀.val.1‖ + ‖(Uₙ n - U₀).val.1‖)
      atTop (𝓝 0) := by simpa only [add_zero] using hfixedNorm.add hdiffNorm
  have herror : Tendsto (fun n : ℕ => ‖(A n (Uₙ n)).val.1 - U₀.val.1‖)
      atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
      (fun n => norm_nonneg _) hbound
  exact (tendsto_iff_norm_sub_tendsto_zero).2 herror

namespace EnergyIntersection

/-- A measurable time cutoff contracts the L² norm of the first component. -/
theorem timeIndicator_fst_norm_le {V H : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    {Q : V →L[ℝ] H} {I : Set ℝ}
    (U : EnergyIntersection Q I) (S : Set ℝ) (hS : MeasurableSet S) :
    ‖(timeIndicator U S hS).val.1‖ ≤ ‖U.val.1‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [timeIndicator_fst_ae U S hS] with t ht
  rw [ht]
  exact norm_indicator_le_norm_self _ _

/-- First-component time indicators preserve strong L² convergence without
requiring convergence of the full energy-intersection norm. -/
theorem timeIndicator_fst_tendsto_of_tendsto {V H : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    {Q : V →L[ℝ] H} {I : Set ℝ}
    (Uₙ : ℕ → EnergyIntersection Q I) (U₀ : EnergyIntersection Q I)
    (S : Set ℝ) (hS : MeasurableSet S)
    (hUₙ : Tendsto (fun n => (Uₙ n).val.1) atTop (𝓝 U₀.val.1)) :
    Tendsto (fun n => (timeIndicator (Uₙ n) S hS).val.1) atTop
      (𝓝 (timeIndicator U₀ S hS).val.1) := by
  apply (tendsto_iff_norm_sub_tendsto_zero).2
  have hdiff : Tendsto
      (fun n => ‖(Uₙ n).val.1 - U₀.val.1‖) atTop (𝓝 0) :=
    (tendsto_iff_norm_sub_tendsto_zero).1 hUₙ
  have hbound (n : ℕ) :
      ‖(timeIndicator (Uₙ n) S hS).val.1 - (timeIndicator U₀ S hS).val.1‖ ≤
        ‖(Uₙ n).val.1 - U₀.val.1‖ := by
    have hcut :
        (timeIndicator (Uₙ n) S hS).val.1 - (timeIndicator U₀ S hS).val.1 =
          (timeIndicator (Uₙ n - U₀) S hS).val.1 := by
      calc
        _ = (timeIndicator (Uₙ n) S hS - timeIndicator U₀ S hS).val.1 := rfl
        _ = (timeIndicator (Uₙ n - U₀) S hS).val.1 := by
          rw [← timeIndicator_sub (Uₙ n) U₀ S hS]
    calc
      _ = ‖(timeIndicator (Uₙ n - U₀) S hS).val.1‖ := congrArg norm hcut
      _ ≤ ‖(Uₙ n - U₀).val.1‖ := timeIndicator_fst_norm_le (Uₙ n - U₀) S hS
      _ = ‖(Uₙ n).val.1 - U₀.val.1‖ := by rw [show
        (Uₙ n - U₀).val.1 = (Uₙ n).val.1 - U₀.val.1 by rfl]
  have herror : Tendsto
      (fun n => ‖(timeIndicator (Uₙ n) S hS).val.1 -
        (timeIndicator U₀ S hS).val.1‖) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdiff
      (fun n => norm_nonneg _) hbound
  exact herror

/-- Averaging time indicators preserves strong first-component convergence. -/
theorem timeIndicator_energyTimeMollify_fst_tendsto
    {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    {Q : V →L[ℝ] H} {I : Set ℝ} (hI : MeasurableSet I)
    (Uₙ : ℕ → EnergyIntersection Q I) (U₀ : EnergyIntersection Q I)
    (S : Set ℝ) (hS : MeasurableSet S)
    (hUₙ : Tendsto (fun n => (Uₙ n).val.1) atTop (𝓝 U₀.val.1)) :
    Tendsto
      (fun n => (energyTimeMollifyCLM Q I hI (timeMollifyRadius n)
        (timeMollifyRadius_pos n) (timeIndicator (Uₙ n) S hS)).val.1)
      atTop (𝓝 (timeIndicator U₀ S hS).val.1) := by
  exact energyTimeMollify_fst_tendsto_of_tendsto Q I hI
    (fun n => timeIndicator (Uₙ n) S hS) (timeIndicator U₀ S hS)
    (timeIndicator_fst_tendsto_of_tendsto Uₙ U₀ S hS hUₙ)

/-- Full energy norm contraction for averaging a measurable time indicator. -/
theorem timeIndicator_energyTimeMollify_norm_le
    {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    {Q : V →L[ℝ] H} {I : Set ℝ} (hI : MeasurableSet I)
    (U : EnergyIntersection Q I) (S : Set ℝ) (hS : MeasurableSet S)
    (n : ℕ) :
    ‖energyTimeMollifyCLM Q I hI (timeMollifyRadius n)
      (timeMollifyRadius_pos n) (timeIndicator U S hS)‖ ≤ ‖U‖ := by
  calc
    _ = ‖energyTimeMollify Q I hI (timeMollifyRadius n)
        (timeMollifyRadius_pos n) (timeIndicator U S hS)‖ := by
      simp only [energyTimeMollifyCLM_apply]
    _ ≤ ‖timeIndicator U S hS‖ :=
      energyTimeMollify_norm_le Q I hI (timeMollifyRadius n)
        (timeMollifyRadius_pos n) (timeIndicator U S hS)
    _ ≤ ‖U‖ := norm_timeIndicator_le U S hS

/-- A uniform full maximum-norm bound survives both the measurable time
indicator and the actual averaged indicator. -/
theorem timeIndicator_energyTimeMollify_norm_le_of_bound
    {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    {Q : V →L[ℝ] H} {I : Set ℝ} (hI : MeasurableSet I)
    (Uₙ : ℕ → EnergyIntersection Q I) (S : Set ℝ) (hS : MeasurableSet S)
    (M : ℝ) (hUₙ : ∀ n, ‖Uₙ n‖ ≤ M) :
    ∀ n, ‖energyTimeMollifyCLM Q I hI (timeMollifyRadius n)
      (timeMollifyRadius_pos n) (timeIndicator (Uₙ n) S hS)‖ ≤ M := by
  intro n
  exact (timeIndicator_energyTimeMollify_norm_le hI (Uₙ n) S hS n).trans (hUₙ n)

end EnergyIntersection

end MathLeanDirichletHeatKernelBounds.Internal.Variational
end
