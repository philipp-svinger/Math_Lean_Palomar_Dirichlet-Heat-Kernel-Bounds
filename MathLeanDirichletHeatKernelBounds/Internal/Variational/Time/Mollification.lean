/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.Extension
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Convex.Mul

/-! Compactly supported scalar kernels acting on Bochner time paths. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory
open scoped Convolution
open scoped ContDiff ENNReal

/-- The radius-`ε` smooth time bump. -/
def timeBump (ε : ℝ) (hε : 0 < ε) : ContDiffBump (0 : ℝ) :=
  ⟨ε / 2, ε, by positivity, by linarith⟩

/-- A nonnegative smooth compactly supported time kernel of integral one. -/
def timeMollifier (ε : ℝ) (hε : 0 < ε) : ℝ → ℝ :=
  (timeBump ε hε).normed volume

theorem timeMollifier_nonneg (ε : ℝ) (hε : 0 < ε) (t : ℝ) :
    0 ≤ timeMollifier ε hε t :=
  (timeBump ε hε).nonneg_normed t

theorem timeMollifier_integral (ε : ℝ) (hε : 0 < ε) :
    ∫ t, timeMollifier ε hε t = 1 :=
  (timeBump ε hε).integral_normed

theorem timeMollifier_smooth (ε : ℝ) (hε : 0 < ε) :
    ContDiff ℝ ∞ (timeMollifier ε hε) :=
  (timeBump ε hε).contDiff_normed

theorem timeMollifier_compact (ε : ℝ) (hε : 0 < ε) :
    HasCompactSupport (timeMollifier ε hε) :=
  (timeBump ε hε).hasCompactSupport_normed

theorem timeMollifier_support (ε : ℝ) (hε : 0 < ε) :
    tsupport (timeMollifier ε hε) = Metric.closedBall 0 ε :=
  (timeBump ε hε).tsupport_normed_eq

theorem timeMollifier_integrable (ε : ℝ) (hε : 0 < ε) :
    Integrable (timeMollifier ε hε) volume :=
  (timeBump ε hε).integrable_normed

theorem timeMollifier_memLp (ε : ℝ) (hε : 0 < ε) :
    MemLp (timeMollifier ε hε) 2 volume :=
  (timeMollifier_smooth ε hε).continuous.memLp_of_hasCompactSupport
    (timeMollifier_compact ε hε)

/-- Convolution with the scalar time kernel, defined also on locally integrable paths. -/
def timeMollify {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ε : ℝ) (hε : 0 < ε) (f : ℝ → E) : ℝ → E :=
  (timeMollifier ε hε) ⋆[ContinuousLinearMap.lsmul ℝ ℝ] f

/-- The convolution obtained by differentiating the scalar mollifier. -/
def timeMollifyKernelDerivative {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ε : ℝ) (hε : 0 < ε) (f : ℝ → E) : ℝ → E :=
  (deriv (timeMollifier ε hε)) ⋆[ContinuousLinearMap.lsmul ℝ ℝ] f

/-- Time convolution depends only on the a.e. class of the input path. -/
theorem timeMollify_congr_ae {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ε : ℝ) (hε : 0 < ε) {f g : ℝ → E} (hfg : f =ᵐ[volume] g) :
    timeMollify ε hε f = timeMollify ε hε g :=
  convolution_congr (ContinuousLinearMap.lsmul ℝ ℝ) Filter.EventuallyEq.rfl hfg

/-- The time average is smooth wherever the original path is locally integrable. -/
theorem timeMollify_smooth {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (ε : ℝ) (hε : 0 < ε) (f : ℝ → E)
    (hf : LocallyIntegrable f volume) :
    ContDiff ℝ ∞ (timeMollify ε hε f) :=
  (timeMollifier_compact ε hε).contDiff_convolution_left
    (ContinuousLinearMap.lsmul ℝ ℝ) (timeMollifier_smooth ε hε) hf

/-- Differentiation of the smooth time average falls on its scalar kernel. -/
theorem timeMollify_hasDerivAt {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (ε : ℝ) (hε : 0 < ε) (f : ℝ → E)
    (hf : LocallyIntegrable f volume) (t : ℝ) :
    HasDerivAt (timeMollify ε hε f)
      (((deriv (timeMollifier ε hε)) ⋆[ContinuousLinearMap.lsmul ℝ ℝ] f) t) t := by
  exact (timeMollifier_compact ε hε).hasDerivAt_convolution_left
    (ContinuousLinearMap.lsmul ℝ ℝ)
    ((timeMollifier_smooth ε hε).of_le (by norm_num)) hf t

/-- Continuous linear maps commute with the Bochner time average of a locally
integrable path. -/
theorem timeMollify_map {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (ε : ℝ) (hε : 0 < ε) (L : E →L[ℝ] F) (f : ℝ → E)
    (hf : LocallyIntegrable f volume) (t : ℝ) :
    timeMollify ε hε (fun x => L (f x)) t =
      L (timeMollify ε hε f t) := by
  have hi : Integrable (fun x => timeMollifier ε hε x • f (t - x)) volume :=
    (timeMollifier_compact ε hε).convolutionExists_left
      (ContinuousLinearMap.lsmul ℝ ℝ) (timeMollifier_smooth ε hε).continuous hf t
  change (∫ x, timeMollifier ε hε x • L (f (t - x))) =
    L (∫ x, timeMollifier ε hε x • f (t - x))
  simp_rw [← L.map_smul]
  exact L.integral_comp_comm hi

/-- Map compatibility for an actual global Bochner L² path. -/
theorem timeMollify_map_L2 {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (ε : ℝ) (hε : 0 < ε) (L : E →L[ℝ] F)
    (f : Lp E 2 (volume : Measure ℝ)) (t : ℝ) :
    timeMollify ε hε (fun x => L (f x)) t =
      L (timeMollify ε hε (f : ℝ → E) t) :=
  timeMollify_map ε hε L f ((Lp.memLp f).locallyIntegrable (by norm_num)) t

/-- A globally integrable Bochner path has a globally integrable smooth time average. -/
theorem timeMollify_integrable {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (ε : ℝ) (hε : 0 < ε) (f : ℝ → E) (hf : Integrable f volume) :
    Integrable (timeMollify ε hε f) volume :=
  (timeMollifier_integrable ε hε).integrable_convolution
    (ContinuousLinearMap.lsmul ℝ ℝ) hf

/-- Normalized time averaging preserves the Bochner integral of a globally
integrable path. -/
theorem timeMollify_integral {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (ε : ℝ) (hε : 0 < ε) (f : ℝ → E) (hf : Integrable f volume) :
    ∫ t, timeMollify ε hε f t = ∫ t, f t := by
  rw [timeMollify, integral_convolution (ContinuousLinearMap.lsmul ℝ ℝ)
    (timeMollifier_integrable ε hε) hf, timeMollifier_integral ε hε]
  simp

/-- The norm of a time average is bounded by the time average of the norm. -/
theorem timeMollify_norm_le_mollify_norm {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (ε : ℝ) (hε : 0 < ε) (f : ℝ → E) (t : ℝ) :
    ‖timeMollify ε hε f t‖ ≤ timeMollify ε hε (fun x => ‖f x‖) t := by
  simpa only [timeMollify, convolution_def, ContinuousLinearMap.lsmul_apply,
    norm_smul, Real.norm_eq_abs, abs_of_nonneg (timeMollifier_nonneg ε hε _),
    smul_eq_mul] using
    norm_integral_le_integral_norm (fun x => timeMollifier ε hε x • f (t - x))

/-- Normalized nonnegative time averaging is a contraction in Bochner L¹. -/
theorem timeMollify_L1_bound {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (ε : ℝ) (hε : 0 < ε) (f : ℝ → E) (hf : Integrable f volume) :
    (∫ t, ‖timeMollify ε hε f t‖) ≤ ∫ t, ‖f t‖ := by
  calc
    _ ≤ ∫ t, timeMollify ε hε (fun x => ‖f x‖) t :=
      integral_mono (timeMollify_integrable ε hε f hf).norm
        (timeMollify_integrable ε hε _ hf.norm)
        (timeMollify_norm_le_mollify_norm ε hε f)
    _ = _ := timeMollify_integral ε hε _ hf.norm

/-- Time averaging commutes with differences of locally integrable paths. -/
theorem timeMollify_sub {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (ε : ℝ) (hε : 0 < ε) (f g : ℝ → E)
    (hf : LocallyIntegrable f volume) (hg : LocallyIntegrable g volume) (t : ℝ) :
    timeMollify ε hε (fun x => f x - g x) t =
      timeMollify ε hε f t - timeMollify ε hε g t := by
  have hi (k : ℝ → E) (hk : LocallyIntegrable k volume) :
      Integrable (fun x => timeMollifier ε hε x • k (t - x)) volume :=
    (timeMollifier_compact ε hε).convolutionExists_left
      (ContinuousLinearMap.lsmul ℝ ℝ) (timeMollifier_smooth ε hε).continuous hk t
  simpa only [timeMollify, convolution_def, ContinuousLinearMap.lsmul_apply,
    smul_sub] using integral_sub (hi f hf) (hi g hg)

/-- The L¹ contraction also controls the difference of two time averages. -/
theorem timeMollify_L1_sub_bound {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (ε : ℝ) (hε : 0 < ε) (f g : ℝ → E)
    (hf : Integrable f volume) (hg : Integrable g volume) :
    (∫ t, ‖timeMollify ε hε f t - timeMollify ε hε g t‖) ≤
      ∫ t, ‖f t - g t‖ := by
  simpa only [timeMollify_sub ε hε f g hf.locallyIntegrable hg.locallyIntegrable] using
    timeMollify_L1_bound ε hε (fun t => f t - g t) (hf.sub hg)

/-- Hölder gives a pointwise bound for the average of a global L² path. -/
theorem timeMollify_pointwise_bound {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ε : ℝ) (hε : 0 < ε) (f : Lp E 2 (volume : Measure ℝ)) (t : ℝ) :
    ‖timeMollify ε hε (f : ℝ → E) t‖ₑ ≤
      ‖(ContinuousLinearMap.lsmul ℝ ℝ :
          ℝ →L[ℝ] E →L[ℝ] E)‖ₑ *
        eLpNorm (timeMollifier ε hε) 2 volume *
        eLpNorm (f : ℝ → E) 2 volume :=
  eNorm_convolution_le (ContinuousLinearMap.lsmul ℝ ℝ)
    (timeMollifier_memLp ε hε).aestronglyMeasurable
    (Lp.memLp f).aestronglyMeasurable t

/-- Jensen's inequality for the normalized time kernel, without boundedness or
support assumptions on the L² path. -/
theorem timeMollify_sq_norm_le {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (ε : ℝ) (hε : 0 < ε) (f : ℝ → E) (hf : MemLp f 2 volume) (t : ℝ) :
    ‖timeMollify ε hε f t‖ ^ 2 ≤
      timeMollify ε hε (fun x => ‖f x‖ ^ 2) t := by
  let w : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal (timeMollifier ε hε x)
  have hw : Measurable w := (timeMollifier_smooth ε hε).continuous.measurable.ennreal_ofReal
  have hwfin : ∀ᵐ x ∂volume, w x < ⊤ := Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top)
  have hwreal : ∀ x, (w x).toReal = timeMollifier ε hε x :=
    fun x => ENNReal.toReal_ofReal (timeMollifier_nonneg ε hε x)
  let ν : Measure ℝ := volume.withDensity w
  have : IsProbabilityMeasure ν := ⟨by
    change (volume.withDensity w) Set.univ = 1
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    change (∫⁻ x, ENNReal.ofReal (timeMollifier ε hε x)) = 1
    rw [← ofReal_integral_eq_lintegral_ofReal (timeMollifier_integrable ε hε)
      (Filter.Eventually.of_forall (timeMollifier_nonneg ε hε)),
      timeMollifier_integral]
    norm_num⟩
  have hi : Integrable (fun x => f (t - x)) ν := by
    apply (integrable_withDensity_iff_integrable_smul' hw hwfin).2
    simp_rw [hwreal]
    exact (timeMollifier_compact ε hε).convolutionExists_left
      (ContinuousLinearMap.lsmul ℝ ℝ) (timeMollifier_smooth ε hε).continuous
      (hf.locallyIntegrable (by norm_num)) t
  have hsq : Integrable (fun x => ‖f x‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 hf
  have hisq : Integrable (fun x => ‖f (t - x)‖ ^ 2) ν := by
    apply (integrable_withDensity_iff_integrable_smul' hw hwfin).2
    simp_rw [hwreal]
    exact (timeMollifier_compact ε hε).convolutionExists_left
      (ContinuousLinearMap.lsmul ℝ ℝ) (timeMollifier_smooth ε hε).continuous
      hsq.locallyIntegrable t
  have hj := ((convexOn_norm (E := E) convex_univ).pow
      (fun _ _ => norm_nonneg _) 2).map_integral_le
    (by fun_prop) isClosed_univ (Filter.Eventually.of_forall (fun _ => Set.mem_univ _))
    hi hisq
  change ‖∫ x, f (t - x) ∂ν‖ ^ 2 ≤ ∫ x, ‖f (t - x)‖ ^ 2 ∂ν at hj
  dsimp [ν] at hj
  rw [integral_withDensity_eq_integral_toReal_smul hw hwfin,
    integral_withDensity_eq_integral_toReal_smul hw hwfin] at hj
  simpa only [hwreal, timeMollify, convolution_def, ContinuousLinearMap.lsmul_apply] using hj

/-- Normalized time averaging preserves global L² membership. -/
theorem timeMollify_memLp {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (ε : ℝ) (hε : 0 < ε) (f : ℝ → E) (hf : MemLp f 2 volume) :
    MemLp (timeMollify ε hε f) 2 volume := by
  have hm := (timeMollify_smooth ε hε f (hf.locallyIntegrable (by norm_num))).continuous
  apply (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).2
  have hsq := (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 hf
  apply (timeMollify_integrable ε hε _ hsq).mono' (hm.norm.pow 2).aestronglyMeasurable
  exact Filter.Eventually.of_forall (fun t => by
    simpa only [Pi.pow_apply, Real.norm_eq_abs, abs_pow, abs_norm] using
      timeMollify_sq_norm_le ε hε f hf t)

/-- The global mean-square norm cannot increase under normalized time averaging. -/
theorem timeMollify_integral_sq_le {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (ε : ℝ) (hε : 0 < ε) (f : ℝ → E) (hf : MemLp f 2 volume) :
    (∫ t, ‖timeMollify ε hε f t‖ ^ 2) ≤ ∫ t, ‖f t‖ ^ 2 := by
  have hsq := (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 hf
  have hm := timeMollify_memLp ε hε f hf
  calc
    _ ≤ ∫ t, timeMollify ε hε (fun x => ‖f x‖ ^ 2) t :=
      integral_mono ((memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).1 hm)
        (timeMollify_integrable ε hε _ hsq) (timeMollify_sq_norm_le ε hε f hf)
    _ = _ := timeMollify_integral ε hε _ hsq

/-- On every bounded time interval, mollification of a global L² path is
again square integrable. -/
theorem timeMollify_memLp_restrict {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (ε : ℝ) (hε : 0 < ε) (f : Lp E 2 (volume : Measure ℝ))
    (a b : ℝ) :
    MemLp (timeMollify ε hε (f : ℝ → E)) 2
      ((volume : Measure ℝ).restrict (Set.Ioo a b)) := by
  have hcont : Continuous (timeMollify ε hε (f : ℝ → E)) :=
    (timeMollify_smooth ε hε f
      ((Lp.memLp f).locallyIntegrable (by norm_num))).continuous
  apply MemLp.of_eNorm_bound hcont.aestronglyMeasurable
    (C := ‖(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] E →L[ℝ] E)‖ₑ *
      eLpNorm (timeMollifier ε hε) 2 volume *
      eLpNorm (f : ℝ → E) 2 volume)
  · exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (by finiteness)
      (timeMollifier_memLp ε hε).eLpNorm_ne_top) (Lp.memLp f).eLpNorm_ne_top
  · exact Filter.Eventually.of_forall (timeMollify_pointwise_bound ε hε f)

/-- Compactly supported Bochner paths retain compact support after time
mollification, so their smooth averages are globally square integrable. -/
theorem timeMollify_memLp_of_compactSupport {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (ε : ℝ) (hε : 0 < ε) (f : ℝ → E)
    (hf : LocallyIntegrable f volume) (hfc : HasCompactSupport f) :
    MemLp (timeMollify ε hε f) 2 (volume : Measure ℝ) := by
  have hs : HasCompactSupport (timeMollify ε hε f) :=
    HasCompactSupport.convolution (ContinuousLinearMap.lsmul ℝ ℝ)
      (timeMollifier_compact ε hε) hfc
  exact (timeMollify_smooth ε hε f hf).continuous.memLp_of_hasCompactSupport hs

/-- Every bounded time truncation of a global L² path admits a globally L²
smooth mollification. This supplies compactly supported approximants without
assuming a pointwise compact support condition on the original representative. -/
theorem timeMollify_memLp_truncate {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (ε : ℝ) (hε : 0 < ε) (f : Lp E 2 (volume : Measure ℝ))
    (a b : ℝ) :
    MemLp (timeMollify ε hε ((Set.Ioo a b).indicator (f : ℝ → E))) 2
      (volume : Measure ℝ) := by
  have hlocal : LocallyIntegrable ((Set.Ioo a b).indicator (f : ℝ → E)) volume :=
    ((Lp.memLp f).locallyIntegrable (by norm_num)).indicator measurableSet_Ioo
  have hcompact : HasCompactSupport ((Set.Ioo a b).indicator (f : ℝ → E)) :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc
      (Set.support_indicator_subset.trans Set.Ioo_subset_Icc_self)
  exact timeMollify_memLp_of_compactSupport ε hε _ hlocal hcompact

/-- Mollifying a bounded time truncation enlarges its support by at most the
kernel radius. -/
theorem timeMollify_truncate_support {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ε : ℝ) (hε : 0 < ε) (f : ℝ → E) (a b : ℝ) :
    Function.support (timeMollify ε hε ((Set.Ioo a b).indicator f)) ⊆
      Set.Icc (a - ε) (b + ε) := by
  intro t ht
  have hker : Function.support (timeMollifier ε hε) ⊆
      Metric.closedBall (0 : ℝ) ε := by
    rw [← timeMollifier_support ε hε]
    exact subset_tsupport _
  have hf : Function.support ((Set.Ioo a b).indicator f) ⊆ Set.Icc a b :=
    Set.support_indicator_subset.trans Set.Ioo_subset_Icc_self
  obtain ⟨x, hx, y, hy, rfl⟩ :=
    (support_convolution_subset (ContinuousLinearMap.lsmul ℝ ℝ) ht)
  have hx' : -ε ≤ x ∧ x ≤ ε := by
    simpa [Metric.mem_closedBall, Real.dist_eq, abs_le] using hker hx
  have hy' := hf hy
  exact ⟨by dsimp; linarith [hx'.1, hy'.1], by dsimp; linarith [hx'.2, hy'.2]⟩

/-- A global L² path supported almost everywhere in a bounded interval has a
globally L² time mollification. The representative need not have pointwise
compact support. -/
theorem timeMollify_memLp_of_ae_boundedSupport {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (ε : ℝ) (hε : 0 < ε) (f : Lp E 2 (volume : Measure ℝ))
    (a b : ℝ)
    (hf : ∀ᵐ t ∂(volume : Measure ℝ), t ∉ Set.Ioo a b → (f : ℝ → E) t = 0) :
    MemLp (timeMollify ε hε (f : ℝ → E)) 2 (volume : Measure ℝ) := by
  have hfg : (f : ℝ → E) =ᵐ[volume] (Set.Ioo a b).indicator (f : ℝ → E) := by
    filter_upwards [hf] with t ht
    by_cases h : t ∈ Set.Ioo a b
    · simp [Set.indicator_of_mem h]
    · simp [Set.indicator, h, ht h]
  rw [timeMollify_congr_ae ε hε hfg]
  exact timeMollify_memLp_truncate ε hε f a b

/-- An a.e. bounded support suffices for the exact support bound on its
smooth time average. -/
theorem timeMollify_support_of_ae_boundedSupport {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ε : ℝ) (hε : 0 < ε) (f : ℝ → E) (a b : ℝ)
    (hf : ∀ᵐ t ∂(volume : Measure ℝ), t ∉ Set.Ioo a b → f t = 0) :
    Function.support (timeMollify ε hε f) ⊆ Set.Icc (a - ε) (b + ε) := by
  have hfg : f =ᵐ[volume] (Set.Ioo a b).indicator f := by
    filter_upwards [hf] with t ht
    by_cases h : t ∈ Set.Ioo a b
    · simp [Set.indicator_of_mem h]
    · simp [Set.indicator, h, ht h]
  rw [timeMollify_congr_ae ε hε hfg]
  exact timeMollify_truncate_support ε hε f a b

/-- The standard sequence of positive radii used for time regularization. -/
def timeMollifyRadius (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

theorem timeMollifyRadius_pos (n : ℕ) : 0 < timeMollifyRadius n := by
  unfold timeMollifyRadius
  positivity

/-- Time regularization recovers a Bochner L² path almost everywhere as the
radius decreases along the standard sequence. -/
theorem timeMollify_ae_tendsto {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f : Lp E 2 (volume : Measure ℝ)) :
    ∀ᵐ t ∂(volume : Measure ℝ),
      Filter.Tendsto
        (fun n => timeMollify (timeMollifyRadius n) (timeMollifyRadius_pos n)
          (f : ℝ → E) t) Filter.atTop (nhds (f t)) := by
  have hrad : Filter.Tendsto
      (fun n : ℕ => (timeBump (timeMollifyRadius n)
        (timeMollifyRadius_pos n)).rOut) Filter.atTop (nhds (0 : ℝ)) := by
    change Filter.Tendsto timeMollifyRadius Filter.atTop (nhds (0 : ℝ))
    exact tendsto_one_div_add_atTop_nhds_zero_nat
  have hratio : ∀ᶠ n : ℕ in Filter.atTop,
      (timeBump (timeMollifyRadius n) (timeMollifyRadius_pos n)).rOut ≤
        2 * (timeBump (timeMollifyRadius n) (timeMollifyRadius_pos n)).rIn := by
    exact Filter.Eventually.of_forall (fun n => by
      change timeMollifyRadius n ≤ 2 * (timeMollifyRadius n / 2)
      nlinarith)
  exact ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
    hrad hratio ((Lp.memLp f).locallyIntegrable (by norm_num))

/-- The same approximate-identity limit applies to all locally integrable paths. -/
theorem timeMollify_ae_tendsto_of_locallyIntegrable {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {ι : Type*} {l : Filter ι} (r : ι → ℝ) (hr : ∀ i, 0 < r i)
    (hr0 : Filter.Tendsto r l (nhds 0))
    (f : ℝ → E) (hf : LocallyIntegrable f volume) :
    ∀ᵐ t ∂(volume : Measure ℝ),
      Filter.Tendsto (fun i => timeMollify (r i) (hr i) f t) l (nhds (f t)) := by
  have hrad : Filter.Tendsto
      (fun i => (timeBump (r i) (hr i)).rOut) l (nhds (0 : ℝ)) := hr0
  have hratio : ∀ᶠ i in l,
      (timeBump (r i) (hr i)).rOut ≤ 2 * (timeBump (r i) (hr i)).rIn := by
    exact Filter.Eventually.of_forall (fun i => by
      change r i ≤ 2 * (r i / 2)
      linarith)
  exact ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable hrad hratio hf

/-- Global L¹ convergence for any Bochner integrable path and positive radii
tending to zero. The integrable minimum has the fixed majorant `2 * ‖f‖`;
the varying mollified norm is used only through its preserved integral. -/
theorem timeMollify_L1_tendsto_filter {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    (r : ι → ℝ) (hr : ∀ i, 0 < r i) (hr0 : Filter.Tendsto r l (nhds 0))
    (f : ℝ → E) (hf : Integrable f volume) :
    Filter.Tendsto (fun n : ι => ∫ t, ‖timeMollify (r n) (hr n) f t - f t‖)
      l (nhds (0 : ℝ)) := by
  let q : ℝ → ℝ := fun t => ‖f t‖
  let m : ι → ℝ → E := fun n => timeMollify (r n) (hr n) f
  let e : ι → ℝ → ℝ := fun n t => ‖m n t - f t‖
  let g : ι → ℝ → ℝ := fun n t => timeMollify (r n) (hr n) q t + q t
  let b : ℝ → ℝ := fun t => 2 * q t
  let v : ι → ℝ → ℝ := fun n t => min (b t) (g n t - e n t)
  have hq : Integrable q volume := hf.norm
  have hb : Integrable b volume := hq.const_mul 2
  have hm (n : ι) : Integrable (m n) volume := timeMollify_integrable _ _ f hf
  have he (n : ι) : Integrable (e n) volume := ((hm n).sub hf).norm
  have hg (n : ι) : Integrable (g n) volume :=
    (timeMollify_integrable _ _ q hq).add hq
  have heg (n : ι) (t : ℝ) : e n t ≤ g n t := by
    exact (norm_sub_le (m n t) (f t)).trans
      (add_le_add (timeMollify_norm_le_mollify_norm (r n) (hr n) f t) le_rfl)
  have hv0 (n : ι) (t : ℝ) : 0 ≤ v n t :=
    le_min (by dsimp [b, q]; positivity) (sub_nonneg.2 (heg n t))
  have hvb (n : ι) (t : ℝ) : ‖v n t‖ ≤ b t := by
    rw [Real.norm_eq_abs, abs_of_nonneg (hv0 n t)]
    exact min_le_left _ _
  have hvm (n : ι) : AEStronglyMeasurable (v n) volume :=
    (hb.aestronglyMeasurable.aemeasurable.min
      ((hg n).sub (he n)).aestronglyMeasurable.aemeasurable).aestronglyMeasurable
  have hv (n : ι) : Integrable (v n) volume :=
    hb.mono' (hvm n) (Filter.Eventually.of_forall (hvb n))
  have hvlim : ∀ᵐ t ∂volume,
      Filter.Tendsto (fun n => v n t) l (nhds (b t)) := by
    filter_upwards [timeMollify_ae_tendsto_of_locallyIntegrable r hr hr0 f hf.locallyIntegrable,
      timeMollify_ae_tendsto_of_locallyIntegrable r hr hr0 q hq.locallyIntegrable] with t ht hqt
    have het : Filter.Tendsto (fun n => e n t) l (nhds (0 : ℝ)) := by
      simpa [e, m] using (ht.sub_const (f t)).norm
    have hgt : Filter.Tendsto (fun n => g n t) l (nhds (b t)) := by
      have hval : q t + q t = b t := by dsimp [b]; ring
      simpa only [hval] using hqt.add_const (q t)
    simpa only [sub_zero, min_self] using
      (tendsto_const_nhds (x := b t)).min (hgt.sub het)
  have hvint := tendsto_integral_filter_of_dominated_convergence b
    (Filter.Eventually.of_forall hvm)
    (Filter.Eventually.of_forall (fun n => Filter.Eventually.of_forall (hvb n))) hb hvlim
  have hgint (n : ι) : (∫ t, g n t) = ∫ t, b t := by
    rw [show g n = fun t => timeMollify (r n) (hr n) q t + q t from rfl,
      integral_add (timeMollify_integrable _ _ q hq) hq, timeMollify_integral _ _ q hq]
    change (∫ t, q t) + (∫ t, q t) = ∫ t, 2 * q t
    rw [integral_const_mul]
    ring
  have hle (n : ι) : (∫ t, e n t) ≤ (∫ t, b t) - ∫ t, v n t := by
    rw [← hgint n, ← integral_sub (hg n) (hv n)]
    apply integral_mono (he n) ((hg n).sub (hv n))
    intro t
    have := min_le_right (b t) (g n t - e n t)
    change e n t ≤ g n t - min (b t) (g n t - e n t)
    linarith
  exact squeeze_zero (fun n => integral_nonneg (fun t => norm_nonneg _)) hle
    (by simpa using (tendsto_const_nhds (x := ∫ t, b t)).sub hvint)

/-- The existing sequence of radii recovers every Bochner integrable path in L¹. -/
theorem timeMollify_L1_tendsto {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f : ℝ → E) (hf : Integrable f volume) :
    Filter.Tendsto
      (fun n : ℕ => ∫ t,
        ‖timeMollify (timeMollifyRadius n) (timeMollifyRadius_pos n) f t - f t‖)
      Filter.atTop (nhds (0 : ℝ)) :=
  timeMollify_L1_tendsto_filter timeMollifyRadius timeMollifyRadius_pos
    tendsto_one_div_add_atTop_nhds_zero_nat f hf

/-- Global L¹ convergence restricts to any time set, in particular bounded intervals. -/
theorem timeMollify_restrict_L1_tendsto {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f : ℝ → E) (hf : Integrable f volume) (J : Set ℝ) :
    Filter.Tendsto
      (fun n : ℕ => ∫ t in J,
        ‖timeMollify (timeMollifyRadius n) (timeMollifyRadius_pos n) f t - f t‖)
      Filter.atTop (nhds (0 : ℝ)) := by
  have hbound (n : ℕ) :
      (∫ t in J,
        ‖timeMollify (timeMollifyRadius n) (timeMollifyRadius_pos n) f t - f t‖) ≤
      ∫ t, ‖timeMollify (timeMollifyRadius n) (timeMollifyRadius_pos n) f t - f t‖ :=
    integral_mono_measure Measure.restrict_le_self
      (Filter.Eventually.of_forall (fun t => norm_nonneg _))
      (((timeMollify_integrable _ _ f hf).sub hf).norm)
  exact squeeze_zero (fun n => integral_nonneg (fun t => norm_nonneg _)) hbound
    (timeMollify_L1_tendsto f hf)

/-- Zero extension gives L¹ convergence on the original interval for arbitrary
integrable data there, without any global, L², or uniform boundedness assumption. -/
theorem timeMollify_zeroExtend_L1_tendsto {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (a b : ℝ) (f : ℝ → E)
    (hf : Integrable f ((volume : Measure ℝ).restrict (Set.Ioo a b))) :
    Filter.Tendsto
      (fun n : ℕ => ∫ t in Set.Ioo a b,
        ‖timeMollify (timeMollifyRadius n) (timeMollifyRadius_pos n)
          ((Set.Ioo a b).indicator f) t - f t‖)
      Filter.atTop (nhds (0 : ℝ)) := by
  have hzero : Integrable ((Set.Ioo a b).indicator f) volume :=
    (integrable_indicator_iff measurableSet_Ioo).2 hf
  have heq (n : ℕ) :
      (∫ t in Set.Ioo a b,
        ‖timeMollify (timeMollifyRadius n) (timeMollifyRadius_pos n)
          ((Set.Ioo a b).indicator f) t - f t‖) =
      ∫ t in Set.Ioo a b,
        ‖timeMollify (timeMollifyRadius n) (timeMollifyRadius_pos n)
          ((Set.Ioo a b).indicator f) t - (Set.Ioo a b).indicator f t‖ := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [Set.indicator_of_mem ht]
  simpa only [heq] using
    timeMollify_restrict_L1_tendsto ((Set.Ioo a b).indicator f) hzero (Set.Ioo a b)

/-- Global L² convergence for an unrestricted Bochner L² path. The proof uses
Jensen domination and an integrable minimum to handle the varying majorant. -/
theorem timeMollify_tendsto_filter {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    (r : ι → ℝ) (hr : ∀ i, 0 < r i) (hr0 : Filter.Tendsto r l (nhds 0))
    (f : Lp E 2 (volume : Measure ℝ)) :
    Filter.Tendsto
      (fun n : ι => ∫ t,
        ‖timeMollify (r n) (hr n)
          (f : ℝ → E) t - f t‖ ^ 2)
      l (nhds (0 : ℝ)) := by
  let q : ℝ → ℝ := fun t => ‖f t‖ ^ 2
  let m : ι → ℝ → E := fun n =>
    timeMollify (r n) (hr n) (f : ℝ → E)
  let e : ι → ℝ → ℝ := fun n t => ‖m n t - f t‖ ^ 2
  let g : ι → ℝ → ℝ := fun n t =>
    2 * timeMollify (r n) (hr n) q t + 2 * q t
  let b : ℝ → ℝ := fun t => 4 * q t
  let v : ι → ℝ → ℝ := fun n t => min (b t) (g n t - e n t)
  have hq : Integrable q volume :=
    (memLp_two_iff_integrable_sq_norm (Lp.memLp f).aestronglyMeasurable).1 (Lp.memLp f)
  have hb : Integrable b volume := hq.const_mul 4
  have hm (n : ι) : MemLp (m n) 2 volume :=
    timeMollify_memLp _ _ _ (Lp.memLp f)
  have he (n : ι) : Integrable (e n) volume :=
    (memLp_two_iff_integrable_sq_norm ((hm n).sub (Lp.memLp f)).aestronglyMeasurable).1
      ((hm n).sub (Lp.memLp f))
  have hg (n : ι) : Integrable (g n) volume :=
    ((timeMollify_integrable _ _ q hq).const_mul 2).add (hq.const_mul 2)
  have heg (n : ι) (t : ℝ) : e n t ≤ g n t := by
    have hj := timeMollify_sq_norm_le (r n)
      (hr n) (f : ℝ → E) (Lp.memLp f) t
    have ht := norm_sub_le (m n t) (f t)
    have hn := norm_nonneg (m n t - f t)
    change ‖m n t‖ ^ 2 ≤ timeMollify _ _ q t at hj
    dsimp [e, g, q]
    nlinarith [sq_nonneg (‖m n t‖ - ‖f t‖)]
  have hv0 (n : ι) (t : ℝ) : 0 ≤ v n t :=
    le_min (by dsimp [b, q]; positivity) (sub_nonneg.2 (heg n t))
  have hvb (n : ι) (t : ℝ) : ‖v n t‖ ≤ b t := by
    rw [Real.norm_eq_abs, abs_of_nonneg (hv0 n t)]
    exact min_le_left _ _
  have hvm (n : ι) : AEStronglyMeasurable (v n) volume :=
    (hb.aestronglyMeasurable.aemeasurable.min
      ((hg n).sub (he n)).aestronglyMeasurable.aemeasurable).aestronglyMeasurable
  have hv (n : ι) : Integrable (v n) volume :=
    hb.mono' (hvm n) (Filter.Eventually.of_forall (hvb n))
  have hvlim : ∀ᵐ t ∂volume,
      Filter.Tendsto (fun n => v n t) l (nhds (b t)) := by
    filter_upwards [timeMollify_ae_tendsto_of_locallyIntegrable r hr hr0 (f : ℝ → E)
      ((Lp.memLp f).locallyIntegrable (by norm_num)),
      timeMollify_ae_tendsto_of_locallyIntegrable r hr hr0 q hq.locallyIntegrable] with t ht hqt
    have het : Filter.Tendsto (fun n => e n t) l (nhds (0 : ℝ)) := by
      simpa [e, m] using (ht.sub_const (f t)).norm.pow 2
    have hgt : Filter.Tendsto (fun n => g n t) l (nhds (b t)) := by
      have hval : 2 * q t + 2 * q t = b t := by dsimp [b]; ring
      simpa only [hval] using (hqt.const_mul 2).add_const (2 * q t)
    simpa only [sub_zero, min_self] using
      (tendsto_const_nhds (x := b t)).min (hgt.sub het)
  have hvint := tendsto_integral_filter_of_dominated_convergence b
    (Filter.Eventually.of_forall hvm)
    (Filter.Eventually.of_forall (fun n => Filter.Eventually.of_forall (hvb n))) hb hvlim
  have hgint (n : ι) : (∫ t, g n t) = ∫ t, b t := by
    rw [show g n = fun t => 2 * timeMollify (r n)
      (hr n) q t + 2 * q t from rfl,
      integral_add ((timeMollify_integrable _ _ q hq).const_mul 2) (hq.const_mul 2),
      integral_const_mul, integral_const_mul, timeMollify_integral _ _ q hq]
    change 2 * (∫ t, q t) + 2 * (∫ t, q t) = ∫ t, 4 * q t
    rw [integral_const_mul]
    ring
  have hle (n : ι) : (∫ t, e n t) ≤ (∫ t, b t) - ∫ t, v n t := by
    rw [← hgint n, ← integral_sub (hg n) (hv n)]
    apply integral_mono (he n) ((hg n).sub (hv n))
    intro t
    have := min_le_right (b t) (g n t - e n t)
    change e n t ≤ g n t - min (b t) (g n t - e n t)
    linarith
  exact squeeze_zero (fun n => integral_nonneg (fun t => sq_nonneg _)) hle
    (by simpa using (tendsto_const_nhds (x := ∫ t, b t)).sub hvint)

/-- The standard sequence of smooth averages converges globally in L². -/
theorem timeMollify_tendsto {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f : Lp E 2 (volume : Measure ℝ)) :
    Filter.Tendsto
      (fun n : ℕ => ∫ t,
        ‖timeMollify (timeMollifyRadius n) (timeMollifyRadius_pos n)
          (f : ℝ → E) t - f t‖ ^ 2)
      Filter.atTop (nhds (0 : ℝ)) :=
  timeMollify_tendsto_filter timeMollifyRadius timeMollifyRadius_pos
    tendsto_one_div_add_atTop_nhds_zero_nat f

/-- A continuous Bochner path is recovered at every time by the standard
sequence of normalized time averages. -/
theorem timeMollify_tendsto_continuous {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f : ℝ → E) (hf : Continuous f) (t : ℝ) :
    Filter.Tendsto
      (fun n => timeMollify (timeMollifyRadius n) (timeMollifyRadius_pos n) f t)
      Filter.atTop (nhds (f t)) := by
  have hrad : Filter.Tendsto
      (fun n : ℕ => (timeBump (timeMollifyRadius n)
        (timeMollifyRadius_pos n)).rOut) Filter.atTop (nhds (0 : ℝ)) := by
    change Filter.Tendsto timeMollifyRadius Filter.atTop (nhds (0 : ℝ))
    exact tendsto_one_div_add_atTop_nhds_zero_nat
  exact ContDiffBump.convolution_tendsto_right_of_continuous hrad hf t

/-- Normalized time averaging preserves a uniform norm bound, independently
of the mollifier radius. -/
theorem timeMollify_norm_le {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (ε : ℝ) (hε : 0 < ε) (f : ℝ → E)
    (hf : AEStronglyMeasurable f volume) (C : ℝ)
    (hC : ∀ t, ‖f t‖ ≤ C) (t : ℝ) :
    ‖timeMollify ε hε f t‖ ≤ C := by
  have hC0 : 0 ≤ C := (norm_nonneg (f t)).trans (hC t)
  have hs : Function.support (timeMollifier ε hε) ⊆
      Metric.ball (0 : ℝ) (ε + 1) := by
    intro x hx
    have hx' : x ∈ Metric.closedBall (0 : ℝ) ε := by
      rw [← timeMollifier_support ε hε]
      exact subset_tsupport _ hx
    simp only [Metric.mem_closedBall, Metric.mem_ball] at hx' ⊢
    linarith
  have h := dist_convolution_le (x₀ := t) (z₀ := (0 : E)) hC0 hs
    (timeMollifier_nonneg ε hε) (timeMollifier_integral ε hε) hf
    (fun x _ => by simpa only [dist_zero_right] using hC x)
  simpa only [timeMollify, dist_zero_right] using h

/-- An essential uniform bound on a Bochner path also bounds every time
average, since convolution only depends on its almost-everywhere class. -/
theorem timeMollify_norm_le_of_ae {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (ε : ℝ) (hε : 0 < ε) (f : ℝ → E)
    (hf : AEStronglyMeasurable f volume) (C : ℝ) (hC0 : 0 ≤ C)
    (hC : ∀ᵐ t ∂(volume : Measure ℝ), ‖f t‖ ≤ C) (t : ℝ) :
    ‖timeMollify ε hε f t‖ ≤ C := by
  let g : ℝ → E := fun x => if ‖hf.mk f x‖ ≤ C then hf.mk f x else 0
  have hgm : StronglyMeasurable g := by
    dsimp [g]
    exact StronglyMeasurable.ite
      (hf.stronglyMeasurable_mk.norm.measurableSet_le stronglyMeasurable_const)
      hf.stronglyMeasurable_mk stronglyMeasurable_const
  have hgf : f =ᵐ[volume] g := by
    filter_upwards [hf.ae_eq_mk, hC] with x hx hb
    simp only [g, ← hx, ite_eq_left hb]
  have hgb : ∀ x, ‖g x‖ ≤ C := by
    intro x
    by_cases hx : ‖hf.mk f x‖ ≤ C
    · simp [g, hx]
    · simpa [g, hx] using hC0
  rw [timeMollify_congr_ae ε hε hgf]
  exact timeMollify_norm_le ε hε g hgm.aestronglyMeasurable C hgb t

/-- An integrable Bochner path with an essential uniform bound has a globally
square-integrable time average, even when its support is unbounded. -/
theorem timeMollify_memLp_of_integrable_bounded {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (ε : ℝ) (hε : 0 < ε) (f : ℝ → E) (hf : Integrable f volume)
    (C : ℝ) (hC : 0 ≤ C)
    (hfC : ∀ᵐ t ∂(volume : Measure ℝ), ‖f t‖ ≤ C) :
    MemLp (timeMollify ε hε f) 2 (volume : Measure ℝ) := by
  have hcont : Continuous (timeMollify ε hε f) :=
    (timeMollify_smooth ε hε f hf.locallyIntegrable).continuous
  apply (memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable).2
  have hnorm : Integrable (fun t => ‖timeMollify ε hε f t‖) volume :=
    (timeMollify_integrable ε hε f hf).norm
  have hb : ∀ᵐ t ∂(volume : Measure ℝ),
      ‖(‖timeMollify ε hε f t‖ : ℝ)‖ ≤ C := by
    exact Filter.Eventually.of_forall (fun t => by
      simpa only [Real.norm_eq_abs, abs_norm] using
        timeMollify_norm_le_of_ae ε hε f hf.aestronglyMeasurable C hC hfC t)
  simpa only [pow_two] using
    hnorm.mul_bdd hcont.norm.aestronglyMeasurable hb

/-- On a bounded time interval, an essentially bounded L² path is recovered
in the integral-square sense by its time mollifications. -/
theorem timeMollify_bounded_local_L2_tendsto {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f : Lp E 2 (volume : Measure ℝ)) (a b C : ℝ) (hC : 0 ≤ C)
    (hfC : ∀ᵐ t ∂(volume : Measure ℝ), ‖f t‖ ≤ C) :
    Filter.Tendsto
      (fun n : ℕ => ∫ t in Set.Ioo a b,
        ‖timeMollify (timeMollifyRadius n) (timeMollifyRadius_pos n)
          (f : ℝ → E) t - f t‖ ^ 2)
      Filter.atTop (nhds (0 : ℝ)) := by
  let μ : Measure ℝ := (volume : Measure ℝ).restrict (Set.Ioo a b)
  have hcont (n : ℕ) : Continuous
      (timeMollify (timeMollifyRadius n) (timeMollifyRadius_pos n)
        (f : ℝ → E)) :=
    (timeMollify_smooth _ _ f
      ((Lp.memLp f).locallyIntegrable (by norm_num))).continuous
  have hmeas (n : ℕ) : AEStronglyMeasurable
      (fun t => ‖timeMollify (timeMollifyRadius n) (timeMollifyRadius_pos n)
        (f : ℝ → E) t - f t‖ ^ 2) μ := by
    exact (((hcont n).aestronglyMeasurable.sub
      (Lp.memLp f).aestronglyMeasurable).norm.pow 2).mono_measure
      Measure.restrict_le_self
  have hbound (n : ℕ) : ∀ᵐ t ∂μ,
      ‖(‖timeMollify (timeMollifyRadius n) (timeMollifyRadius_pos n)
        (f : ℝ → E) t - f t‖ ^ 2 : ℝ)‖ ≤ (2 * C) ^ 2 := by
    filter_upwards [ae_restrict_le hfC] with t ht
    have hm := timeMollify_norm_le_of_ae (timeMollifyRadius n)
      (timeMollifyRadius_pos n) (f : ℝ → E)
      (Lp.memLp f).aestronglyMeasurable C hC hfC t
    have htri := norm_sub_le
      (timeMollify (timeMollifyRadius n) (timeMollifyRadius_pos n)
        (f : ℝ → E) t) (f t)
    have hn : ‖timeMollify (timeMollifyRadius n) (timeMollifyRadius_pos n)
        (f : ℝ → E) t - f t‖ ≤ 2 * C := by linarith
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    nlinarith [norm_nonneg (timeMollify (timeMollifyRadius n)
      (timeMollifyRadius_pos n) (f : ℝ → E) t - f t)]
  have hlim : ∀ᵐ t ∂μ,
      Filter.Tendsto
        (fun n : ℕ => ‖timeMollify (timeMollifyRadius n)
          (timeMollifyRadius_pos n) (f : ℝ → E) t - f t‖ ^ 2)
        Filter.atTop (nhds (0 : ℝ)) := by
    filter_upwards [ae_restrict_le (timeMollify_ae_tendsto f)] with t ht
    have hsub : Filter.Tendsto
        (fun n : ℕ => timeMollify (timeMollifyRadius n)
          (timeMollifyRadius_pos n) (f : ℝ → E) t - f t)
        Filter.atTop (nhds (0 : E)) := by
      simpa only [sub_self] using ht.sub (tendsto_const_nhds (x := f t))
    simpa using (((continuous_norm.tendsto (0 : E)).comp hsub).pow 2)
  have hdc := tendsto_integral_of_dominated_convergence
    (μ := μ) (F := fun n t =>
      ‖timeMollify (timeMollifyRadius n) (timeMollifyRadius_pos n)
        (f : ℝ → E) t - f t‖ ^ 2)
    (f := fun _ => (0 : ℝ)) (fun _ => (2 * C) ^ 2)
    hmeas (integrable_const _) hbound hlim
  simpa [μ] using hdc

/-- A bounded L² path with a.e. bounded time support is recovered globally in
mean square. The common support of its mollifications lies in one fixed
enlarged interval. -/
theorem timeMollify_boundedSupport_global_L2_tendsto {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f : Lp E 2 (volume : Measure ℝ)) (a b C : ℝ) (hC : 0 ≤ C)
    (hfC : ∀ᵐ t ∂(volume : Measure ℝ), ‖f t‖ ≤ C)
    (hfs : ∀ᵐ t ∂(volume : Measure ℝ), t ∉ Set.Ioo a b → (f : ℝ → E) t = 0) :
    Filter.Tendsto
      (fun n : ℕ => ∫ t,
        ‖timeMollify (timeMollifyRadius n) (timeMollifyRadius_pos n)
          (f : ℝ → E) t - f t‖ ^ 2)
      Filter.atTop (nhds (0 : ℝ)) := by
  have hr (n : ℕ) : timeMollifyRadius n ≤ 1 := by
    unfold timeMollifyRadius
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)).2
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  let J := Set.Ioo (a - 2) (b + 2)
  have heq (n : ℕ) :
      (∫ t, ‖timeMollify (timeMollifyRadius n) (timeMollifyRadius_pos n)
        (f : ℝ → E) t - f t‖ ^ 2) =
      ∫ t in J, ‖timeMollify (timeMollifyRadius n) (timeMollifyRadius_pos n)
        (f : ℝ → E) t - f t‖ ^ 2 := by
    have hs := timeMollify_support_of_ae_boundedSupport
      (timeMollifyRadius n) (timeMollifyRadius_pos n) (f : ℝ → E) a b hfs
    calc
      (∫ t, ‖timeMollify (timeMollifyRadius n) (timeMollifyRadius_pos n)
        (f : ℝ → E) t - f t‖ ^ 2) =
          ∫ t, J.indicator (fun t =>
            ‖timeMollify (timeMollifyRadius n) (timeMollifyRadius_pos n)
              (f : ℝ → E) t - f t‖ ^ 2) t := by
        apply integral_congr_ae
        filter_upwards [hfs] with t ht
        by_cases hJ : t ∈ J
        · simp [Set.indicator_of_mem hJ]
        · have hf0 : (f : ℝ → E) t = 0 := ht (by
            intro hab
            exact hJ ⟨by linarith [hab.1], by linarith [hab.2]⟩)
          have hm0 : timeMollify (timeMollifyRadius n) (timeMollifyRadius_pos n)
              (f : ℝ → E) t = 0 := by
            by_contra hn
            have hmem := hs hn
            exact hJ ⟨by linarith [hmem.1, hr n],
              by linarith [hmem.2, hr n]⟩
          simp [Set.indicator, hJ, hf0, hm0]
      _ = ∫ t in J, ‖timeMollify (timeMollifyRadius n)
          (timeMollifyRadius_pos n) (f : ℝ → E) t - f t‖ ^ 2 :=
        integral_indicator measurableSet_Ioo
  have hfun : (fun n : ℕ => ∫ t,
        ‖timeMollify (timeMollifyRadius n) (timeMollifyRadius_pos n)
          (f : ℝ → E) t - f t‖ ^ 2) =
      (fun n : ℕ => ∫ t in J,
        ‖timeMollify (timeMollifyRadius n) (timeMollifyRadius_pos n)
          (f : ℝ → E) t - f t‖ ^ 2) := funext heq
  rw [hfun]
  exact timeMollify_bounded_local_L2_tendsto f (a - 2) (b + 2) C hC hfC

/-- A second regularization recovers the smooth, compactly supported
regularization of any bounded time truncation in global mean square. The
original L² path need not be bounded. -/
theorem timeMollify_truncate_iterated_L2_tendsto {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (ε : ℝ) (hε : 0 < ε) (f : Lp E 2 (volume : Measure ℝ)) (a b : ℝ) :
    Filter.Tendsto
      (fun n : ℕ => ∫ t,
        ‖timeMollify (timeMollifyRadius n) (timeMollifyRadius_pos n)
          (timeMollify ε hε ((Set.Ioo a b).indicator (f : ℝ → E))) t -
          timeMollify ε hε ((Set.Ioo a b).indicator (f : ℝ → E)) t‖ ^ 2)
      Filter.atTop (nhds (0 : ℝ)) := by
  let g : ℝ → E := timeMollify ε hε ((Set.Ioo a b).indicator (f : ℝ → E))
  have hg : MemLp g 2 (volume : Measure ℝ) :=
    timeMollify_memLp_truncate ε hε f a b
  have hlocal : LocallyIntegrable ((Set.Ioo a b).indicator (f : ℝ → E)) volume :=
    ((Lp.memLp f).locallyIntegrable (by norm_num)).indicator measurableSet_Ioo
  have hc : Continuous g := (timeMollify_smooth ε hε _ hlocal).continuous
  have hs : Function.support g ⊆ Set.Icc (a - ε) (b + ε) :=
    timeMollify_truncate_support ε hε (f : ℝ → E) a b
  have hcompact : HasCompactSupport g :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc hs
  obtain ⟨C, hC⟩ := hc.bounded_above_of_compact_support hcompact
  let ĝ : Lp E 2 (volume : Measure ℝ) := hg.toLp g
  have hge : (ĝ : ℝ → E) =ᵐ[volume] g := hg.coeFn_toLp
  have hgb : ∀ᵐ t ∂(volume : Measure ℝ), ‖ĝ t‖ ≤ C := by
    filter_upwards [hge] with t ht
    simpa only [ht] using hC t
  have hgs : ∀ᵐ t ∂(volume : Measure ℝ),
      t ∉ Set.Ioo (a - ε - 1) (b + ε + 1) → (ĝ : ℝ → E) t = 0 := by
    filter_upwards [hge] with t ht hnot
    rw [ht]
    by_contra hn
    have hmem := hs hn
    exact hnot ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
  have hlim := timeMollify_boundedSupport_global_L2_tendsto ĝ
    (a - ε - 1) (b + ε + 1) C (le_trans (norm_nonneg (g 0)) (hC 0)) hgb hgs
  have heq (n : ℕ) :
      (∫ t, ‖timeMollify (timeMollifyRadius n) (timeMollifyRadius_pos n)
        (ĝ : ℝ → E) t - ĝ t‖ ^ 2) =
      ∫ t, ‖timeMollify (timeMollifyRadius n) (timeMollifyRadius_pos n)
        g t - g t‖ ^ 2 := by
    have hconv := timeMollify_congr_ae (timeMollifyRadius n)
      (timeMollifyRadius_pos n) hge
    apply integral_congr_ae
    filter_upwards [hge] with t ht
    rw [congrFun hconv t, ht]
  change Filter.Tendsto (fun n : ℕ => ∫ t,
    ‖timeMollify (timeMollifyRadius n) (timeMollifyRadius_pos n) g t - g t‖ ^ 2)
    Filter.atTop (nhds (0 : ℝ))
  simpa only [heq] using hlim

/-- Reflection followed by zero extension gives a simultaneous, globally square
integrable pair of smooth time averages for an actual energy graph. Both graph
components converge in global mean square to their zero-extended paths. -/
theorem energyTime_reflected_mollified_pair_approximation
    {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : HilbertTriple V H) (a b : ℝ) (hab : a < b)
    (u : Lp V 2 ((volume : Measure ℝ).restrict (Set.Ioo a b)))
    (g : Lp (V →L[ℝ] ℝ) 2 ((volume : Measure ℝ).restrict (Set.Ioo a b)))
    (hw : HasEnergyTimeDerivative T (Set.Ioo a b) u g) :
    ∃ (u₀ : Lp V 2 (volume : Measure ℝ))
      (g₀ : Lp (V →L[ℝ] ℝ) 2 (volume : Measure ℝ)),
      (u₀ : ℝ → V) =ᵐ[(volume : Measure ℝ).restrict (Set.Ioo a b)] (u : ℝ → V) ∧
      (g₀ : ℝ → V →L[ℝ] ℝ) =ᵐ[(volume : Measure ℝ).restrict (Set.Ioo a b)]
        (g : ℝ → V →L[ℝ] ℝ) ∧
      (∀ n : ℕ,
        ContDiff ℝ ∞ (timeMollify (timeMollifyRadius n) (timeMollifyRadius_pos n)
          (u₀ : ℝ → V)) ∧
        ContDiff ℝ ∞ (timeMollify (timeMollifyRadius n) (timeMollifyRadius_pos n)
          (g₀ : ℝ → V →L[ℝ] ℝ))) ∧
      Filter.Tendsto
        (fun n : ℕ => ∫ t,
          ‖timeMollify (timeMollifyRadius n) (timeMollifyRadius_pos n)
            (u₀ : ℝ → V) t - u₀ t‖ ^ 2)
        Filter.atTop (nhds (0 : ℝ)) ∧
      Filter.Tendsto
        (fun n : ℕ => ∫ t,
          ‖timeMollify (timeMollifyRadius n) (timeMollifyRadius_pos n)
            (g₀ : ℝ → V →L[ℝ] ℝ) t - g₀ t‖ ^ 2)
        Filter.atTop (nhds (0 : ℝ)) := by
  let : CompleteSpace V := T.completeV
  obtain ⟨ue, ge, _, hue, hge, _, _, _, _⟩ :=
    energyTime_reflect_extension T a b hab u g hw
  let J : Set ℝ := Set.Ioo (2*a-b) (2*b-a)
  have hu₀ : MemLp (J.indicator (ue : ℝ → V)) 2 volume := by
    exact (memLp_indicator_iff_restrict
      (show MeasurableSet J from measurableSet_Ioo).nullMeasurableSet).2
      (Lp.memLp ue)
  have hg₀ : MemLp (J.indicator (ge : ℝ → V →L[ℝ] ℝ)) 2 volume := by
    exact (memLp_indicator_iff_restrict
      (show MeasurableSet J from measurableSet_Ioo).nullMeasurableSet).2
      (Lp.memLp ge)
  let u₀ := hu₀.toLp (J.indicator (ue : ℝ → V))
  let g₀ := hg₀.toLp (J.indicator (ge : ℝ → V →L[ℝ] ℝ))
  have hsub : Set.Ioo a b ⊆ J := by
    intro t ht
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hu₀ae : (u₀ : ℝ → V) =ᵐ[(volume : Measure ℝ).restrict (Set.Ioo a b)]
      (u : ℝ → V) := by
    have h : (u₀ : ℝ → V) =ᵐ[(volume : Measure ℝ).restrict (Set.Ioo a b)]
        J.indicator (ue : ℝ → V) :=
      ae_restrict_of_ae hu₀.coeFn_toLp
    filter_upwards [h, hue, ae_restrict_mem measurableSet_Ioo] with t ht he hmem
    rw [Set.indicator_of_mem (hsub hmem)] at ht
    exact ht.trans he
  have hg₀ae : (g₀ : ℝ → V →L[ℝ] ℝ) =ᵐ[
      (volume : Measure ℝ).restrict (Set.Ioo a b)] (g : ℝ → V →L[ℝ] ℝ) := by
    have h : (g₀ : ℝ → V →L[ℝ] ℝ) =ᵐ[
        (volume : Measure ℝ).restrict (Set.Ioo a b)]
        J.indicator (ge : ℝ → V →L[ℝ] ℝ) :=
      ae_restrict_of_ae hg₀.coeFn_toLp
    filter_upwards [h, hge, ae_restrict_mem measurableSet_Ioo] with t ht he hmem
    rw [Set.indicator_of_mem (hsub hmem)] at ht
    exact ht.trans he
  refine ⟨u₀, g₀, hu₀ae, hg₀ae, ?_, timeMollify_tendsto u₀,
    timeMollify_tendsto g₀⟩
  intro n
  exact ⟨timeMollify_smooth _ _ u₀ ((Lp.memLp u₀).locallyIntegrable (by norm_num)),
    timeMollify_smooth _ _ g₀ ((Lp.memLp g₀).locallyIntegrable (by norm_num))⟩

/-- Global mean-square convergence of time averages also holds on an arbitrary
measurable time set. This is the restriction step needed after reflection. -/
theorem timeMollify_restrict_L2_tendsto {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f : Lp E 2 (volume : Measure ℝ)) (J : Set ℝ) :
    Filter.Tendsto
      (fun n : ℕ => ∫ t in J,
        ‖timeMollify (timeMollifyRadius n) (timeMollifyRadius_pos n)
          (f : ℝ → E) t - f t‖ ^ 2)
      Filter.atTop (nhds (0 : ℝ)) := by
  have hbound (n : ℕ) :
      (∫ t in J,
        ‖timeMollify (timeMollifyRadius n) (timeMollifyRadius_pos n)
          (f : ℝ → E) t - f t‖ ^ 2) ≤
        ∫ t, ‖timeMollify (timeMollifyRadius n) (timeMollifyRadius_pos n)
          (f : ℝ → E) t - f t‖ ^ 2 := by
    have hm := timeMollify_memLp (timeMollifyRadius n)
      (timeMollifyRadius_pos n) (f : ℝ → E) (Lp.memLp f)
    have he := hm.sub (Lp.memLp f)
    exact integral_mono_measure Measure.restrict_le_self
      (Filter.Eventually.of_forall (fun t => sq_nonneg _))
      ((memLp_two_iff_integrable_sq_norm he.aestronglyMeasurable).1 he)
  exact squeeze_zero (fun n => integral_nonneg (fun t => sq_nonneg _)) hbound
    (timeMollify_tendsto f)

/-- The local mean-square limit can be stated against the original interval
representative rather than the reflected extension. -/
theorem timeMollify_restrict_L2_tendsto_congr_ae {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f : Lp E 2 (volume : Measure ℝ)) (J : Set ℝ) (h : ℝ → E)
    (hfh : (f : ℝ → E) =ᵐ[(volume : Measure ℝ).restrict J] h) :
    Filter.Tendsto
      (fun n : ℕ => ∫ t in J,
        ‖timeMollify (timeMollifyRadius n) (timeMollifyRadius_pos n)
          (f : ℝ → E) t - h t‖ ^ 2)
      Filter.atTop (nhds (0 : ℝ)) := by
  have heq (n : ℕ) :
      (∫ t in J,
        ‖timeMollify (timeMollifyRadius n) (timeMollifyRadius_pos n)
          (f : ℝ → E) t - h t‖ ^ 2) =
        ∫ t in J,
          ‖timeMollify (timeMollifyRadius n) (timeMollifyRadius_pos n)
            (f : ℝ → E) t - f t‖ ^ 2 := by
    apply integral_congr_ae
    filter_upwards [hfh] with t ht
    rw [ht]
  simpa only [heq] using timeMollify_restrict_L2_tendsto f J

/-- For an actual energy graph, reflected smooth averages converge to both
original components in mean square on the given time interval. -/
theorem energyTime_reflected_mollified_pair_local_approximation
    {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : HilbertTriple V H) (a b : ℝ) (hab : a < b)
    (u : Lp V 2 ((volume : Measure ℝ).restrict (Set.Ioo a b)))
    (g : Lp (V →L[ℝ] ℝ) 2 ((volume : Measure ℝ).restrict (Set.Ioo a b)))
    (hw : HasEnergyTimeDerivative T (Set.Ioo a b) u g) :
    ∃ (u₀ : Lp V 2 (volume : Measure ℝ))
      (g₀ : Lp (V →L[ℝ] ℝ) 2 (volume : Measure ℝ)),
      (∀ n : ℕ,
        ContDiff ℝ ∞ (timeMollify (timeMollifyRadius n) (timeMollifyRadius_pos n)
          (u₀ : ℝ → V)) ∧
        ContDiff ℝ ∞ (timeMollify (timeMollifyRadius n) (timeMollifyRadius_pos n)
          (g₀ : ℝ → V →L[ℝ] ℝ))) ∧
      Filter.Tendsto
        (fun n : ℕ => ∫ t in Set.Ioo a b,
          ‖timeMollify (timeMollifyRadius n) (timeMollifyRadius_pos n)
            (u₀ : ℝ → V) t - u t‖ ^ 2)
        Filter.atTop (nhds (0 : ℝ)) ∧
      Filter.Tendsto
        (fun n : ℕ => ∫ t in Set.Ioo a b,
          ‖timeMollify (timeMollifyRadius n) (timeMollifyRadius_pos n)
            (g₀ : ℝ → V →L[ℝ] ℝ) t - g t‖ ^ 2)
        Filter.atTop (nhds (0 : ℝ)) := by
  let : CompleteSpace V := T.completeV
  obtain ⟨u₀, g₀, hu, hg, hsmooth, _, _⟩ :=
    energyTime_reflected_mollified_pair_approximation T a b hab u g hw
  exact ⟨u₀, g₀, hsmooth,
    timeMollify_restrict_L2_tendsto_congr_ae u₀ (Set.Ioo a b) u hu,
    timeMollify_restrict_L2_tendsto_congr_ae g₀ (Set.Ioo a b) g hg⟩

/-- The globally square-integrable cutoff of a reflected energy path still
has its prescribed weak derivative on the whole interior reflection interval.
The cutoff may jump at its endpoints, so the conclusion is local. -/
theorem energyTime_reflected_cutoff_interior_W
    {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : HilbertTriple V H) (a b : ℝ) (hab : a < b)
    (u : Lp V 2 ((volume : Measure ℝ).restrict (Set.Ioo a b)))
    (g : Lp (V →L[ℝ] ℝ) 2 ((volume : Measure ℝ).restrict (Set.Ioo a b)))
    (hw : HasEnergyTimeDerivative T (Set.Ioo a b) u g) :
    ∃ (u₀ : Lp V 2 (volume : Measure ℝ))
      (g₀ : Lp (V →L[ℝ] ℝ) 2 (volume : Measure ℝ))
      (uJ : Lp V 2 ((volume : Measure ℝ).restrict
        (Set.Ioo (2*a-b) (2*b-a))))
      (gJ : Lp (V →L[ℝ] ℝ) 2 ((volume : Measure ℝ).restrict
        (Set.Ioo (2*a-b) (2*b-a)))),
      HasEnergyTimeDerivative T (Set.Ioo (2*a-b) (2*b-a)) uJ gJ ∧
      (u₀ : ℝ → V) =ᵐ[(volume : Measure ℝ).restrict
        (Set.Ioo (2*a-b) (2*b-a))] (uJ : ℝ → V) ∧
      (g₀ : ℝ → V →L[ℝ] ℝ) =ᵐ[(volume : Measure ℝ).restrict
        (Set.Ioo (2*a-b) (2*b-a))] (gJ : ℝ → V →L[ℝ] ℝ) ∧
      (u₀ : ℝ → V) =ᵐ[(volume : Measure ℝ).restrict (Set.Ioo a b)]
        (u : ℝ → V) ∧
      (g₀ : ℝ → V →L[ℝ] ℝ) =ᵐ[
        (volume : Measure ℝ).restrict (Set.Ioo a b)]
        (g : ℝ → V →L[ℝ] ℝ) := by
  let : CompleteSpace V := T.completeV
  let J : Set ℝ := Set.Ioo (2*a-b) (2*b-a)
  obtain ⟨ue, ge, hWe, hue, hge, _, _, _, _⟩ :=
    energyTime_reflect_extension T a b hab u g hw
  have hu₀ : MemLp (J.indicator (ue : ℝ → V)) 2 volume :=
    (memLp_indicator_iff_restrict (show MeasurableSet J from measurableSet_Ioo).nullMeasurableSet).2
      (Lp.memLp ue)
  have hg₀ : MemLp (J.indicator (ge : ℝ → V →L[ℝ] ℝ)) 2 volume :=
    (memLp_indicator_iff_restrict (show MeasurableSet J from measurableSet_Ioo).nullMeasurableSet).2
      (Lp.memLp ge)
  let u₀ := hu₀.toLp (J.indicator (ue : ℝ → V))
  let g₀ := hg₀.toLp (J.indicator (ge : ℝ → V →L[ℝ] ℝ))
  have hsub : Set.Ioo a b ⊆ J := by
    intro t ht
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have huJ : (u₀ : ℝ → V) =ᵐ[(volume : Measure ℝ).restrict J] (ue : ℝ → V) := by
    have h : (u₀ : ℝ → V) =ᵐ[(volume : Measure ℝ).restrict J]
        J.indicator (ue : ℝ → V) := ae_restrict_of_ae hu₀.coeFn_toLp
    filter_upwards [h, ae_restrict_mem measurableSet_Ioo] with t ht hmem
    simpa only [Set.indicator_of_mem hmem] using ht
  have hgJ : (g₀ : ℝ → V →L[ℝ] ℝ) =ᵐ[
      (volume : Measure ℝ).restrict J] (ge : ℝ → V →L[ℝ] ℝ) := by
    have h : (g₀ : ℝ → V →L[ℝ] ℝ) =ᵐ[(volume : Measure ℝ).restrict J]
        J.indicator (ge : ℝ → V →L[ℝ] ℝ) := ae_restrict_of_ae hg₀.coeFn_toLp
    filter_upwards [h, ae_restrict_mem measurableSet_Ioo] with t ht hmem
    simpa only [Set.indicator_of_mem hmem] using ht
  refine ⟨u₀, g₀, ue, ge, hWe, huJ, hgJ, ?_, ?_⟩
  · exact Filter.EventuallyEq.trans (ae_restrict_of_ae_restrict_of_subset hsub huJ) hue
  · exact Filter.EventuallyEq.trans (ae_restrict_of_ae_restrict_of_subset hsub hgJ) hge

/-- The pivot of a mollified energy path is differentiable, with the
derivative obtained by applying the pivot map to the differentiated kernel
convolution. This is the pointwise calculus step before identifying the
convolution with the weak derivative of a W path. -/
theorem mollified_pivot_hasDerivAt
    {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : HilbertTriple V H) (ε : ℝ) (hε : 0 < ε)
    (u : Lp V 2 (volume : Measure ℝ)) (t : ℝ) :
    HasDerivAt
      (fun τ => T.pivot (T.inclusion (timeMollify ε hε (u : ℝ → V) τ)))
      (T.pivot (T.inclusion
        (((deriv (timeMollifier ε hε)) ⋆[ContinuousLinearMap.lsmul ℝ ℝ]
          (u : ℝ → V)) t))) t := by
  let : CompleteSpace V := T.completeV
  let L := T.pivotCLM.comp T.inclusion
  have hu := timeMollify_hasDerivAt ε hε (u : ℝ → V)
    ((Lp.memLp u).locallyIntegrable (by norm_num)) t
  simpa only [L, ContinuousLinearMap.comp_apply, HilbertTriple.pivotCLM_apply,
    Function.comp_def] using L.hasFDerivAt.comp_hasDerivAt t hu

/-- A compact time average only sees the input on its radius-sized neighborhood.
This permits replacing a reflected cutoff by its dual primitive in the interior. -/
theorem timeMollify_local_congr_ae {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ε : ℝ) (hε : 0 < ε) (J : Set ℝ) (hJ : MeasurableSet J)
    {f g : ℝ → E}
    (hfg : f =ᵐ[(volume : Measure ℝ).restrict J] g)
    (t : ℝ) (ht : ∀ s : ℝ, ‖s‖ ≤ ε → t - s ∈ J) :
    timeMollify ε hε f t = timeMollify ε hε g t := by
  have hae : ∀ᵐ x ∂(volume : Measure ℝ), x ∈ J → f x = g x :=
    (ae_restrict_iff' hJ).mp hfg
  have hae' : ∀ᵐ s ∂(volume : Measure ℝ),
      t - s ∈ J → f (t - s) = g (t - s) :=
    (quasiMeasurePreserving_sub_left_of_right_invariant volume t).tendsto_ae hae
  change (∫ s, timeMollifier ε hε s • f (t - s)) =
    ∫ s, timeMollifier ε hε s • g (t - s)
  apply integral_congr_ae
  filter_upwards [hae'] with s hs
  by_cases hρ : timeMollifier ε hε s = 0
  · simp [hρ]
  · have hsupport : s ∈ tsupport (timeMollifier ε hε) :=
      subset_tsupport _ hρ
    have hnorm : ‖s‖ ≤ ε := by
      rw [timeMollifier_support ε hε] at hsupport
      simpa only [Metric.mem_closedBall, dist_zero_right] using hsupport
    rw [hs (ht s hnorm)]

/-- Differentiated-kernel convolution also depends only on the input within
the radius neighborhood of the evaluation time. -/
theorem timeMollifyKernelDerivative_local_congr_ae {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ε : ℝ) (hε : 0 < ε) (J : Set ℝ) (hJ : MeasurableSet J)
    {f g : ℝ → E}
    (hfg : f =ᵐ[(volume : Measure ℝ).restrict J] g)
    (t : ℝ) (ht : ∀ s : ℝ, ‖s‖ ≤ ε → t - s ∈ J) :
    timeMollifyKernelDerivative ε hε f t =
      timeMollifyKernelDerivative ε hε g t := by
  have hae : ∀ᵐ x ∂(volume : Measure ℝ), x ∈ J → f x = g x :=
    (ae_restrict_iff' hJ).mp hfg
  have hae' : ∀ᵐ s ∂(volume : Measure ℝ),
      t - s ∈ J → f (t - s) = g (t - s) :=
    (quasiMeasurePreserving_sub_left_of_right_invariant volume t).tendsto_ae hae
  change (∫ s, deriv (timeMollifier ε hε) s • f (t - s)) =
    ∫ s, deriv (timeMollifier ε hε) s • g (t - s)
  apply integral_congr_ae
  filter_upwards [hae'] with s hs
  by_cases hρ : deriv (timeMollifier ε hε) s = 0
  · simp [hρ]
  · have hsupport : s ∈ tsupport (timeMollifier ε hε) :=
      (tsupport_deriv_subset (f := timeMollifier ε hε))
        (subset_tsupport _ hρ)
    have hnorm : ‖s‖ ≤ ε := by
      rw [timeMollifier_support ε hε] at hsupport
      simpa only [Metric.mem_closedBall, dist_zero_right] using hsupport
    rw [hs (ht s hnorm)]

/-- A continuous linear map commutes with differentiated-kernel convolution
of a global L² path. -/
theorem timeMollifyKernelDerivative_map_L2 {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (ε : ℝ) (hε : 0 < ε) (L : E →L[ℝ] F)
    (f : Lp E 2 (volume : Measure ℝ)) (t : ℝ) :
    timeMollifyKernelDerivative ε hε (fun x => L (f x)) t =
      L (timeMollifyKernelDerivative ε hε (f : ℝ → E) t) := by
  have hρ : Continuous (deriv (timeMollifier ε hε)) :=
    (contDiff_infty_iff_deriv.mp (timeMollifier_smooth ε hε)).2.continuous
  have hi : Integrable
      (fun x => deriv (timeMollifier ε hε) x • f (t - x)) volume :=
    (timeMollifier_compact ε hε).deriv.convolutionExists_left
      (ContinuousLinearMap.lsmul ℝ ℝ) hρ
      ((Lp.memLp f).locallyIntegrable (by norm_num)) t
  change (∫ x, deriv (timeMollifier ε hε) x • L (f (t - x))) =
    L (∫ x, deriv (timeMollifier ε hε) x • f (t - x))
  simp_rw [← L.map_smul]
  exact L.integral_comp_comm hi

/-- Differentiated-kernel convolution of the pivot agrees pointwise with that
of any almost-everywhere dual representative in the interior. -/
theorem mollified_pivot_kernelDerivative_eq_dualRepresentative
    {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : HilbertTriple V H) (ε : ℝ) (hε : 0 < ε)
    (J : Set ℝ) (hJ : MeasurableSet J)
    (u₀ : Lp V 2 (volume : Measure ℝ)) (F : ℝ → V →L[ℝ] ℝ)
    (hF : (fun x => T.pivot (T.inclusion (u₀ x)))
      =ᵐ[(volume : Measure ℝ).restrict J] F)
    (t : ℝ) (ht : ∀ s : ℝ, ‖s‖ ≤ ε → t - s ∈ J) :
    T.pivot (T.inclusion
      (timeMollifyKernelDerivative ε hε (u₀ : ℝ → V) t)) =
      timeMollifyKernelDerivative ε hε F t := by
  let : CompleteSpace V := T.completeV
  have hmap := timeMollifyKernelDerivative_map_L2 ε hε
    (T.pivotCLM.comp T.inclusion) u₀ t
  have hlocal := timeMollifyKernelDerivative_local_congr_ae
    ε hε J hJ hF t ht
  exact (by simpa only [ContinuousLinearMap.comp_apply, HilbertTriple.pivotCLM_apply]
    using hmap.symm.trans hlocal)

open Function Set

private theorem reflected_mollifier_test (ε : ℝ) (hε : 0 < ε) (t : ℝ) (J : Set ℝ)
    (ht : ∀ s : ℝ, ‖s‖ ≤ ε → t - s ∈ J) :
    let η := fun x : ℝ => timeMollifier ε hε (t-x)
    ContDiff ℝ ∞ η ∧ HasCompactSupport η ∧ tsupport η ⊆ J ∧
    (∀ x : ℝ, deriv η x = -deriv (timeMollifier ε hε) (t-x)) := by
  dsimp
  let φ := Homeomorph.subLeft t
  have hφ : ContDiff ℝ ∞ (fun x : ℝ => t-x) := by fun_prop
  have hcont : Continuous (fun x : ℝ => t-x) := by fun_prop
  have hsmooth : ContDiff ℝ ∞ (fun x : ℝ => timeMollifier ε hε (t-x)) :=
    (timeMollifier_smooth ε hε).comp hφ
  have hcompact : HasCompactSupport (fun x : ℝ => timeMollifier ε hε (t-x)) := by
    simpa only [φ, Homeomorph.coe_subLeft, Function.comp_def] using
      (timeMollifier_compact ε hε).comp_homeomorph φ
  have hsup : tsupport (fun x : ℝ => timeMollifier ε hε (t-x)) ⊆ J := by
    intro x hx
    have hxρ : t-x ∈ tsupport (timeMollifier ε hε) :=
      tsupport_comp_subset_preimage (timeMollifier ε hε) hcont hx
    have hxnorm : ‖t-x‖ ≤ ε := by
      rw [timeMollifier_support ε hε] at hxρ
      simpa only [Metric.mem_closedBall, dist_zero_right] using hxρ
    have := ht (t-x) hxnorm
    convert this using 1; ring
  refine ⟨hsmooth, hcompact, hsup, ?_⟩
  intro x
  have hρ : HasDerivAt (timeMollifier ε hε)
      (deriv (timeMollifier ε hε) (t-x)) (t-x) :=
    (timeMollifier_smooth ε hε).differentiable (by norm_num) |>.differentiableAt.hasDerivAt
  have hφx : HasDerivAt (fun x : ℝ => t-x) (-1) x := by
    convert (hasDerivAt_const x t).sub (hasDerivAt_id x) using 1
    · ext y; simp
    · ring
  have h := hρ.comp x hφx
  have h' : HasDerivAt (fun x : ℝ => timeMollifier ε hε (t-x))
      (-(deriv (timeMollifier ε hε) (t-x))) x := by
    simpa only [Function.comp_def, mul_neg_one] using h
  exact h'.deriv

private theorem integral_eq_setIntegral_of_scalar_support
    (J : Set ℝ) (hJ : MeasurableSet J) (f q : ℝ → ℝ)
    (hf : support f ⊆ J) :
    (∫ x, f x * q x) = ∫ x in J, f x * q x := by
  rw [← integral_indicator hJ]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ J
  · simp [Set.indicator_of_mem hx]
  · have hfx : f x = 0 := by
      by_contra hne
      exact hx (hf hne)
    simp [Set.indicator_of_notMem hx, hfx]

theorem mollified_energyDerivative_kernel_eq
    {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : HilbertTriple V H) (a b : ℝ) (_hab : a < b)
    (u : Lp V 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (g : Lp (V →L[ℝ] ℝ) 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (hw : HasEnergyTimeDerivative T (Ioo a b) u g)
    (u₀ : Lp V 2 (volume : Measure ℝ))
    (g₀ : Lp (V →L[ℝ] ℝ) 2 (volume : Measure ℝ))
    (hu : (u₀ : ℝ → V) =ᵐ[(volume : Measure ℝ).restrict (Ioo a b)] (u : ℝ → V))
    (hg : (g₀ : ℝ → V →L[ℝ] ℝ) =ᵐ[(volume : Measure ℝ).restrict (Ioo a b)]
      (g : ℝ → V →L[ℝ] ℝ))
    (ε : ℝ) (hε : 0 < ε) (t : ℝ)
    (ht : ∀ z : ℝ, ‖z‖ ≤ ε → t - z ∈ Ioo a b) :
    T.pivot (T.inclusion (timeMollifyKernelDerivative ε hε (u₀ : ℝ → V) t)) =
      timeMollify ε hε (g₀ : ℝ → V →L[ℝ] ℝ) t := by
  let : CompleteSpace V := T.completeV
  let η : ℝ → ℝ := fun x => timeMollifier ε hε (t-x)
  obtain ⟨hηs, hηc, hηI, hηd⟩ := reflected_mollifier_test ε hε t (Ioo a b) ht
  have hηdI : support (deriv η) ⊆ Ioo a b :=
    (support_deriv_subset).trans hηI
  have hηI' : support η ⊆ Ioo a b :=
    (subset_tsupport η).trans hηI
  apply ContinuousLinearMap.ext
  intro v
  let L₁ : V →L[ℝ] ℝ :=
    (ContinuousLinearMap.apply ℝ ℝ v).comp (T.pivotCLM.comp T.inclusion)
  let L₂ : (V →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ v
  have hmap₁ := timeMollifyKernelDerivative_map_L2 ε hε L₁ u₀ t
  have hmap₂ := timeMollify_map_L2 ε hε L₂ g₀ t
  change L₁ (timeMollifyKernelDerivative ε hε (u₀ : ℝ → V) t) =
    L₂ (timeMollify ε hε (g₀ : ℝ → V →L[ℝ] ℝ) t)
  rw [← hmap₁, ← hmap₂]
  rw [timeMollifyKernelDerivative, convolution_lsmul_swap,
    timeMollify, convolution_lsmul_swap]
  simp only [smul_eq_mul]
  have hleft : (∫ x, deriv (timeMollifier ε hε) (t-x) * L₁ (u₀ x)) =
      ∫ x in Ioo a b, deriv (timeMollifier ε hε) (t-x) *
        T.pivot (T.inclusion (u x)) v := by
    rw [integral_eq_setIntegral_of_scalar_support (Ioo a b) measurableSet_Ioo
      (fun x => deriv (timeMollifier ε hε) (t-x))]
    · apply integral_congr_ae
      filter_upwards [hu] with x hx
      simp only [L₁, ContinuousLinearMap.comp_apply, HilbertTriple.pivotCLM_apply,
        ContinuousLinearMap.apply_apply, hx]
    · intro x hx
      have hx' : deriv η x ≠ 0 := by
        intro hzero
        apply hx
        have hz := hzero
        rw [hηd x] at hz
        exact neg_eq_zero.mp hz
      exact hηdI hx'
  have hright : (∫ x, timeMollifier ε hε (t-x) * L₂ (g₀ x)) =
      ∫ x in Ioo a b, η x * g x v := by
    rw [integral_eq_setIntegral_of_scalar_support (Ioo a b) measurableSet_Ioo η]
    · apply integral_congr_ae
      filter_upwards [hg] with x hx
      simp only [η, L₂, ContinuousLinearMap.apply_apply, hx]
    · exact hηI'
  rw [hleft, hright]
  have hweak := hw η hηs hηc hηI v
  calc
    (∫ x in Ioo a b, deriv (timeMollifier ε hε) (t-x) *
        T.pivot (T.inclusion (u x)) v) =
      -(∫ x in Ioo a b, deriv η x * T.pivot (T.inclusion (u x)) v) := by
        rw [← integral_neg]
        apply integral_congr_ae
        filter_upwards with x
        rw [hηd x]
        ring
    _ = ∫ x in Ioo a b, η x * g x v := hweak

/-- On a radius neighborhood inside a W interval, differentiating the pivot
of a smooth time average gives the mollification of the dual weak derivative. -/
theorem mollified_energyDerivative
    {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : HilbertTriple V H) (a b : ℝ) (hab : a < b)
    (u : Lp V 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (g : Lp (V →L[ℝ] ℝ) 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (hw : HasEnergyTimeDerivative T (Ioo a b) u g)
    (u₀ : Lp V 2 (volume : Measure ℝ))
    (g₀ : Lp (V →L[ℝ] ℝ) 2 (volume : Measure ℝ))
    (hu : (u₀ : ℝ → V) =ᵐ[(volume : Measure ℝ).restrict (Ioo a b)] (u : ℝ → V))
    (hg : (g₀ : ℝ → V →L[ℝ] ℝ) =ᵐ[(volume : Measure ℝ).restrict (Ioo a b)]
      (g : ℝ → V →L[ℝ] ℝ))
    (ε : ℝ) (hε : 0 < ε) (t : ℝ)
    (ht : ∀ z : ℝ, ‖z‖ ≤ ε → t - z ∈ Ioo a b) :
    HasDerivAt
      (fun τ => T.pivot (T.inclusion (timeMollify ε hε (u₀ : ℝ → V) τ)))
      (timeMollify ε hε (g₀ : ℝ → V →L[ℝ] ℝ) t) t := by
  rw [← mollified_energyDerivative_kernel_eq T a b hab u g hw u₀ g₀ hu hg
    ε hε t ht]
  simpa only [timeMollifyKernelDerivative] using
    mollified_pivot_hasDerivAt T ε hε u₀ t

/-- On the original interval, the mollified pivot of a reflected W path is the
time average of its absolutely continuous dual representative. -/
theorem energyTime_reflected_mollified_pivot_dual_representative
    {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : HilbertTriple V H) (a b : ℝ) (hab : a < b)
    (u : Lp V 2 ((volume : Measure ℝ).restrict (Set.Ioo a b)))
    (g : Lp (V →L[ℝ] ℝ) 2 ((volume : Measure ℝ).restrict (Set.Ioo a b)))
    (hw : HasEnergyTimeDerivative T (Set.Ioo a b) u g) :
    ∃ (u₀ : Lp V 2 (volume : Measure ℝ))
      (g₀ : Lp (V →L[ℝ] ℝ) 2 (volume : Measure ℝ))
      (gJ : Lp (V →L[ℝ] ℝ) 2 ((volume : Measure ℝ).restrict
        (Set.Ioo (2*a-b) (2*b-a))))
      (F : ℝ → V →L[ℝ] ℝ),
      (u₀ : ℝ → V) =ᵐ[(volume : Measure ℝ).restrict (Set.Ioo a b)]
        (u : ℝ → V) ∧
      (g₀ : ℝ → V →L[ℝ] ℝ) =ᵐ[(volume : Measure ℝ).restrict (Set.Ioo a b)]
        (g : ℝ → V →L[ℝ] ℝ) ∧
      (g₀ : ℝ → V →L[ℝ] ℝ) =ᵐ[(volume : Measure ℝ).restrict
        (Set.Ioo (2*a-b) (2*b-a))] (gJ : ℝ → V →L[ℝ] ℝ) ∧
      AbsolutelyContinuousOnInterval F (2*a-b) (2*b-a) ∧
      (∀ r ∈ Set.Icc (2*a-b) (2*b-a),
        ∀ t ∈ Set.Icc (2*a-b) (2*b-a),
          F t - F r = ∫ τ in r..t, gJ τ) ∧
      ∀ (ε : ℝ) (hε : 0 < ε) (t : ℝ),
        ε < min (t - (2*a-b)) ((2*b-a) - t) →
        T.pivot (T.inclusion (timeMollify ε hε (u₀ : ℝ → V) t)) =
          timeMollify ε hε F t := by
  let : CompleteSpace V := T.completeV
  obtain ⟨u₀, g₀, uJ, gJ, hWJ, huJ, hgJ, hu, hg⟩ :=
    energyTime_reflected_cutoff_interior_W T a b hab u g hw
  have hJ : 2*a-b ≤ 2*b-a := by linarith
  obtain ⟨F, hAC, hFae, hFinc⟩ :=
    HasEnergyTimeDerivative.dual_representative T (2*a-b) (2*b-a) hJ
      uJ gJ hWJ
  have hF₀ : (fun t => T.pivot (T.inclusion (u₀ t)))
      =ᵐ[(volume : Measure ℝ).restrict (Set.Ioo (2*a-b) (2*b-a))] F := by
    filter_upwards [huJ, hFae] with t ht hF
    exact congrArg (fun v => T.pivot (T.inclusion v)) ht |>.trans hF
  refine ⟨u₀, g₀, gJ, F, hu, hg, hgJ, hAC, hFinc, ?_⟩
  intro ε hε t ht
  have hnear : ∀ s : ℝ, ‖s‖ ≤ ε →
      t - s ∈ Set.Ioo (2*a-b) (2*b-a) := by
    intro s hs
    have hs' : -ε ≤ s ∧ s ≤ ε := by
      exact abs_le.mp (by simpa only [Real.norm_eq_abs] using hs)
    exact ⟨by have := (lt_min_iff.mp ht).1; linarith,
      by have := (lt_min_iff.mp ht).2; linarith⟩
  have hmap := timeMollify_map_L2 ε hε (T.pivotCLM.comp T.inclusion) u₀ t
  have hlocal := timeMollify_local_congr_ae ε hε
    (Set.Ioo (2*a-b) (2*b-a)) measurableSet_Ioo hF₀ t hnear
  exact (by simpa only [ContinuousLinearMap.comp_apply, HilbertTriple.pivotCLM_apply]
    using hmap.symm.trans hlocal)

/-- A general W path admits smooth V-valued time averages whose pivot
derivatives are smooth L² dual averages. Both graph components converge in
mean square on the original interval. -/
theorem energyTime_smooth_approximation
    {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : HilbertTriple V H) (a b : ℝ) (hab : a < b)
    (u : Lp V 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (g : Lp (V →L[ℝ] ℝ) 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (hw : HasEnergyTimeDerivative T (Ioo a b) u g) :
    ∃ (u₀ : Lp V 2 (volume : Measure ℝ))
      (g₀ : Lp (V →L[ℝ] ℝ) 2 (volume : Measure ℝ)),
      (u₀ : ℝ → V) =ᵐ[(volume : Measure ℝ).restrict (Ioo a b)] (u : ℝ → V) ∧
      (g₀ : ℝ → V →L[ℝ] ℝ) =ᵐ[(volume : Measure ℝ).restrict (Ioo a b)]
        (g : ℝ → V →L[ℝ] ℝ) ∧
      (∀ n : ℕ,
        ContDiff ℝ ∞ (timeMollify (timeMollifyRadius n) (timeMollifyRadius_pos n)
          (u₀ : ℝ → V)) ∧
        ContDiff ℝ ∞ (timeMollify (timeMollifyRadius n) (timeMollifyRadius_pos n)
          (g₀ : ℝ → V →L[ℝ] ℝ)) ∧
        MemLp (timeMollify (timeMollifyRadius n) (timeMollifyRadius_pos n)
          (u₀ : ℝ → V)) 2 ((volume : Measure ℝ).restrict (Ioo a b)) ∧
        MemLp (timeMollify (timeMollifyRadius n) (timeMollifyRadius_pos n)
          (g₀ : ℝ → V →L[ℝ] ℝ)) 2
          ((volume : Measure ℝ).restrict (Ioo a b))) ∧
      (∀ᶠ n : ℕ in Filter.atTop, ∀ t ∈ Ioo a b,
        HasDerivAt
          (fun τ => T.pivot (T.inclusion
            (timeMollify (timeMollifyRadius n) (timeMollifyRadius_pos n)
              (u₀ : ℝ → V) τ)))
          (timeMollify (timeMollifyRadius n) (timeMollifyRadius_pos n)
            (g₀ : ℝ → V →L[ℝ] ℝ) t) t) ∧
      Filter.Tendsto
        (fun n : ℕ =>
          (∫ t in Ioo a b,
            ‖timeMollify (timeMollifyRadius n) (timeMollifyRadius_pos n)
              (u₀ : ℝ → V) t - u t‖ ^ 2) +
          (∫ t in Ioo a b,
            ‖timeMollify (timeMollifyRadius n) (timeMollifyRadius_pos n)
              (g₀ : ℝ → V →L[ℝ] ℝ) t - g t‖ ^ 2))
        Filter.atTop (nhds (0 : ℝ)) := by
  let : CompleteSpace V := T.completeV
  obtain ⟨u₀, g₀, uJ, gJ, hWJ, huJ, hgJ, hu, hg⟩ :=
    energyTime_reflected_cutoff_interior_W T a b hab u g hw
  refine ⟨u₀, g₀, hu, hg, ?_, ?_, ?_⟩
  · intro n
    exact ⟨timeMollify_smooth _ _ u₀
        ((Lp.memLp u₀).locallyIntegrable (by norm_num)),
      timeMollify_smooth _ _ g₀
        ((Lp.memLp g₀).locallyIntegrable (by norm_num)),
      timeMollify_memLp_restrict _ _ u₀ a b,
      timeMollify_memLp_restrict _ _ g₀ a b⟩
  · have hrad : Filter.Tendsto timeMollifyRadius Filter.atTop (nhds (0 : ℝ)) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hevent : ∀ᶠ n : ℕ in Filter.atTop, timeMollifyRadius n < b - a :=
      hrad.eventually (eventually_lt_nhds (sub_pos.mpr hab))
    filter_upwards [hevent] with n hn t ht
    have hnear : ∀ z : ℝ, ‖z‖ ≤ timeMollifyRadius n →
        t - z ∈ Ioo (2*a-b) (2*b-a) := by
      intro z hz
      have hz' : -timeMollifyRadius n ≤ z ∧ z ≤ timeMollifyRadius n :=
        abs_le.mp (by simpa only [Real.norm_eq_abs] using hz)
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    exact mollified_energyDerivative T (2*a-b) (2*b-a) (by linarith)
      uJ gJ hWJ u₀ g₀ huJ hgJ
      (timeMollifyRadius n) (timeMollifyRadius_pos n) t hnear
  · have huconv := timeMollify_restrict_L2_tendsto_congr_ae u₀ (Ioo a b) u hu
    have hgconv := timeMollify_restrict_L2_tendsto_congr_ae g₀ (Ioo a b) g hg
    simpa only [add_zero] using huconv.add hgconv

/-- Two W paths can be smoothed on the same radius sequence with simultaneous
convergence of both energy graph norms. -/
theorem energyTime_smooth_pair_approximation
    {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : HilbertTriple V H) (a b : ℝ) (hab : a < b)
    (u w : Lp V 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (g k : Lp (V →L[ℝ] ℝ) 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (hu : HasEnergyTimeDerivative T (Ioo a b) u g)
    (hw : HasEnergyTimeDerivative T (Ioo a b) w k) :
    ∃ (u₀ w₀ : Lp V 2 (volume : Measure ℝ))
      (g₀ k₀ : Lp (V →L[ℝ] ℝ) 2 (volume : Measure ℝ)),
      (∀ n : ℕ,
        ContDiff ℝ ∞ (timeMollify (timeMollifyRadius n) (timeMollifyRadius_pos n)
          (u₀ : ℝ → V)) ∧
        ContDiff ℝ ∞ (timeMollify (timeMollifyRadius n) (timeMollifyRadius_pos n)
          (w₀ : ℝ → V)) ∧
        MemLp (timeMollify (timeMollifyRadius n) (timeMollifyRadius_pos n)
          (g₀ : ℝ → V →L[ℝ] ℝ)) 2
          ((volume : Measure ℝ).restrict (Ioo a b)) ∧
        MemLp (timeMollify (timeMollifyRadius n) (timeMollifyRadius_pos n)
          (k₀ : ℝ → V →L[ℝ] ℝ)) 2
          ((volume : Measure ℝ).restrict (Ioo a b))) ∧
      (∀ᶠ n : ℕ in Filter.atTop, ∀ t ∈ Ioo a b,
        HasDerivAt
          (fun τ => T.pivot (T.inclusion
            (timeMollify (timeMollifyRadius n) (timeMollifyRadius_pos n)
              (u₀ : ℝ → V) τ)))
          (timeMollify (timeMollifyRadius n) (timeMollifyRadius_pos n)
            (g₀ : ℝ → V →L[ℝ] ℝ) t) t ∧
        HasDerivAt
          (fun τ => T.pivot (T.inclusion
            (timeMollify (timeMollifyRadius n) (timeMollifyRadius_pos n)
              (w₀ : ℝ → V) τ)))
          (timeMollify (timeMollifyRadius n) (timeMollifyRadius_pos n)
            (k₀ : ℝ → V →L[ℝ] ℝ) t) t) ∧
      Filter.Tendsto
        (fun n : ℕ =>
          ((∫ t in Ioo a b,
            ‖timeMollify (timeMollifyRadius n) (timeMollifyRadius_pos n)
              (u₀ : ℝ → V) t - u t‖ ^ 2) +
          (∫ t in Ioo a b,
            ‖timeMollify (timeMollifyRadius n) (timeMollifyRadius_pos n)
              (g₀ : ℝ → V →L[ℝ] ℝ) t - g t‖ ^ 2)) +
          ((∫ t in Ioo a b,
            ‖timeMollify (timeMollifyRadius n) (timeMollifyRadius_pos n)
              (w₀ : ℝ → V) t - w t‖ ^ 2) +
          (∫ t in Ioo a b,
            ‖timeMollify (timeMollifyRadius n) (timeMollifyRadius_pos n)
              (k₀ : ℝ → V →L[ℝ] ℝ) t - k t‖ ^ 2)))
        Filter.atTop (nhds (0 : ℝ)) := by
  obtain ⟨u₀, g₀, _, _, hs₁, hd₁, hc₁⟩ :=
    energyTime_smooth_approximation T a b hab u g hu
  obtain ⟨w₀, k₀, _, _, hs₂, hd₂, hc₂⟩ :=
    energyTime_smooth_approximation T a b hab w k hw
  refine ⟨u₀, w₀, g₀, k₀, ?_, ?_, ?_⟩
  · intro n
    exact ⟨(hs₁ n).1, (hs₂ n).1, (hs₁ n).2.2.2, (hs₂ n).2.2.2⟩
  · filter_upwards [hd₁, hd₂] with n hn hm t ht
    exact ⟨hn t ht, hm t ht⟩
  · simpa only [add_zero] using hc₁.add hc₂

end MathLeanDirichletHeatKernelBounds.Internal.Variational
