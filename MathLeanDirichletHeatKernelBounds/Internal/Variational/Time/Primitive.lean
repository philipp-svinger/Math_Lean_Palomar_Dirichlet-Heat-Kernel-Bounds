/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.Derivative
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-! The Bochner primitive of a dual-valued time derivative. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set Filter AbsolutelyContinuousOnInterval
open scoped Interval
open scoped Topology
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The dual-valued primitive based at the left endpoint. -/
def dualPrimitive (a : ℝ) (g : ℝ → E) (t : ℝ) : E :=
  ∫ τ in a..t, g τ

/-- The primitive has the prescribed increment on every subinterval. -/
theorem dualPrimitive_interval_sub (a b : ℝ) (g : ℝ → E)
    (hg : IntervalIntegrable g volume a b) {r t : ℝ}
    (hr : r ∈ Icc a b) (ht : t ∈ Icc a b) :
    dualPrimitive a g t - dualPrimitive a g r = ∫ τ in r..t, g τ := by
  have har : IntervalIntegrable g volume a r :=
    hg.mono_set (by simpa [uIcc_of_le hr.1, uIcc_of_le (hr.1.trans hr.2)] using
      (Icc_subset_Icc_right hr.2 : Icc a r ⊆ Icc a b))
  have hat : IntervalIntegrable g volume a t :=
    hg.mono_set (by simpa [uIcc_of_le ht.1, uIcc_of_le (ht.1.trans ht.2)] using
      (Icc_subset_Icc_right ht.2 : Icc a t ⊆ Icc a b))
  exact intervalIntegral.integral_interval_sub_left hat har

/-- A Bochner-integrable dual derivative gives a continuous representative on the interval. -/
theorem dualPrimitive_continuousOn (a b : ℝ) (g : ℝ → E)
    (hg : IntervalIntegrable g volume a b) :
    ContinuousOn (dualPrimitive a g) (uIcc a b) := by
  exact intervalIntegral.continuousOn_primitive_interval' hg left_mem_uIcc

/-- The Bochner primitive has the given dual-valued derivative at almost every
interior time. The exceptional set is shared by every scalar evaluation. -/
theorem dualPrimitive_ae_hasDerivAt [CompleteSpace E] (a b : ℝ) (hab : a ≤ b)
    (g : ℝ → E) (hg : IntervalIntegrable g volume a b) :
    ∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioo a b),
      HasDerivAt (dualPrimitive a g) (g t) t := by
  have h := hg.ae_hasDerivAt_integral
  filter_upwards [ae_restrict_of_ae h, ae_restrict_mem measurableSet_Ioo] with t ht hmem
  exact ht (by simpa [uIcc_of_le hab] using
    (show t ∈ Icc a b from ⟨hmem.1.le, hmem.2.le⟩)) a (by simpa [uIcc_of_le hab] using
    (show a ∈ Icc a b from ⟨le_rfl, hab⟩))

/-- Bochner integration gives an absolutely continuous vector-valued primitive. -/
theorem dualPrimitive_absolutelyContinuousOnInterval (a b : ℝ) (g : ℝ → E)
    (hg : IntervalIntegrable g volume a b) :
    AbsolutelyContinuousOnInterval (dualPrimitive a g) a b := by
  let q := fun Z : ℕ × (ℕ → ℝ × ℝ) =>
    ⋃ i ∈ Finset.range Z.1, uIoc (Z.2 i).1 (Z.2 i).2
  have hlim : Filter.Tendsto
      (fun Z => ∫⁻ x in q Z, ‖g x‖ₑ ∂(volume : Measure ℝ).restrict (uIoc a b))
      (totalLengthFilter ⊓ 𝓟 (disjWithin a b)) (𝓝 0) :=
    tendsto_setLIntegral_zero
      (ne_of_lt <| intervalIntegrable_iff.mp hg |>.hasFiniteIntegral)
      (tendsto_volume_restrict_totalLengthFilter_disjWithin_nhds_zero _ _)
  have hreal := ENNReal.toReal_zero ▸
    (ENNReal.continuousAt_toReal (by simp)).tendsto.comp hlim
  refine squeeze_zero' ?_ ?_ hreal
  · filter_upwards with (n, I)
    exact Finset.sum_nonneg (fun _ _ => dist_nonneg)
  simp only [Function.comp_apply, q]
  have hdisj : ∀ᶠ Z : ℕ × (ℕ → ℝ × ℝ) in
      totalLengthFilter ⊓ 𝓟 (disjWithin a b), Z ∈ disjWithin a b :=
    eventually_inf_principal.mpr (by simp)
  filter_upwards [hdisj] with (n, I) hnI
  obtain ⟨hnI1, hnI2⟩ := mem_ofPred_eq ▸ hnI
  simp only
  rw [← integral_norm_eq_lintegral_eNorm (hg.aestronglyMeasurable_restrict_uIoc.restrict),
    integral_biUnion_finset _ (by simp +contextual [uIoc]) hnI2]
  · refine Finset.sum_le_sum (fun i hi => ?_)
    rw [dist_eq_norm, norm_sub_rev]
    simp only [dualPrimitive]
    rw [
      intervalIntegral.integral_interval_sub_left
        (by apply IntervalIntegrable.mono_set' hg; grind [uIoc, uIcc])
        (by apply IntervalIntegrable.mono_set' hg; grind [uIoc, uIcc]),
      Measure.restrict_restrict_of_subset
        (uIoc_subset_of_mem_disjWithin hnI (Finset.mem_range.mp hi)),
      intervalIntegral.integral_symm, norm_neg,
      intervalIntegral.norm_intervalIntegral_eq]
    calc
      ‖∫ x in Ι (I i).2 (I i).1, g x‖ ≤
          ∫ x in Ι (I i).2 (I i).1, ‖g x‖ :=
        norm_integral_le_integral_norm g
      _ = ∫ x in Ι (I i).1 (I i).2, ‖g x‖ := by rw [uIoc_comm]
  · intro i hi
    unfold IntegrableOn
    have h_subset := uIoc_subset_of_mem_disjWithin hnI (Finset.mem_range.mp hi)
    rw [Measure.restrict_restrict_of_subset h_subset]
    exact IntegrableOn.mono_set hg.def'.norm h_subset |>.integrable

omit [NormedSpace ℝ E] in
/-- An L² dual path on a finite interval is Bochner integrable there. -/
theorem dualPrimitive_intervalIntegrable_of_Lp (a b : ℝ) (hab : a ≤ b)
    (g : Lp E 2 ((volume : Measure ℝ).restrict (Ioo a b))) :
    IntervalIntegrable (g : ℝ → E) volume a b := by
  have hi : Integrable (g : ℝ → E)
      ((volume : Measure ℝ).restrict (Ioo a b)) :=
    memLp_one_iff_integrable.mp ((Lp.memLp g).mono_exponent (by norm_num))
  exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).2 hi

/-- Scalar evaluation commutes with the dual-valued primitive. This is the
scalarization used when comparing a weak time derivative to its primitive. -/
theorem dualPrimitive_eval {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (a t : ℝ) (g : ℝ → V →L[ℝ] ℝ)
    (hg : IntervalIntegrable g volume a t) (v : V) :
    dualPrimitive a g t v = ∫ τ in a..t, g τ v := by
  exact ContinuousLinearMap.intervalIntegral_apply hg v

/-- Every fixed scalar evaluation of the dual primitive is absolutely continuous. -/
theorem dualPrimitive_eval_absolutelyContinuousOnInterval
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (a b : ℝ) (g : ℝ → V →L[ℝ] ℝ)
    (hg : IntervalIntegrable g volume a b) (v : V) :
    AbsolutelyContinuousOnInterval (fun t => dualPrimitive a g t v) a b := by
  let L : (V →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ v
  have h := L.lipschitzWith.comp_absolutelyContinuousOnInterval
    (dualPrimitive_absolutelyContinuousOnInterval a b g hg)
  exact h

/-- All fixed scalar evaluations differentiate on the same a.e. set, inherited
from the vector-valued derivative statement. -/
theorem dualPrimitive_eval_ae_hasDerivAt
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    (a b : ℝ) (hab : a ≤ b) (g : ℝ → V →L[ℝ] ℝ)
    (hg : IntervalIntegrable g volume a b) (v : V) :
    ∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioo a b),
      HasDerivAt (fun x => dualPrimitive a g x v) (g t v) t := by
  let L : (V →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ v
  filter_upwards [dualPrimitive_ae_hasDerivAt a b hab g hg] with t ht
  simpa only [L, Function.comp_def, ContinuousLinearMap.apply_apply] using
    L.hasFDerivAt.comp_hasDerivAt t ht

/-- The scalarized Bochner primitive satisfies the weak derivative identity
against smooth time tests vanishing at the interval endpoints. -/
theorem dualPrimitive_eval_weak_derivative
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    (a b : ℝ) (hab : a ≤ b) (g : ℝ → V →L[ℝ] ℝ)
    (hg : IntervalIntegrable g volume a b)
    (η : ℝ → ℝ) (hη : ContDiff ℝ ∞ η) (hηa : η a = 0) (hηb : η b = 0)
    (v : V) :
    -(∫ t in a..b, deriv η t * dualPrimitive a g t v) =
      ∫ t in a..b, η t * g t v := by
  have hF := dualPrimitive_eval_absolutelyContinuousOnInterval a b g hg v
  have hηC1 : ContDiffOn ℝ 1 η (uIcc a b) :=
    hη.contDiffOn.of_le (by simp)
  have hηAC : AbsolutelyContinuousOnInterval η a b :=
    hηC1.absolutelyContinuousOnInterval
  have hparts := hF.integral_mul_deriv_eq_deriv_mul hηAC
  have hderiv : ∫ t in a..b,
      deriv (fun x => dualPrimitive a g x v) t * η t =
      ∫ t in a..b, g t v * η t := by
    apply intervalIntegral.integral_congr_ae
    have hae := dualPrimitive_eval_ae_hasDerivAt a b hab g hg v
    filter_upwards [ae_imp_of_ae_restrict hae, Measure.ae_ne volume b]
      with t ht htb hmem
    have hmem' : t ∈ Ioc a b := by simpa [uIoc_of_le hab] using hmem
    have htIoo : t ∈ Ioo a b := ⟨hmem'.1, lt_of_le_of_ne hmem'.2 htb⟩
    rw [(ht htIoo).deriv]
  rw [hderiv] at hparts
  simp only [hηa, hηb, mul_zero, sub_self, zero_sub] at hparts
  have hleft : (∫ t in a..b, dualPrimitive a g t v * deriv η t) =
      ∫ t in a..b, deriv η t * dualPrimitive a g t v := by
    apply intervalIntegral.integral_congr
    intro t ht
    ring
  have hright : (∫ t in a..b, g t v * η t) =
      ∫ t in a..b, η t * g t v := by
    apply intervalIntegral.integral_congr
    intro t ht
    ring
  rw [hleft, hright] at hparts
  linarith only [hparts]

/-- The dual-valued discrepancy between a W path and the primitive of its
derivative is Bochner integrable on a bounded time interval. -/
theorem dualPrimitive_pivot_discrepancy_integrable
    {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : HilbertTriple V H) (a b : ℝ) (hab : a ≤ b)
    (u : Lp V 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (g : Lp (V →L[ℝ] ℝ) 2 ((volume : Measure ℝ).restrict (Ioo a b))) :
    Integrable (fun t => T.pivot (T.inclusion (u t)) - dualPrimitive a g t)
      ((volume : Measure ℝ).restrict (Ioo a b)) := by
  let L : V →L[ℝ] (V →L[ℝ] ℝ) := T.pivotCLM.comp T.inclusion
  have huLp : MemLp (fun t => L (u t)) 2
      ((volume : Measure ℝ).restrict (Ioo a b)) := by
    change MemLp (L ∘ (u : ℝ → V)) 2 _
    exact L.comp_memLp' (Lp.memLp u)
  have hu : Integrable (fun t => T.pivot (T.inclusion (u t)))
      ((volume : Measure ℝ).restrict (Ioo a b)) := by
    change Integrable (fun t => L (u t)) _
    exact memLp_one_iff_integrable.mp (huLp.mono_exponent (by norm_num))
  have hg : IntervalIntegrable (g : ℝ → V →L[ℝ] ℝ) volume a b :=
    dualPrimitive_intervalIntegrable_of_Lp a b hab g
  have hcont : ContinuousOn (dualPrimitive a (g : ℝ → V →L[ℝ] ℝ))
      (Icc a b) := by
    simpa [uIcc_of_le hab] using dualPrimitive_continuousOn a b g hg
  have hprim : Integrable (dualPrimitive a (g : ℝ → V →L[ℝ] ℝ))
      ((volume : Measure ℝ).restrict (Ioo a b)) :=
    (hcont.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  exact hu.sub hprim

/-- Every scalar evaluation of the dual discrepancy is integrable.  This is
the scalar L¹ input for identifying its distributional derivative. -/
theorem dualPrimitive_pivot_discrepancy_eval_integrable
    {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : HilbertTriple V H) (a b : ℝ) (hab : a ≤ b)
    (u : Lp V 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (g : Lp (V →L[ℝ] ℝ) 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (v : V) :
    Integrable (fun t =>
      (T.pivot (T.inclusion (u t)) - dualPrimitive a g t) v)
      ((volume : Measure ℝ).restrict (Ioo a b)) := by
  exact (dualPrimitive_pivot_discrepancy_integrable T a b hab u g).apply_continuousLinearMap v

/-- A smooth test derivative can be integrated against each scalar
discrepancy on the bounded interval. -/
theorem dualPrimitive_pivot_discrepancy_eval_test_integrable
    {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : HilbertTriple V H) (a b : ℝ) (hab : a ≤ b)
    (u : Lp V 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (g : Lp (V →L[ℝ] ℝ) 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (η : ℝ → ℝ) (hη : ContDiff ℝ ∞ η) (v : V) :
    Integrable (fun t => deriv η t *
      (T.pivot (T.inclusion (u t)) - dualPrimitive a g t) v)
      ((volume : Measure ℝ).restrict (Ioo a b)) := by
  have hbase : Integrable (fun t =>
      (T.pivot (T.inclusion (u t)) - dualPrimitive a g t) v)
      ((volume : Measure ℝ).restrict (Ioo a b)) :=
    dualPrimitive_pivot_discrepancy_eval_integrable T a b hab u g v
  have hderiv : ContinuousOn (deriv η) (Icc a b) :=
    (hη.continuous_deriv (by norm_num)).continuousOn
  exact IntegrableOn.continuousOn_mul_of_subset hderiv hbase isCompact_Icc
    measurableSet_Ioo Ioo_subset_Icc_self

/-- The scalar discrepancy of a W path has zero distributional derivative.
The integral is well-defined by the preceding L¹ estimate. -/
theorem dualPrimitive_pivot_discrepancy_test_integral_zero
    {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : HilbertTriple V H) (a b : ℝ) (hab : a ≤ b)
    (u : Lp V 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (g : Lp (V →L[ℝ] ℝ) 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (hw : HasEnergyTimeDerivative T (Ioo a b) u g)
    (η : ℝ → ℝ) (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (hηI : tsupport η ⊆ Ioo a b) (v : V) :
    ∫ t in Ioo a b, deriv η t *
      (T.pivot (T.inclusion (u t)) - dualPrimitive a g t) v = 0 := by
  let : CompleteSpace V := T.completeV
  let L : V →L[ℝ] ℝ :=
    (ContinuousLinearMap.apply ℝ ℝ v).comp (T.pivotCLM.comp T.inclusion)
  have hLp : MemLp (fun t => L (u t)) 2
      ((volume : Measure ℝ).restrict (Ioo a b)) := by
    change MemLp (L ∘ (u : ℝ → V)) 2 _
    exact L.comp_memLp' (Lp.memLp u)
  have hf : Integrable (fun t => T.pivot (T.inclusion (u t)) v)
      ((volume : Measure ℝ).restrict (Ioo a b)) := by
    change Integrable (fun t => L (u t)) _
    exact memLp_one_iff_integrable.mp (hLp.mono_exponent (by norm_num))
  have hd : Integrable (fun t =>
      (T.pivot (T.inclusion (u t)) - dualPrimitive a g t) v)
      ((volume : Measure ℝ).restrict (Ioo a b)) :=
    dualPrimitive_pivot_discrepancy_eval_integrable T a b hab u g v
  have hp : Integrable (fun t => dualPrimitive a g t v)
      ((volume : Measure ℝ).restrict (Ioo a b)) := by
    convert hf.sub hd using 1
    ext t
    simp only [Pi.sub_apply, _root_.sub_apply]
    ring
  have hderiv : ContinuousOn (deriv η) (Icc a b) :=
    (hη.continuous_deriv (by norm_num)).continuousOn
  have hfd : Integrable (fun t => deriv η t *
      T.pivot (T.inclusion (u t)) v)
      ((volume : Measure ℝ).restrict (Ioo a b)) :=
    IntegrableOn.continuousOn_mul_of_subset hderiv hf isCompact_Icc
      measurableSet_Ioo Ioo_subset_Icc_self
  have hpd : Integrable (fun t => deriv η t * dualPrimitive a g t v)
      ((volume : Measure ℝ).restrict (Ioo a b)) :=
    IntegrableOn.continuousOn_mul_of_subset hderiv hp isCompact_Icc
      measurableSet_Ioo Ioo_subset_Icc_self
  have hηa : η a = 0 := image_eq_zero_of_notMem_tsupport (by
    intro ha
    exact (hηI ha).1.ne rfl)
  have hηb : η b = 0 := image_eq_zero_of_notMem_tsupport (by
    intro hb
    exact (hηI hb).2.ne rfl)
  have hprim := dualPrimitive_eval_weak_derivative a b hab
    (g : ℝ → V →L[ℝ] ℝ)
    (dualPrimitive_intervalIntegrable_of_Lp a b hab g) η hη hηa hηb v
  have hprim' :
      -(∫ t in Ioo a b, deriv η t * dualPrimitive a g t v) =
        ∫ t in Ioo a b, η t * g t v := by
    convert hprim using 1 <;>
      simp only [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo]
  have heq :
      (∫ t in Ioo a b, deriv η t * T.pivot (T.inclusion (u t)) v) =
        ∫ t in Ioo a b, deriv η t * dualPrimitive a g t v := by
    have hpath := hw η hη hηc hηI v
    linarith only [hpath, hprim']
  calc
    (∫ t in Ioo a b, deriv η t *
      (T.pivot (T.inclusion (u t)) - dualPrimitive a g t) v) =
        ∫ t in Ioo a b,
          (deriv η t * T.pivot (T.inclusion (u t)) v -
            deriv η t * dualPrimitive a g t v) := by
              congr 1
              ext t
              simp only [_root_.sub_apply, mul_sub]
    _ = (∫ t in Ioo a b, deriv η t * T.pivot (T.inclusion (u t)) v) -
        ∫ t in Ioo a b, deriv η t * dualPrimitive a g t v :=
          integral_sub hfd hpd
    _ = 0 := sub_eq_zero.mpr heq

/-- The distributional derivative of the Bochner discrepancy vanishes as a
dual-valued integral, with no exceptional set depending on a test vector. -/
theorem dualPrimitive_pivot_discrepancy_vector_test_integral_zero
    {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : HilbertTriple V H) (a b : ℝ) (hab : a ≤ b)
    (u : Lp V 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (g : Lp (V →L[ℝ] ℝ) 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (hw : HasEnergyTimeDerivative T (Ioo a b) u g)
    (η : ℝ → ℝ) (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (hηI : tsupport η ⊆ Ioo a b) :
    ∫ t in Ioo a b, deriv η t •
      (T.pivot (T.inclusion (u t)) - dualPrimitive a g t) = 0 := by
  let : CompleteSpace V := T.completeV
  have hbase : Integrable (fun t =>
      T.pivot (T.inclusion (u t)) - dualPrimitive a g t)
      ((volume : Measure ℝ).restrict (Ioo a b)) :=
    dualPrimitive_pivot_discrepancy_integrable T a b hab u g
  have hderiv : ContinuousOn (deriv η) (Icc a b) :=
    (hη.continuous_deriv (by norm_num)).continuousOn
  have hint : Integrable (fun t => deriv η t •
      (T.pivot (T.inclusion (u t)) - dualPrimitive a g t))
      ((volume : Measure ℝ).restrict (Ioo a b)) :=
    IntegrableOn.continuousOn_smul_of_subset hderiv hbase isCompact_Icc
      measurableSet_Ioo Ioo_subset_Icc_self
  apply ContinuousLinearMap.ext fun v => ?_
  rw [ContinuousLinearMap.integral_apply hint v]
  simpa only [_root_.zero_apply, _root_.smul_apply,
    smul_eq_mul] using
    dualPrimitive_pivot_discrepancy_test_integral_zero
      T a b hab u g hw η hη hηc hηI v

/-- A smooth zero-mean test on an interval is the derivative of another
smooth test supported in the same interval. -/
theorem smoothTimeTest_zeroMean_primitive (a b : ℝ) (φ : ℝ → ℝ)
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ Ioo a b) (hm : (∫ t, φ t) = 0) :
    ∃ η : ℝ → ℝ, ContDiff ℝ ∞ η ∧ HasCompactSupport η ∧
      tsupport η ⊆ Ioo a b ∧ deriv η = φ := by
  by_cases hne : (tsupport φ).Nonempty
  · obtain ⟨c, hcmin⟩ := hc.exists_isLeast hne
    obtain ⟨d, hdmax⟩ := hc.exists_isGreatest hne
    let η : ℝ → ℝ := fun t => ∫ x in a..t, φ x
    have hdη (t : ℝ) : HasDerivAt η (φ t) t :=
      intervalIntegral.integral_hasDerivAt_right
        (hφ.continuous.intervalIntegrable a t)
        hφ.continuous.stronglyMeasurable.stronglyMeasurableAtFilter
        hφ.continuous.continuousAt
    have heq : deriv η = φ := funext (fun t => (hdη t).deriv)
    have hsη : tsupport η ⊆ Icc c d := by
      apply closure_minimal _ isClosed_Icc
      intro t ht
      by_contra hn
      have hz : η t = 0 := by
        rcases not_and_or.mp hn with hleft | hright
        · have htc : t < c := lt_of_not_ge hleft
          have ha : a < c := (hs hcmin.1).1
          change (∫ x in a..t, φ x) = 0
          calc
            (∫ x in a..t, φ x) = ∫ x in a..t, (0 : ℝ) := by
              apply intervalIntegral.integral_congr
              intro x hx
              apply image_eq_zero_of_notMem_tsupport
              intro hxφ
              have hxc : x < c := lt_of_le_of_lt hx.2 (max_lt ha htc)
              exact (not_lt_of_ge (hcmin.2 hxφ)) hxc
            _ = 0 := by simp
        · have hdt : d < t := lt_of_not_ge hright
          change (∫ x in a..t, φ x) = 0
          rw [intervalIntegral.integral_eq_integral_of_support_subset, hm]
          intro x hx
          have hxφ := subset_tsupport φ hx
          exact ⟨(hs hxφ).1, (hdmax.2 hxφ).trans hdt.le⟩
      exact ht hz
    refine ⟨η, contDiff_infty_iff_deriv.mpr
      ⟨fun t => (hdη t).differentiableAt, heq ▸ hφ⟩,
      isCompact_Icc.of_isClosed_subset (isClosed_tsupport η) hsη, ?_, heq⟩
    intro t ht
    exact ⟨(hs hcmin.1).1.trans_le (hsη ht).1,
      (hsη ht).2.trans_lt (hs hdmax.1).2⟩
  · have hzero : φ = 0 := by
      funext t
      apply image_eq_zero_of_notMem_tsupport
      exact fun ht => hne ⟨t, ht⟩
    subst φ
    exact ⟨0, contDiff_const, HasCompactSupport.zero, by simp, by simp⟩

/-- Vanishing distributional derivative annihilates all zero-mean tests. -/
theorem weakZero_integral_zeroMean (a b : ℝ) (f : ℝ → ℝ)
    (hw : ∀ η : ℝ → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η →
      tsupport η ⊆ Ioo a b → (∫ t in Ioo a b, deriv η t * f t) = 0)
    (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ Ioo a b) (hm : (∫ t, φ t) = 0) :
    (∫ t in Ioo a b, φ t * f t) = 0 := by
  obtain ⟨η, hη, hηc, hηs, hd⟩ := smoothTimeTest_zeroMean_primitive a b φ hφ hc hs hm
  simpa only [hd] using hw η hη hηc hηs

/-- A normalized smooth test supported strictly inside any nonempty interval. -/
theorem smoothTimeTest_exists_integral_one (a b : ℝ) (hab : a < b) :
    ∃ ρ : ℝ → ℝ, ContDiff ℝ ∞ ρ ∧ HasCompactSupport ρ ∧
      tsupport ρ ⊆ Ioo a b ∧ (∫ t, ρ t) = 1 := by
  obtain ⟨x, hx⟩ := nonempty_Ioo.mpr hab
  obtain ⟨ψ, hs, hc, hψ, hrange, hxψ⟩ :=
    exists_contDiff_tsupport_subset (n := ⊤) (isOpen_Ioo.mem_nhds hx)
  have hpos : 0 < ∫ t, ψ t :=
    hψ.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero hc
      (fun t => (hrange (mem_range_self t)).1) (x := x) (by rw [hxψ]; norm_num)
  refine ⟨fun t => (∫ x, ψ x)⁻¹ * ψ t, contDiff_const.mul hψ,
    hc.of_isClosed_subset (isClosed_tsupport _) tsupport_mul_subset_right, ?_, ?_⟩
  · exact (tsupport_mul_subset_right (f := fun _ => (∫ x, ψ x)⁻¹) (g := ψ)).trans hs
  · rw [integral_const_mul, inv_mul_cancel₀ hpos.ne']

/-- The scalar distributional constancy theorem, for integrable functions on
an open bounded interval. -/
theorem weakZero_ae_const (a b : ℝ) (hab : a < b) (f : ℝ → ℝ)
    (hf : IntegrableOn f (Ioo a b))
    (hw : ∀ η : ℝ → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η →
      tsupport η ⊆ Ioo a b → (∫ t in Ioo a b, deriv η t * f t) = 0) :
    ∃ c : ℝ, f =ᵐ[(volume : Measure ℝ).restrict (Ioo a b)] fun _ => c := by
  obtain ⟨ρ, hρ, hρc, hρs, hρm⟩ := smoothTimeTest_exists_integral_one a b hab
  let c := ∫ t in Ioo a b, ρ t * f t
  have hmul (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) :
      IntegrableOn (fun t => φ t * f t) (Ioo a b) :=
    IntegrableOn.continuousOn_mul_of_subset hφ.continuous.continuousOn hf
      isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self
  have hz : (fun t => f t - c) =ᵐ[(volume : Measure ℝ).restrict (Ioo a b)] 0 := by
    apply MathLeanDirichletHeatKernelBounds.Internal.weak_derivative_scalar_zero_of_all_tests
      (Ioo a b) isOpen_Ioo _ (hf.sub (integrableOn_const (hs := by simp)))
    intro φ hφ hφc hφs
    let m := ∫ t, φ t
    have htest := weakZero_integral_zeroMean a b f hw
      (fun t => φ t - m * ρ t) (hφ.sub (contDiff_const.mul hρ))
      (hφc.sub (hρc.of_isClosed_subset (isClosed_tsupport _) tsupport_mul_subset_right))
      ((tsupport_sub _ _).trans
        (union_subset hφs ((tsupport_mul_subset_right (f := fun _ => m) (g := ρ)).trans hρs)))
      (by rw [integral_sub (hφ.continuous.integrable_of_hasCompactSupport hφc)
          ((hρ.continuous.integrable_of_hasCompactSupport hρc).const_mul m),
        integral_const_mul, hρm]; simp [m])
    have hφm : (∫ t in Ioo a b, φ t) = m :=
      setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun t ht => image_eq_zero_of_notMem_tsupport (fun htφ => ht (hφs htφ)))
    have hrel : (∫ t in Ioo a b, φ t * f t) = m * c := by
      simp only [sub_mul, mul_assoc] at htest
      rw [integral_sub (hmul φ hφ) ((hmul ρ hρ).const_mul m),
        integral_const_mul] at htest
      exact sub_eq_zero.mp htest
    have hintφ : IntegrableOn φ (Ioo a b) :=
      (hφ.continuous.integrable_of_hasCompactSupport hφc).integrableOn
    calc
      (∫ t in Ioo a b, (f t - c) * φ t) =
          ∫ t in Ioo a b, (φ t * f t - φ t * c) := by
        congr 1; ext t; ring
      _ = (∫ t in Ioo a b, φ t * f t) - (∫ t in Ioo a b, φ t) * c := by
        rw [integral_sub (hmul φ hφ) (hintφ.mul_const c), integral_mul_const]
      _ = 0 := by rw [hrel, hφm, sub_self]
  refine ⟨c, ?_⟩
  filter_upwards [hz] with t ht
  exact sub_eq_zero.mp ht

/-- A separable energy space supplies a countable norming family for its dual.
The family lies in the closed unit ball, including when the space is trivial. -/
theorem dual_exists_countable_norming
    (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] [SecondCountableTopology V] :
    ∃ v : ℕ → V, (∀ n, ‖v n‖ ≤ 1) ∧
      ∀ (L : V →L[ℝ] ℝ) (C : ℝ), 0 ≤ C →
        (∀ n, ‖L (v n)‖ ≤ C) → ‖L‖ ≤ C := by
  let B := Metric.closedBall (0 : V) 1
  have : Nonempty B := ⟨⟨0, by simp [B]⟩⟩
  let v := TopologicalSpace.denseSeq B
  refine ⟨fun n => (v n : V), fun n => ?_, ?_⟩
  · simpa only [B, Metric.mem_closedBall, dist_zero_right] using (v n).property
  · intro L C hC hLC
    have hball (x : B) : ‖L (x : V)‖ ≤ C :=
      (TopologicalSpace.denseRange_denseSeq B).induction_on x
        (isClosed_le (L.continuous.comp continuous_subtypeVal).norm continuous_const) hLC
    apply ContinuousLinearMap.opNorm_le_of_unit_norm hC
    intro x hx
    exact hball ⟨x, by simp [B, Metric.mem_closedBall, dist_zero_right, hx]⟩

/-- Scalar constancy on a countable norming family is combined on one common
full-measure set before any dual-valued equality is inferred. -/
theorem dual_weakZero_ae_const
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [SecondCountableTopology V]
    (a b : ℝ) (hab : a < b) (f : ℝ → V →L[ℝ] ℝ)
    (hf : IntegrableOn f (Ioo a b))
    (hw : ∀ η : ℝ → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η →
      tsupport η ⊆ Ioo a b → ∀ v : V,
        (∫ t in Ioo a b, deriv η t * f t v) = 0) :
    ∃ c : V →L[ℝ] ℝ, f =ᵐ[(volume : Measure ℝ).restrict (Ioo a b)] fun _ => c := by
  obtain ⟨v, hv, hnorm⟩ := dual_exists_countable_norming V
  have hscalar (n : ℕ) := weakZero_ae_const a b hab (fun t => f t (v n))
    (hf.apply_continuousLinearMap (v n))
    (fun η hη hc hs => hw η hη hc hs (v n))
  choose c hc using hscalar
  have hcommon : ∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioo a b),
      ∀ n, f t (v n) = c n := ae_all_iff.mpr hc
  have hμ : (volume : Measure ℝ).restrict (Ioo a b) ≠ 0 := by
    simp [Measure.restrict_eq_zero, Real.volume_Ioo, hab]
  have : NeZero ((volume : Measure ℝ).restrict (Ioo a b)) := ⟨hμ⟩
  obtain ⟨t₀, ht₀⟩ := hcommon.exists
  refine ⟨f t₀, ?_⟩
  filter_upwards [hcommon] with t ht
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  apply le_antisymm _ (norm_nonneg _)
  apply hnorm (f t - f t₀) 0 le_rfl
  intro n
  simp only [sub_apply, ht n, ht₀ n, sub_self, norm_zero, le_refl]

/-- A Bochner L¹ dual-valued path with an L¹ distributional derivative agrees
a.e. with a constant plus its primitive. This supplies an absolutely continuous
representative without imposing any initial value on the original path. -/
theorem dualPrimitive_exists
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    [SecondCountableTopology V]
    (a b : ℝ) (hab : a ≤ b) (f g : ℝ → V →L[ℝ] ℝ)
    (hf : IntegrableOn f (Ioo a b)) (hg : IntegrableOn g (Ioo a b))
    (hw : ∀ η : ℝ → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η →
      tsupport η ⊆ Ioo a b → ∀ v : V,
        -(∫ t in Ioo a b, deriv η t * f t v) = ∫ t in Ioo a b, η t * g t v) :
    ∃ c : V →L[ℝ] ℝ,
      f =ᵐ[(volume : Measure ℝ).restrict (Ioo a b)] (fun t => c + dualPrimitive a g t) ∧
      AbsolutelyContinuousOnInterval (fun t => c + dualPrimitive a g t) a b := by
  rcases hab.eq_or_lt with rfl | hab
  · exact ⟨0, by simp [Filter.EventuallyEq], .refl _ _⟩
  have hgi : IntervalIntegrable g volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).mpr hg
  have hpcont : ContinuousOn (dualPrimitive a g) (Icc a b) := by
    simpa only [uIcc_of_le hab.le] using dualPrimitive_continuousOn a b g hgi
  have hp : IntegrableOn (dualPrimitive a g) (Ioo a b) :=
    (hpcont.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  have hdiff := hf.sub hp
  obtain ⟨c, hc⟩ := dual_weakZero_ae_const a b hab
    (fun t => f t - dualPrimitive a g t) hdiff (by
      intro η hη hηc hηs v
      have hfv := hf.apply_continuousLinearMap v
      have hpv := hp.apply_continuousLinearMap v
      have hderiv : ContinuousOn (deriv η) (Icc a b) :=
        (hη.continuous_deriv (by norm_num)).continuousOn
      have hfd : IntegrableOn (fun t => deriv η t * f t v) (Ioo a b) :=
        IntegrableOn.continuousOn_mul_of_subset hderiv hfv isCompact_Icc
          measurableSet_Ioo Ioo_subset_Icc_self
      have hpd : IntegrableOn (fun t => deriv η t * dualPrimitive a g t v)
          (Ioo a b) :=
        IntegrableOn.continuousOn_mul_of_subset hderiv hpv isCompact_Icc
          measurableSet_Ioo Ioo_subset_Icc_self
      have hηa : η a = 0 := image_eq_zero_of_notMem_tsupport
        (fun ht => (hηs ht).1.ne rfl)
      have hηb : η b = 0 := image_eq_zero_of_notMem_tsupport
        (fun ht => (hηs ht).2.ne rfl)
      have hprim := dualPrimitive_eval_weak_derivative a b hab.le g hgi η hη hηa hηb v
      simp only [intervalIntegral.integral_of_le hab.le,
        integral_Ioc_eq_integral_Ioo] at hprim
      have hpath := hw η hη hηc hηs v
      simp only [sub_apply, mul_sub]
      rw [integral_sub hfd hpd]
      linarith only [hpath, hprim])
  refine ⟨c, ?_, ?_⟩
  · filter_upwards [hc] with t ht
    exact sub_eq_iff_eq_add.mp ht
  · exact (isometry_add_left c).lipschitzWith.comp_absolutelyContinuousOnInterval
      (dualPrimitive_absolutelyContinuousOnInterval a b g hgi)

/-- The absolutely continuous dual representative has the derivative's exact
Bochner integral as its increment on every subinterval, including endpoints. -/
theorem dualPrimitive_eq_integral
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    [SecondCountableTopology V]
    (a b : ℝ) (hab : a ≤ b) (f g : ℝ → V →L[ℝ] ℝ)
    (hf : IntegrableOn f (Ioo a b)) (hg : IntegrableOn g (Ioo a b))
    (hw : ∀ η : ℝ → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η →
      tsupport η ⊆ Ioo a b → ∀ v : V,
        -(∫ t in Ioo a b, deriv η t * f t v) = ∫ t in Ioo a b, η t * g t v) :
    ∃ F : ℝ → V →L[ℝ] ℝ,
      AbsolutelyContinuousOnInterval F a b ∧
      f =ᵐ[(volume : Measure ℝ).restrict (Ioo a b)] F ∧
      ∀ r ∈ Icc a b, ∀ t ∈ Icc a b, F t - F r = ∫ τ in r..t, g τ := by
  obtain ⟨c, hc, hAC⟩ := dualPrimitive_exists a b hab f g hf hg hw
  refine ⟨fun t => c + dualPrimitive a g t, hAC, hc, ?_⟩
  intro r hr t ht
  rw [add_sub_add_left_eq_sub]
  exact dualPrimitive_interval_sub a b g
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hab).mpr hg) hr ht

/-- The primitive theorem applied to the W graph in any separable Hilbert
triple, using finite-interval L² to L¹ inclusion for both Bochner paths. -/
theorem HasEnergyTimeDerivative.dual_representative
    {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : HilbertTriple V H) (a b : ℝ) (hab : a ≤ b)
    (u : Lp V 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (g : Lp (V →L[ℝ] ℝ) 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (hw : HasEnergyTimeDerivative T (Ioo a b) u g) :
    ∃ F : ℝ → V →L[ℝ] ℝ,
      AbsolutelyContinuousOnInterval F a b ∧
      (fun t => T.pivot (T.inclusion (u t)))
        =ᵐ[(volume : Measure ℝ).restrict (Ioo a b)] F ∧
      ∀ r ∈ Icc a b, ∀ t ∈ Icc a b, F t - F r = ∫ τ in r..t, g τ := by
  let : CompleteSpace V := T.completeV
  let : SecondCountableTopology V := T.separableV
  let L := T.pivotCLM.comp T.inclusion
  have hfLp : MemLp (fun t => L (u t)) 2
      ((volume : Measure ℝ).restrict (Ioo a b)) :=
    L.comp_memLp' (Lp.memLp u)
  have hf : IntegrableOn (fun t => T.pivot (T.inclusion (u t))) (Ioo a b) :=
    memLp_one_iff_integrable.mp (hfLp.mono_exponent (by norm_num))
  have hg : IntegrableOn (g : ℝ → V →L[ℝ] ℝ) (Ioo a b) :=
    memLp_one_iff_integrable.mp ((Lp.memLp g).mono_exponent (by norm_num))
  exact dualPrimitive_eq_integral a b hab _ _ hf hg hw

/-- Restriction preserves the actual dual representative, including its endpoint
traces and exact derivative increments. -/
theorem energyDerivative_restrict
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (a b c d : ℝ) (hab : a ≤ b) (hcd : a ≤ c ∧ d ≤ b) (hcd' : c ≤ d)
    (F : ℝ → V →L[ℝ] ℝ) (g : ℝ → V →L[ℝ] ℝ)
    (hF : AbsolutelyContinuousOnInterval F a b)
    (hinc : ∀ r ∈ Icc a b, ∀ t ∈ Icc a b,
      F t - F r = ∫ τ in r..t, g τ) :
    AbsolutelyContinuousOnInterval F c d ∧
      (∀ r ∈ Icc c d, ∀ t ∈ Icc c d,
        F t - F r = ∫ τ in r..t, g τ) ∧
      ContinuousWithinAt F (Icc a b) a ∧
      ContinuousWithinAt F (Icc a b) b := by
  have hsub : Icc c d ⊆ Icc a b := by
    intro t ht
    exact ⟨hcd.1.trans ht.1, ht.2.trans hcd.2⟩
  refine ⟨hF.mono (by simpa [uIcc_of_le hab, uIcc_of_le hcd'] using hsub),
    ?_, ?_, ?_⟩
  · intro r hr t ht
    exact hinc r (hsub hr) t (hsub ht)
  · have hcont : ContinuousOn F (Icc a b) := by
      simpa [uIcc_of_le hab] using hF.continuousOn
    exact hcont.continuousWithinAt ⟨le_rfl, hab⟩
  · have hcont : ContinuousOn F (Icc a b) := by
      simpa [uIcc_of_le hab] using hF.continuousOn
    exact hcont.continuousWithinAt ⟨hab, le_rfl⟩

/-- Two continuous dual representatives of the same a.e. path have identical
traces at every time, including both endpoints. -/
theorem dualTrace_unique
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (a b : ℝ) (hab : a < b) (F G : ℝ → V →L[ℝ] ℝ)
    (hF : AbsolutelyContinuousOnInterval F a b)
    (hG : AbsolutelyContinuousOnInterval G a b)
    (hFG : F =ᵐ[(volume : Measure ℝ).restrict (Ioo a b)] G) :
    EqOn F G (Icc a b) := by
  apply Measure.eqOn_Icc_of_ae_eq (volume : Measure ℝ) hab.ne
  · exact ae_restrict_of_ae_eq_of_ae_restrict Ioo_ae_eq_Icc hFG
  · simpa [uIcc_of_le hab.le] using hF.continuousOn
  · simpa [uIcc_of_le hab.le] using hG.continuousOn

/-- Matching dual traces glue two derivative primitives without a boundary
jump. The resulting representative has the same Bochner increment across the
join as on either side. -/
theorem energyDerivative_glue
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (a r b : ℝ) (har : a ≤ r) (hrb : r ≤ b)
    (F₁ F₂ : ℝ → V →L[ℝ] ℝ) (g : ℝ → V →L[ℝ] ℝ)
    (hg : IntervalIntegrable g volume a b)
    (hleft : ∀ s ∈ Icc a r, ∀ t ∈ Icc a r,
      F₁ t - F₁ s = ∫ τ in s..t, g τ)
    (hright : ∀ s ∈ Icc r b, ∀ t ∈ Icc r b,
      F₂ t - F₂ s = ∫ τ in s..t, g τ)
    (htrace : F₁ r = F₂ r) :
    ∃ F : ℝ → V →L[ℝ] ℝ,
      AbsolutelyContinuousOnInterval F a b ∧
      EqOn F F₁ (Icc a r) ∧ EqOn F F₂ (Icc r b) ∧
      (∀ s ∈ Icc a b, ∀ t ∈ Icc a b,
        F t - F s = ∫ τ in s..t, g τ) := by
  let F : ℝ → V →L[ℝ] ℝ := fun t => F₁ a + dualPrimitive a g t
  have hAC : AbsolutelyContinuousOnInterval F a b :=
    (isometry_add_left (F₁ a)).lipschitzWith.comp_absolutelyContinuousOnInterval
      (dualPrimitive_absolutelyContinuousOnInterval a b g hg)
  have hbase : F a = F₁ a := by simp [F, dualPrimitive]
  have hinc : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b,
      F t - F s = ∫ τ in s..t, g τ := by
    intro s hs t ht
    change (F₁ a + dualPrimitive a g t) - (F₁ a + dualPrimitive a g s) = _
    rw [add_sub_add_left_eq_sub]
    exact dualPrimitive_interval_sub a b g hg hs ht
  have hleftEq : EqOn F F₁ (Icc a r) := by
    intro t ht
    have ha : a ∈ Icc a r := ⟨le_rfl, har⟩
    have hab : a ∈ Icc a b := ⟨le_rfl, har.trans hrb⟩
    have htb : t ∈ Icc a b := ⟨ht.1, ht.2.trans hrb⟩
    have hi := hinc a hab t htb
    rw [hbase] at hi
    have hh := hi.trans (hleft a ha t ht).symm
    have heq := congrArg (fun z => z + F₁ a) hh
    simpa only [sub_add_cancel] using heq
  have hrightEq : EqOn F F₂ (Icc r b) := by
    intro t ht
    have hr : r ∈ Icc r b := ⟨le_rfl, hrb⟩
    have hrab : r ∈ Icc a b := ⟨har, hrb⟩
    have htb : t ∈ Icc a b := ⟨har.trans ht.1, ht.2⟩
    have hi := hinc r hrab t htb
    rw [hleftEq ⟨har, le_rfl⟩, htrace] at hi
    have hh := hi.trans (hright r hr t ht).symm
    have heq := congrArg (fun z => z + F₂ r) hh
    simpa only [sub_add_cancel] using heq
  exact ⟨F, hAC, hleftEq, hrightEq, hinc⟩

/-- Gluing only needs almost-everywhere agreement of the local derivatives with
the integrable global derivative. In particular, their values at the join do
not affect any cross-join increment. -/
theorem energyDerivative_glue_ae
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (a r b : ℝ) (har : a ≤ r) (hrb : r ≤ b)
    (F₁ F₂ : ℝ → V →L[ℝ] ℝ)
    (g₁ g₂ g : ℝ → V →L[ℝ] ℝ)
    (hg : IntervalIntegrable g volume a b)
    (hleft : ∀ s ∈ Icc a r, ∀ t ∈ Icc a r,
      F₁ t - F₁ s = ∫ τ in s..t, g₁ τ)
    (hright : ∀ s ∈ Icc r b, ∀ t ∈ Icc r b,
      F₂ t - F₂ s = ∫ τ in s..t, g₂ τ)
    (hg₁ : g₁ =ᵐ[(volume : Measure ℝ).restrict (Icc a r)] g)
    (hg₂ : g₂ =ᵐ[(volume : Measure ℝ).restrict (Icc r b)] g)
    (htrace : F₁ r = F₂ r) :
    ∃ F : ℝ → V →L[ℝ] ℝ,
      AbsolutelyContinuousOnInterval F a b ∧
      EqOn F F₁ (Icc a r) ∧ EqOn F F₂ (Icc r b) ∧
      (∀ s ∈ Icc a b, ∀ t ∈ Icc a b,
        F t - F s = ∫ τ in s..t, g τ) := by
  apply energyDerivative_glue a r b har hrb F₁ F₂ g hg
  · intro s hs t ht
    rw [hleft s hs t ht]
    apply intervalIntegral.integral_congr_ae_restrict
    apply ae_restrict_of_ae_restrict_of_subset _ hg₁
    intro x hx
    rcases (mem_uIoc).mp hx with hx | hx
    · exact ⟨hs.1.trans hx.1.le, hx.2.trans ht.2⟩
    · exact ⟨ht.1.trans hx.1.le, hx.2.trans hs.2⟩
  · intro s hs t ht
    rw [hright s hs t ht]
    apply intervalIntegral.integral_congr_ae_restrict
    apply ae_restrict_of_ae_restrict_of_subset _ hg₂
    intro x hx
    rcases (mem_uIoc).mp hx with hx | hx
    · exact ⟨hs.1.trans hx.1.le, hx.2.trans ht.2⟩
    · exact ⟨ht.1.trans hx.1.le, hx.2.trans hs.2⟩
  · exact htrace

/-- Local square-integrable paths on adjacent intervals assemble into a
square-integrable path on their union. The join time is irrelevant to L². -/
theorem adjacentLp_glue
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a r b : ℝ) (har : a < r) (hrb : r < b)
    (f₁ : Lp E 2 ((volume : Measure ℝ).restrict (Ioo a r)))
    (f₂ : Lp E 2 ((volume : Measure ℝ).restrict (Ioo r b))) :
    ∃ f : Lp E 2 ((volume : Measure ℝ).restrict (Ioo a b)),
      (f : ℝ → E) =ᵐ[(volume : Measure ℝ).restrict (Ioo a r)] (f₁ : ℝ → E) ∧
      (f : ℝ → E) =ᵐ[(volume : Measure ℝ).restrict (Ioo r b)] (f₂ : ℝ → E) := by
  let μ : Measure ℝ := (volume : Measure ℝ).restrict (Ioo a b)
  let h : ℝ → E := (Iio r).piecewise (f₁ : ℝ → E) (f₂ : ℝ → E)
  have hμ₁ : μ.restrict (Iio r) = (volume : Measure ℝ).restrict (Ioo a r) := by
    change ((volume : Measure ℝ).restrict (Ioo a b)).restrict (Iio r) = _
    rw [Measure.restrict_restrict measurableSet_Iio]
    congr 1
    ext t
    simp only [mem_inter_iff, mem_Iio, mem_Ioo]
    grind
  have hμ₂ : μ.restrict (Iio r)ᶜ =
      (volume : Measure ℝ).restrict (Ioo r b) := by
    change ((volume : Measure ℝ).restrict (Ioo a b)).restrict (Iio r)ᶜ = _
    rw [show (Iio r)ᶜ = Ici r by ext t; simp,
      Measure.restrict_restrict measurableSet_Ici]
    have hs : Ici r ∩ Ioo a b = Ico r b := by
      ext t
      simp only [mem_inter_iff, mem_Ici, mem_Ioo, mem_Ico]
      grind
    rw [hs]
    exact (Measure.restrict_congr_set (Ioo_ae_eq_Ico :
      Ioo r b =ᵐ[(volume : Measure ℝ)] Ico r b)).symm
  have hh : MemLp h 2 μ := by
    apply MemLp.piecewise measurableSet_Iio.nullMeasurableSet
    · rw [hμ₁]
      exact Lp.memLp f₁
    · rw [hμ₂]
      exact Lp.memLp f₂
  let f : Lp E 2 μ := hh.toLp h
  refine ⟨f, ?_, ?_⟩
  · have heq := ae_restrict_of_ae_restrict_of_subset
        (show Ioo a r ⊆ Ioo a b by intro t ht; exact ⟨ht.1, ht.2.trans hrb⟩)
        (hh.coeFn_toLp)
    filter_upwards [heq, ae_restrict_mem measurableSet_Ioo] with t ht hmem
    exact ht.trans (by simp [h, hmem.2])
  · have heq := ae_restrict_of_ae_restrict_of_subset
        (show Ioo r b ⊆ Ioo a b by intro t ht; exact ⟨har.trans ht.1, ht.2⟩)
        (hh.coeFn_toLp)
    filter_upwards [heq, ae_restrict_mem measurableSet_Ioo] with t ht hmem
    exact ht.trans (by simp [h, not_lt.mpr hmem.1.le])

/-- An almost-everywhere property on each side of a join holds on the
whole interval. The singleton join has zero Lebesgue measure. -/
theorem adjacent_ae_glue
    (a r b : ℝ) (har : a < r) (hrb : r < b) (P : ℝ → Prop)
    (h₁ : ∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioo a r), P t)
    (h₂ : ∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioo r b), P t) :
    ∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioo a b), P t := by
  let μ : Measure ℝ := (volume : Measure ℝ).restrict (Ioo a b)
  have hμ₁ : μ.restrict (Iio r) = (volume : Measure ℝ).restrict (Ioo a r) := by
    change ((volume : Measure ℝ).restrict (Ioo a b)).restrict (Iio r) = _
    rw [Measure.restrict_restrict measurableSet_Iio]
    congr 1
    ext t
    simp only [mem_inter_iff, mem_Iio, mem_Ioo]
    grind
  have hμ₂ : μ.restrict (Iio r)ᶜ =
      (volume : Measure ℝ).restrict (Ioo r b) := by
    change ((volume : Measure ℝ).restrict (Ioo a b)).restrict (Iio r)ᶜ = _
    rw [show (Iio r)ᶜ = Ici r by ext t; simp,
      Measure.restrict_restrict measurableSet_Ici]
    have hs : Ici r ∩ Ioo a b = Ico r b := by
      ext t
      simp only [mem_inter_iff, mem_Ici, mem_Ioo, mem_Ico]
      grind
    rw [hs]
    exact (Measure.restrict_congr_set (Ioo_ae_eq_Ico :
      Ioo r b =ᵐ[(volume : Measure ℝ)] Ico r b)).symm
  apply ae_of_ae_restrict_of_ae_restrict_compl (Iio r)
  · rwa [hμ₁]
  · rwa [hμ₂]

/-- A global L² pair whose pivot has the correct continuous dual primitive
satisfies the distributional time-derivative identity. -/
theorem energyDerivative_of_dual_representative
    {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : HilbertTriple V H) (a b : ℝ) (hab : a ≤ b)
    (u : Lp V 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (g : Lp (V →L[ℝ] ℝ) 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (F : ℝ → V →L[ℝ] ℝ)
    (hF : (fun t => T.pivot (T.inclusion ((u : ℝ → V) t)))
      =ᵐ[(volume : Measure ℝ).restrict (Ioo a b)] F)
    (hinc : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b,
      F t - F s = ∫ τ in s..t, (g τ : V →L[ℝ] ℝ)) :
    HasEnergyTimeDerivative T (Ioo a b) u g := by
  let : CompleteSpace V := T.completeV
  have hg := dualPrimitive_intervalIntegrable_of_Lp a b hab g
  have hpoint : ∀ t ∈ Icc a b, F t = F a + dualPrimitive a g t := by
    intro t ht
    have hi := hinc a ⟨le_rfl, hab⟩ t ht
    simpa [dualPrimitive, add_comm] using (sub_eq_iff_eq_add.mp hi)
  intro η hη hηc hηI v
  have hηa : η a = 0 := image_eq_zero_of_notMem_tsupport (by
    intro ha
    exact (hηI ha).1.ne rfl)
  have hηb : η b = 0 := image_eq_zero_of_notMem_tsupport (by
    intro hb
    exact (hηI hb).2.ne rfl)
  have hp := dualPrimitive_eval_weak_derivative a b hab
    (g : ℝ → V →L[ℝ] ℝ) hg η hη hηa hηb v
  have hderivη : IntervalIntegrable (deriv η) volume a b :=
    (hη.continuous_deriv (by norm_num)).intervalIntegrable a b
  have hzero : (∫ t in a..b, deriv η t * F a v) = 0 := by
    rw [intervalIntegral.integral_mul_const]
    rw [intervalIntegral.integral_deriv_eq_sub
      (fun x _ => hη.differentiable (by norm_num) x) hderivη]
    simp [hηa, hηb]
  have hcontP : ContinuousOn (fun t => dualPrimitive a g t v) (Icc a b) := by
    have hcont := dualPrimitive_continuousOn a b (g : ℝ → V →L[ℝ] ℝ) hg
    simpa only [Function.comp_def, ContinuousLinearMap.apply_apply, uIcc_of_le hab] using
      (ContinuousLinearMap.apply ℝ ℝ v).continuous.comp_continuousOn hcont
  have hcontη : ContinuousOn (deriv η) (Icc a b) :=
    (hη.continuous_deriv (by norm_num)).continuousOn
  have hconstInt : IntervalIntegrable (fun t => deriv η t * F a v) volume a b :=
    (hcontη.mul continuousOn_const).intervalIntegrable_of_Icc hab
  have hprimInt : IntervalIntegrable
      (fun t => deriv η t * dualPrimitive a g t v) volume a b :=
    (hcontη.mul hcontP).intervalIntegrable_of_Icc hab
  have hmain : -(∫ t in a..b,
      deriv η t * (F a v + dualPrimitive a g t v)) =
      ∫ t in a..b, η t * g t v := by
    have hsplit : (∫ t in a..b,
        deriv η t * (F a v + dualPrimitive a g t v)) =
        (∫ t in a..b, deriv η t * F a v) +
          (∫ t in a..b, deriv η t * dualPrimitive a g t v) := by
      convert intervalIntegral.integral_add hconstInt hprimInt using 1;
        congr 1; ext t; ring
    rw [hsplit, hzero, zero_add]
    exact hp
  have hpath : ∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioo a b),
      T.pivot (T.inclusion ((u : ℝ → V) t)) v =
        F a v + dualPrimitive a g t v := by
    filter_upwards [hF, ae_restrict_mem measurableSet_Ioo] with t ht hmem
    rw [ht, hpoint t ⟨hmem.1.le, hmem.2.le⟩]
    simp
  have hleft : (∫ t in Ioo a b,
      deriv η t * T.pivot (T.inclusion ((u : ℝ → V) t)) v) =
      ∫ t in Ioo a b, deriv η t * (F a v + dualPrimitive a g t v) := by
    apply integral_congr_ae
    filter_upwards [hpath] with t ht
    rw [ht]
  rw [hleft]
  convert hmain using 1 <;>
    simp only [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo]

/-- Two W paths with the same dual trace glue to a W path. The global weak
derivative is the L² assembly of the local derivatives, so no Dirac mass is
introduced at the join. -/
theorem HasEnergyTimeDerivative.glue
    {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : HilbertTriple V H) (a r b : ℝ) (har : a < r) (hrb : r < b)
    (u₁ : Lp V 2 ((volume : Measure ℝ).restrict (Ioo a r)))
    (u₂ : Lp V 2 ((volume : Measure ℝ).restrict (Ioo r b)))
    (g₁ : Lp (V →L[ℝ] ℝ) 2 ((volume : Measure ℝ).restrict (Ioo a r)))
    (g₂ : Lp (V →L[ℝ] ℝ) 2 ((volume : Measure ℝ).restrict (Ioo r b)))
    (hW₁ : HasEnergyTimeDerivative T (Ioo a r) u₁ g₁)
    (hW₂ : HasEnergyTimeDerivative T (Ioo r b) u₂ g₂)
    (htrace : ∀ F₁ F₂ : ℝ → V →L[ℝ] ℝ,
      (fun t => T.pivot (T.inclusion ((u₁ : ℝ → V) t)))
        =ᵐ[(volume : Measure ℝ).restrict (Ioo a r)] F₁ →
      (fun t => T.pivot (T.inclusion ((u₂ : ℝ → V) t)))
        =ᵐ[(volume : Measure ℝ).restrict (Ioo r b)] F₂ →
      AbsolutelyContinuousOnInterval F₁ a r →
      AbsolutelyContinuousOnInterval F₂ r b → F₁ r = F₂ r) :
    ∃ (u : Lp V 2 ((volume : Measure ℝ).restrict (Ioo a b)))
      (g : Lp (V →L[ℝ] ℝ) 2 ((volume : Measure ℝ).restrict (Ioo a b))),
      HasEnergyTimeDerivative T (Ioo a b) u g ∧
      (u : ℝ → V) =ᵐ[(volume : Measure ℝ).restrict (Ioo a r)] (u₁ : ℝ → V) ∧
      (u : ℝ → V) =ᵐ[(volume : Measure ℝ).restrict (Ioo r b)] (u₂ : ℝ → V) ∧
      (g : ℝ → V →L[ℝ] ℝ) =ᵐ[(volume : Measure ℝ).restrict (Ioo a r)]
        (g₁ : ℝ → V →L[ℝ] ℝ) ∧
      (g : ℝ → V →L[ℝ] ℝ) =ᵐ[(volume : Measure ℝ).restrict (Ioo r b)]
        (g₂ : ℝ → V →L[ℝ] ℝ) := by
  obtain ⟨u, hu₁, hu₂⟩ := adjacentLp_glue a r b har hrb u₁ u₂
  obtain ⟨g, hg₁, hg₂⟩ := adjacentLp_glue a r b har hrb g₁ g₂
  obtain ⟨F₁, hAC₁, hae₁, hinc₁⟩ :=
    HasEnergyTimeDerivative.dual_representative T a r har.le u₁ g₁ hW₁
  obtain ⟨F₂, hAC₂, hae₂, hinc₂⟩ :=
    HasEnergyTimeDerivative.dual_representative T r b hrb.le u₂ g₂ hW₂
  have hg₁' : (g₁ : ℝ → V →L[ℝ] ℝ) =ᵐ[
      (volume : Measure ℝ).restrict (Icc a r)] (g : ℝ → V →L[ℝ] ℝ) := by
    let f₁ : ℝ → V →L[ℝ] ℝ := g₁
    let f : ℝ → V →L[ℝ] ℝ := g
    have h : f₁ =ᵐ[(volume : Measure ℝ).restrict (Ioo a r)] f := hg₁.symm
    exact (Measure.restrict_congr_set (Ioo_ae_eq_Icc :
      Ioo a r =ᵐ[(volume : Measure ℝ)] Icc a r)) ▸ h
  have hg₂' : (g₂ : ℝ → V →L[ℝ] ℝ) =ᵐ[
      (volume : Measure ℝ).restrict (Icc r b)] (g : ℝ → V →L[ℝ] ℝ) := by
    let f₂ : ℝ → V →L[ℝ] ℝ := g₂
    let f : ℝ → V →L[ℝ] ℝ := g
    have h : f₂ =ᵐ[(volume : Measure ℝ).restrict (Ioo r b)] f := hg₂.symm
    exact (Measure.restrict_congr_set (Ioo_ae_eq_Icc :
      Ioo r b =ᵐ[(volume : Measure ℝ)] Icc r b)) ▸ h
  have hglobalInt := dualPrimitive_intervalIntegrable_of_Lp a b (har.le.trans hrb.le) g
  obtain ⟨F, _, hF₁, hF₂, hinc⟩ := energyDerivative_glue_ae
    a r b har.le hrb.le F₁ F₂ g₁ g₂ g hglobalInt hinc₁ hinc₂
      hg₁' hg₂' (htrace F₁ F₂ hae₁ hae₂ hAC₁ hAC₂)
  have hleft : (fun t => T.pivot (T.inclusion ((u : ℝ → V) t)))
      =ᵐ[(volume : Measure ℝ).restrict (Ioo a r)] F := by
    filter_upwards [hu₁, hae₁, ae_restrict_mem measurableSet_Ioo]
      with t ht hu hmem
    rw [ht, hu, hF₁ ⟨hmem.1.le, hmem.2.le⟩]
  have hright : (fun t => T.pivot (T.inclusion ((u : ℝ → V) t)))
      =ᵐ[(volume : Measure ℝ).restrict (Ioo r b)] F := by
    filter_upwards [hu₂, hae₂, ae_restrict_mem measurableSet_Ioo]
      with t ht hu hmem
    rw [ht, hu, hF₂ ⟨hmem.1.le, hmem.2.le⟩]
  have hglobal := adjacent_ae_glue a r b har hrb _ hleft hright
  exact ⟨u, g, energyDerivative_of_dual_representative T a b
    (har.le.trans hrb.le) u g F hglobal hinc, hu₁, hu₂, hg₁, hg₂⟩

/-- A W path restricts to every open subinterval, with its L² path and
derivative agreeing almost everywhere with the original pair. -/
theorem HasEnergyTimeDerivative.restrict
    {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : HilbertTriple V H) (a b c d : ℝ)
    (hac : a ≤ c) (_hcd : c < d) (hdb : d ≤ b)
    (u : Lp V 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (g : Lp (V →L[ℝ] ℝ) 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (hW : HasEnergyTimeDerivative T (Ioo a b) u g) :
    ∃ (u' : Lp V 2 ((volume : Measure ℝ).restrict (Ioo c d)))
      (g' : Lp (V →L[ℝ] ℝ) 2 ((volume : Measure ℝ).restrict (Ioo c d))),
      HasEnergyTimeDerivative T (Ioo c d) u' g' ∧
      (u' : ℝ → V) =ᵐ[(volume : Measure ℝ).restrict (Ioo c d)] (u : ℝ → V) ∧
      (g' : ℝ → V →L[ℝ] ℝ) =ᵐ[(volume : Measure ℝ).restrict (Ioo c d)]
        (g : ℝ → V →L[ℝ] ℝ) := by
  have hsub : Ioo c d ⊆ Ioo a b := by
    intro t ht
    exact ⟨lt_of_le_of_lt hac ht.1, lt_of_lt_of_le ht.2 hdb⟩
  have hμ : (volume : Measure ℝ).restrict (Ioo c d) ≤
      (volume : Measure ℝ).restrict (Ioo a b) :=
    Measure.restrict_mono hsub le_rfl
  let hu : MemLp (u : ℝ → V) 2 ((volume : Measure ℝ).restrict (Ioo c d)) :=
    (Lp.memLp u).mono_measure hμ
  let hg : MemLp (g : ℝ → V →L[ℝ] ℝ) 2
      ((volume : Measure ℝ).restrict (Ioo c d)) :=
    (Lp.memLp g).mono_measure hμ
  let u' := hu.toLp (u : ℝ → V)
  let g' := hg.toLp (g : ℝ → V →L[ℝ] ℝ)
  have hua : (u' : ℝ → V) =ᵐ[(volume : Measure ℝ).restrict (Ioo c d)]
      (u : ℝ → V) := hu.coeFn_toLp
  have hga : (g' : ℝ → V →L[ℝ] ℝ) =ᵐ[
      (volume : Measure ℝ).restrict (Ioo c d)] (g : ℝ → V →L[ℝ] ℝ) :=
    hg.coeFn_toLp
  refine ⟨u', g', ?_, hua, hga⟩
  intro η hη hηc hηI v
  have hηBig : tsupport η ⊆ Ioo a b := hηI.trans hsub
  have hbig := hW η hη hηc hηBig v
  have hleft : (∫ t in Ioo a b,
      deriv η t * T.pivot (T.inclusion ((u : ℝ → V) t)) v) =
      ∫ t in Ioo c d, deriv η t * T.pivot (T.inclusion ((u : ℝ → V) t)) v := by
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioo hsub
    intro t ht
    have hz : deriv η t = 0 := deriv_of_notMem_tsupport (by
      intro hts
      exact ht.2 (hηI hts))
    simp [hz]
  have hright : (∫ t in Ioo a b, η t * (g t : V →L[ℝ] ℝ) v) =
      ∫ t in Ioo c d, η t * (g t : V →L[ℝ] ℝ) v := by
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioo hsub
    intro t ht
    have hz : η t = 0 := image_eq_zero_of_notMem_tsupport (by
      intro hts
      exact ht.2 (hηI hts))
    simp [hz]
  rw [hleft, hright] at hbig
  have hleftAe : (∫ t in Ioo c d,
      deriv η t * T.pivot (T.inclusion ((u' : ℝ → V) t)) v) =
      ∫ t in Ioo c d, deriv η t * T.pivot (T.inclusion ((u : ℝ → V) t)) v := by
    apply integral_congr_ae
    filter_upwards [hua] with t ht
    rw [ht]
  have hrightAe : (∫ t in Ioo c d, η t * (g' t : V →L[ℝ] ℝ) v) =
      ∫ t in Ioo c d, η t * (g t : V →L[ℝ] ℝ) v := by
    apply integral_congr_ae
    filter_upwards [hga] with t ht
    rw [ht]
  rw [hleftAe, hrightAe]
  exact hbig

end MathLeanDirichletHeatKernelBounds.Internal.Variational
