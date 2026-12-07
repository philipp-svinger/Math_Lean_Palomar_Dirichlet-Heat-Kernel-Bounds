/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Support
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-! Finite-dimensional approximation of smooth energy-space test paths. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open Set
open MeasureTheory
open scoped ContDiff

/-- A single finite-rank contraction approximates a compact subset of a real
Hilbert space. No separability or choice of a global orthonormal basis is needed. -/
theorem compact_finiteRank_approximation
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {S : Set V} (hS : IsCompact S) {ε : ℝ} (hε : 0 < ε) :
    ∃ P : V →L[ℝ] V, FiniteDimensional ℝ P.range ∧ ‖P‖ ≤ 1 ∧
      ∀ x ∈ S, ‖P x - x‖ < ε := by
  obtain ⟨F, _, hF, hcover⟩ := hS.finite_cover_balls (half_pos hε)
  let E := Submodule.span ℝ F
  let : FiniteDimensional ℝ E := FiniteDimensional.span_of_finite ℝ hF
  refine ⟨E.starProjection, ?_, E.starProjection_norm_le, ?_⟩
  · change FiniteDimensional ℝ E.starProjection.range
    rw [Submodule.range_starProjection]
    infer_instance
  · intro x hx
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp (hcover hx)
    have hyE : y ∈ E := Submodule.subset_span hy
    have hfix : E.starProjection y = y :=
      E.starProjection_eq_self_iff.mpr hyE
    have hdist : ‖x - y‖ < ε / 2 := by
      simpa only [Metric.mem_ball, dist_eq_norm] using hxy
    calc
      ‖E.starProjection x - x‖ = ‖E.starProjection (x - y) - (x - y)‖ := by
        rw [map_sub, hfix]
        congr 1
        abel
      _ ≤ ‖E.starProjection (x - y)‖ + ‖x - y‖ := norm_sub_le _ _
      _ ≤ ‖x - y‖ + ‖x - y‖ := by
        gcongr
        exact E.norm_starProjection_apply_le _
      _ < ε := by linarith

/-- Finite-rank approximation in the strong C¹ topology on a compact time
set. The same projection acts on the path and its actual derivative, and
cannot enlarge time support. In particular it preserves compact time support. -/
theorem smoothPath_finiteRank_approximation
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {U : ℝ → V} (hU : ContDiff ℝ ∞ U)
    {J : Set ℝ} (hJ : IsCompact J) {ε : ℝ} (hε : 0 < ε) :
    ∃ P : V →L[ℝ] V, FiniteDimensional ℝ P.range ∧ ‖P‖ ≤ 1 ∧
      ContDiff ℝ ∞ (fun t => P (U t)) ∧
      (∀ t, HasDerivAt (fun τ => P (U τ)) (P (deriv U t)) t) ∧
      tsupport (fun t => P (U t)) ⊆ tsupport U ∧
      (∀ t ∈ J, ‖P (U t) - U t‖ < ε ∧
        ‖P (deriv U t) - deriv U t‖ < ε) := by
  have hdU := hU.continuous_deriv (by simp)
  obtain ⟨P, hP, hnorm, herr⟩ := compact_finiteRank_approximation
    ((hJ.image hU.continuous).union (hJ.image hdU)) hε
  refine ⟨P, hP, hnorm, P.contDiff.comp hU, ?_, ?_, ?_⟩
  · intro t
    exact P.hasFDerivAt.comp_hasDerivAt t
      ((hU.differentiable (by simp)) t).hasDerivAt
  · exact tsupport_comp_subset P.map_zero U
  · intro t ht
    exact ⟨herr _ (Or.inl (mem_image_of_mem U ht)),
      herr _ (Or.inr (mem_image_of_mem (deriv U) ht))⟩

/-- Smooth paths admit finite tensor approximations, with simultaneous
uniform approximation of the V-valued derivative on compact time sets.
Every scalar coefficient has time support contained in the original path's
support, so compact-time localization survives the finite-rank step. -/
theorem smoothPath_finiteTensor_approximation
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {U : ℝ → V} (hU : ContDiff ℝ ∞ U)
    {J : Set ℝ} (hJ : IsCompact J) {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (v : Fin N → V) (η : Fin N → ℝ → ℝ),
      (∀ i, ContDiff ℝ ∞ (η i) ∧ tsupport (η i) ⊆ tsupport U) ∧
      (∀ t, HasDerivAt (fun τ => ∑ i, η i τ • v i)
        (∑ i, deriv (η i) t • v i) t) ∧
      (∀ t ∈ J, ‖(∑ i, η i t • v i) - U t‖ < ε ∧
        ‖(∑ i, deriv (η i) t • v i) - deriv U t‖ < ε) := by
  obtain ⟨P, hP, _, _, hder, _, herr⟩ :=
    smoothPath_finiteRank_approximation hU hJ hε
  let : FiniteDimensional ℝ P.range := hP
  let b := stdOrthonormalBasis ℝ P.range
  let v := fun i => (b i : V)
  let η := fun i t => innerSL ℝ (v i) (P (U t))
  have hη : ∀ i, ContDiff ℝ ∞ (η i) := fun i =>
    (innerSL ℝ (v i)).contDiff.comp (P.contDiff.comp hU)
  have hsum : ∀ x : V, ∑ i, innerSL ℝ (v i) (P x) • v i = P x := by
    intro x
    have h := congrArg (fun z : P.range => (z : V))
      (b.sum_repr' (⟨P x, x, rfl⟩ : P.range))
    simpa [v, innerSL_apply_apply] using h
  have hpath : (fun t => ∑ i, η i t • v i) = fun t => P (U t) :=
    funext fun t => hsum (U t)
  have hdsum : ∀ t, HasDerivAt (fun τ => ∑ i, η i τ • v i)
      (∑ i, deriv (η i) t • v i) t := by
    intro t
    exact HasDerivAt.fun_sum fun i _ =>
      (((hη i).differentiable (by simp)) t).hasDerivAt.smul_const (v i)
  refine ⟨Module.finrank ℝ P.range, v, η, ?_, hdsum, ?_⟩
  · intro i
    refine ⟨hη i, ?_⟩
    exact (tsupport_comp_subset (innerSL ℝ (v i)).map_zero _).trans
      (tsupport_comp_subset P.map_zero U)
  · intro t ht
    have heq : (∑ i, deriv (η i) t • v i) = P (deriv U t) := by
      have h := hdsum t
      rw [hpath] at h
      exact h.unique (hder t)
    rw [show (∑ i, η i t • v i) = P (U t) from congrFun hpath t, heq]
    exact herr t ht

private theorem uniform_error_L2_tendsto
    {E : Type*} [NormedAddCommGroup E] {f : ℕ → ℝ → E}
    (hf : ∀ n, Continuous (f n)) {a b C : ℝ} (hC : 0 ≤ C)
    (herr : ∀ n t, t ∈ Ioo a b → ‖f n t‖ ≤ C * (1 / ((n : ℝ) + 1))) :
    Filter.Tendsto (fun n => ∫ t in Ioo a b, ‖f n t‖ ^ 2)
      Filter.atTop (nhds (0 : ℝ)) := by
  have hδ : ∀ n : ℕ, 0 ≤ 1 / ((n : ℝ) + 1) := fun n => by positivity
  have hδ₁ : ∀ n : ℕ, 1 / ((n : ℝ) + 1) ≤ 1 := fun n => by
    rw [div_le_one (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hlim : Filter.Tendsto (fun n : ℕ => (C * (1 / ((n : ℝ) + 1))) ^ 2)
      Filter.atTop (nhds (0 : ℝ)) := by
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul C).pow 2
  have hsq : ∀ n t, t ∈ Ioo a b →
      ‖f n t‖ ^ 2 ≤ (C * (1 / ((n : ℝ) + 1))) ^ 2 := by
    intro n t ht
    gcongr
    exact herr n t ht
  have h := tendsto_integral_of_dominated_convergence
    (μ := volume.restrict (Ioo a b)) (F := fun n t => ‖f n t‖ ^ 2)
    (f := fun _ => (0 : ℝ)) (fun _ => C ^ 2)
    (fun n => ((hf n).norm.pow 2).aestronglyMeasurable) (integrable_const _) ?_ ?_
  · simpa using h
  · intro n
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    calc
      _ ≤ (C * (1 / ((n : ℝ) + 1))) ^ 2 := hsq n t ht
      _ ≤ C ^ 2 := by
        gcongr
        exact mul_le_of_le_one_right hC (hδ₁ n)
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact squeeze_zero (fun n => sq_nonneg _) (fun n => hsq n t ht) hlim

/-- Finite tensor approximation of a smooth V path in L²(V) together with
its derivative in L²(H), for any continuous inclusion into H. The coefficients
remain smooth and retain the original time support. This supplies the spatial
approximation step after compact-time regularization of a public test. -/
theorem smoothPath_finiteTensor_L2_approximation
    {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (A : V →L[ℝ] H) {U : ℝ → V} (hU : ContDiff ℝ ∞ U) (a b : ℝ) :
    ∃ (N : ℕ → ℕ) (v : (n : ℕ) → Fin (N n) → V)
      (η : (n : ℕ) → Fin (N n) → ℝ → ℝ),
      (∀ n i, ContDiff ℝ ∞ (η n i) ∧ tsupport (η n i) ⊆ tsupport U) ∧
      (∀ n t, HasDerivAt (fun τ => ∑ i, η n i τ • v n i)
        (∑ i, deriv (η n i) t • v n i) t) ∧
      Filter.Tendsto (fun n =>
        (∫ t in Ioo a b, ‖(∑ i, η n i t • v n i) - U t‖ ^ 2) +
        ∫ t in Ioo a b,
          ‖A (∑ i, deriv (η n i) t • v n i) - A (deriv U t)‖ ^ 2)
        Filter.atTop (nhds (0 : ℝ)) := by
  have hpos : ∀ n : ℕ, 0 < 1 / ((n : ℝ) + 1) := fun n => by positivity
  choose N v η hη hder herr using fun n =>
    smoothPath_finiteTensor_approximation hU (isCompact_Icc (a := a) (b := b)) (hpos n)
  refine ⟨N, v, η, hη, hder, ?_⟩
  have hc : ∀ n i, Continuous (η n i) := fun n i => (hη n i).1.continuous
  have hdc : ∀ n i, Continuous (deriv (η n i)) := fun n i =>
    (hη n i).1.continuous_deriv (by simp)
  have hU' := hU.continuous_deriv (by simp)
  have h₁ : Filter.Tendsto (fun n =>
      ∫ t in Ioo a b, ‖(∑ i, η n i t • v n i) - U t‖ ^ 2)
      Filter.atTop (nhds (0 : ℝ)) := by
    apply uniform_error_L2_tendsto (C := 1) (fun n => by fun_prop) zero_le_one
    intro n t ht
    simpa only [one_mul] using (herr n t (Ioo_subset_Icc_self ht)).1.le
  have h₂ : Filter.Tendsto (fun n => ∫ t in Ioo a b,
      ‖A (∑ i, deriv (η n i) t • v n i) - A (deriv U t)‖ ^ 2)
      Filter.atTop (nhds (0 : ℝ)) := by
    apply uniform_error_L2_tendsto (C := ‖A‖) (fun n => by fun_prop) (norm_nonneg _)
    intro n t ht
    rw [← map_sub]
    exact (A.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (herr n t (Ioo_subset_Icc_self ht)).2.le (norm_nonneg _))
  simpa only [add_zero] using h₁.add h₂

/-- Compact-time smooth paths have compact-time finite tensor approximants
converging on the whole real time axis in L²(V) and in the H-valued derivative
norm. No spatial smoothness or interior density assumption is used. -/
theorem compactSmoothPath_finiteTensor_approximation
    {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (A : V →L[ℝ] H) {U : ℝ → V} (hU : ContDiff ℝ ∞ U)
    (hcompact : HasCompactSupport U) {a b : ℝ} (hsupp : tsupport U ⊆ Ioo a b) :
    ∃ (N : ℕ → ℕ) (v : (n : ℕ) → Fin (N n) → V)
      (η : (n : ℕ) → Fin (N n) → ℝ → ℝ),
      (∀ n i, ContDiff ℝ ∞ (η n i) ∧ HasCompactSupport (η n i) ∧
        tsupport (η n i) ⊆ tsupport U) ∧
      (∀ n t, HasDerivAt (fun τ => ∑ i, η n i τ • v n i)
        (∑ i, deriv (η n i) t • v n i) t) ∧
      Filter.Tendsto (fun n =>
        (∫ t, ‖(∑ i, η n i t • v n i) - U t‖ ^ 2) +
        ∫ t, ‖A (∑ i, deriv (η n i) t • v n i) - A (deriv U t)‖ ^ 2)
        Filter.atTop (nhds (0 : ℝ)) := by
  obtain ⟨N, v, η, hη, hder, hlim⟩ :=
    smoothPath_finiteTensor_L2_approximation A hU a b
  refine ⟨N, v, η, ?_, hder, ?_⟩
  · intro n i
    exact ⟨(hη n i).1, hcompact.mono' ((subset_tsupport _).trans (hη n i).2),
      (hη n i).2⟩
  · have hout : ∀ t, t ∉ Ioo a b → U t = 0 ∧ deriv U t = 0 ∧
        ∀ n i, η n i t = 0 ∧ deriv (η n i) t = 0 := by
      intro t ht
      have htU : t ∉ tsupport U := fun h => ht (hsupp h)
      refine ⟨image_eq_zero_of_notMem_tsupport htU, deriv_of_notMem_tsupport htU, ?_⟩
      intro n i
      have htη : t ∉ tsupport (η n i) := fun h => htU ((hη n i).2 h)
      exact ⟨image_eq_zero_of_notMem_tsupport htη, deriv_of_notMem_tsupport htη⟩
    have heq : ∀ n,
        (∫ t in Ioo a b, ‖(∑ i, η n i t • v n i) - U t‖ ^ 2) +
          (∫ t in Ioo a b,
            ‖A (∑ i, deriv (η n i) t • v n i) - A (deriv U t)‖ ^ 2) =
        (∫ t, ‖(∑ i, η n i t • v n i) - U t‖ ^ 2) +
          ∫ t, ‖A (∑ i, deriv (η n i) t • v n i) - A (deriv U t)‖ ^ 2 := by
      intro n
      congr 1
      · apply setIntegral_eq_integral_of_forall_compl_eq_zero
        intro t ht
        simp [(hout t ht).1, fun i => ((hout t ht).2.2 n i).1]
      · apply setIntegral_eq_integral_of_forall_compl_eq_zero
        intro t ht
        simp [(hout t ht).2.1, fun i => ((hout t ht).2.2 n i).2]
    simpa only [heq] using hlim

/-- A compact time cutoff turns an eventually local H-derivative identity
into a global one. The derivative here is in H, not merely in the dual of V. -/
theorem smoothPath_localized_derivative
    {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (A : V →L[ℝ] H) {a b : ℝ} (hab : a < b)
    (U : ℕ → ℝ → V) (K : ℕ → ℝ → H)
    (hU : ∀ n, ContDiff ℝ ∞ (U n))
    (hder : ∀ c e : ℝ, a < c → e < b →
      ∀ᶠ n : ℕ in Filter.atTop, ∀ t ∈ Icc c e,
        HasDerivAt (fun τ => A (U n τ)) (K n t) t)
    (χ : ℝ → ℝ) (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (hχs : tsupport χ ⊆ Ioo a b) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ t,
      HasDerivAt (fun τ => A (χ τ • U n τ))
        (χ t • K n t + deriv χ t • A (U n t)) t := by
  have hbox : ∃ c e : ℝ, a < c ∧ e < b ∧ tsupport χ ⊆ Icc c e := by
    rcases (tsupport χ).eq_empty_or_nonempty with he | hn
    · exact ⟨(a+b)/2, (a+b)/2, by linarith, by linarith, by simp [he]⟩
    · obtain ⟨c, hc, hmin⟩ := hχc.exists_isMinOn hn continuous_id.continuousOn
      obtain ⟨e, he, hmax⟩ := hχc.exists_isMaxOn hn continuous_id.continuousOn
      exact ⟨c, e, (hχs hc).1, (hχs he).2, fun t ht => ⟨hmin ht, hmax ht⟩⟩
  obtain ⟨c, e, hac, heb, hbox⟩ := hbox
  filter_upwards [hder c e hac heb] with n hn
  intro t
  by_cases ht : t ∈ tsupport χ
  · simpa only [map_smul, Pi.smul_def] using
      ((hχ.differentiable (by simp)).differentiableAt.hasDerivAt.fun_smul (hn t (hbox ht)))
  · have hz := image_eq_zero_of_notMem_tsupport ht
    have hdz := deriv_of_notMem_tsupport ht
    have h := (hχ.differentiable (by simp)).differentiableAt.hasDerivAt.fun_smul
      ((A.hasFDerivAt).comp_hasDerivAt t
        ((hU n).differentiable (by simp)).differentiableAt.hasDerivAt)
    simpa only [map_smul, Pi.smul_def, Function.comp_def, hz, hdz, zero_smul, add_zero] using h

/-- Localization by a fixed cutoff preserves simultaneous L²(V)/L²(H)
convergence when it fixes the target path and derivative and kills the extra
product-rule term. This is a norm estimate, independent of any equation. -/
theorem localizedPath_L2_convergence
    {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (A : V →L[ℝ] H) (μ : Measure ℝ)
    (U : ℕ → ℝ → V) (K : ℕ → ℝ → H) (v : ℝ → V) (k : ℝ → H)
    (hU : ∀ n, MemLp (U n) 2 μ) (hK : ∀ n, MemLp (K n) 2 μ)
    (hv : MemLp v 2 μ) (hk : MemLp k 2 μ)
    (χ : ℝ → ℝ) (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (hχb : ∀ t, ‖χ t‖ ≤ 1)
    (hfix : ∀ᵐ t ∂μ, χ t • v t = v t ∧ χ t • k t = k t ∧
      deriv χ t • v t = 0)
    (hlim : Filter.Tendsto (fun n => (∫ t, ‖U n t - v t‖ ^ 2 ∂μ) +
      ∫ t, ‖K n t - k t‖ ^ 2 ∂μ) Filter.atTop (nhds (0 : ℝ))) :
    Filter.Tendsto (fun n => (∫ t, ‖χ t • U n t - v t‖ ^ 2 ∂μ) +
      ∫ t, ‖χ t • K n t + deriv χ t • A (U n t) - k t‖ ^ 2 ∂μ)
      Filter.atTop (nhds (0 : ℝ)) := by
  obtain ⟨B, hB⟩ := (hχ.continuous_deriv (by simp)).bounded_above_of_compact_support hχc.deriv
  have hB0 : 0 ≤ B := (norm_nonneg (deriv χ 0)).trans (hB 0)
  let C := 3 + 2 * (B * ‖A‖) ^ 2
  have hsqU (n) : Integrable (fun t => ‖U n t - v t‖ ^ 2) μ := (memLp_two_iff_integrable_sq_norm
    ((hU n).sub hv).aestronglyMeasurable).mp ((hU n).sub hv)
  have hsqK (n) : Integrable (fun t => ‖K n t - k t‖ ^ 2) μ := (memLp_two_iff_integrable_sq_norm
    ((hK n).sub hk).aestronglyMeasurable).mp ((hK n).sub hk)
  have hmeasU (n) : AEStronglyMeasurable (fun t => ‖χ t • U n t - v t‖ ^ 2) μ :=
    ((hχ.continuous.aestronglyMeasurable.smul (hU n).aestronglyMeasurable).sub
      hv.aestronglyMeasurable).norm.pow 2
  have hmeasK (n) : AEStronglyMeasurable
      (fun t => ‖χ t • K n t + deriv χ t • A (U n t) - k t‖ ^ 2) μ :=
    (((hχ.continuous.aestronglyMeasurable.smul (hK n).aestronglyMeasurable).add
      ((hχ.continuous_deriv (by simp)).aestronglyMeasurable.smul
        (A.continuous.comp_aestronglyMeasurable (hU n).aestronglyMeasurable))).sub
      hk.aestronglyMeasurable).norm.pow 2
  have hbound (n) : ∀ᵐ t ∂μ,
      ‖χ t • U n t - v t‖ ^ 2 +
        ‖χ t • K n t + deriv χ t • A (U n t) - k t‖ ^ 2 ≤
      C * (‖U n t - v t‖ ^ 2 + ‖K n t - k t‖ ^ 2) := by
    filter_upwards [hfix] with t ht
    have h₁ : ‖χ t • U n t - v t‖ ≤ ‖U n t - v t‖ := by
      calc
        _ = ‖χ t • (U n t - v t)‖ := by rw [smul_sub, ht.1]
        _ = ‖χ t‖ * ‖U n t - v t‖ := norm_smul _ _
        _ ≤ _ := mul_le_of_le_one_left (norm_nonneg _) (hχb t)
    have he : χ t • K n t + deriv χ t • A (U n t) - k t =
        χ t • (K n t - k t) + deriv χ t • A (U n t - v t) := by
      rw [map_sub, smul_sub, smul_sub, ht.2.1, ← A.map_smul (deriv χ t) (v t), ht.2.2, map_zero]
      abel
    have h₂ : ‖χ t • K n t + deriv χ t • A (U n t) - k t‖ ≤
        ‖K n t - k t‖ + (B * ‖A‖) * ‖U n t - v t‖ := by
      rw [he]
      calc
        _ ≤ ‖χ t • (K n t - k t)‖ + ‖deriv χ t • A (U n t - v t)‖ := norm_add_le _ _
        _ = ‖χ t‖ * ‖K n t - k t‖ + ‖deriv χ t‖ * ‖A (U n t - v t)‖ := by
          rw [norm_smul, norm_smul]
        _ ≤ ‖K n t - k t‖ + B * (‖A‖ * ‖U n t - v t‖) := by
          gcongr
          · exact mul_le_of_le_one_left (norm_nonneg _) (hχb t)
          · exact hB t
          · exact A.le_opNorm _
        _ = _ := by ring
    have hs₁ := pow_le_pow_left₀ (norm_nonneg _) h₁ 2
    have hs₂ := pow_le_pow_left₀ (norm_nonneg _) h₂ 2
    dsimp [C]
    nlinarith [sq_nonneg (‖K n t - k t‖ - (B * ‖A‖) * ‖U n t - v t‖),
      sq_nonneg ‖U n t - v t‖, sq_nonneg ‖K n t - k t‖,
      mul_nonneg (sq_nonneg (B * ‖A‖)) (sq_nonneg ‖K n t - k t‖)]
  have hiU (n) : Integrable (fun t => ‖χ t • U n t - v t‖ ^ 2) μ := by
    apply (((hsqU n).add (hsqK n)).const_mul C).mono' (hmeasU n)
    filter_upwards [hbound n] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact (le_add_of_nonneg_right (sq_nonneg _)).trans ht
  have hiK (n) : Integrable
      (fun t => ‖χ t • K n t + deriv χ t • A (U n t) - k t‖ ^ 2) μ := by
    apply (((hsqU n).add (hsqK n)).const_mul C).mono' (hmeasK n)
    filter_upwards [hbound n] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact (le_add_of_nonneg_left (sq_nonneg _)).trans ht
  apply squeeze_zero (fun n => add_nonneg (integral_nonneg (fun _ => sq_nonneg _))
    (integral_nonneg (fun _ => sq_nonneg _)))
    (fun n => ?_) (by simpa using hlim.const_mul C)
  rw [← integral_add (hiU n) (hiK n), ← integral_add (hsqU n) (hsqK n),
    ← integral_const_mul]
  exact integral_mono_ae ((hiU n).add (hiK n))
    (((hsqU n).add (hsqK n)).const_mul C) (hbound n)

private theorem integral_sq_sub_triangle
    {E : Type*} [NormedAddCommGroup E] {f g h : ℝ → E}
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) (hh : MemLp h 2 volume) :
    (∫ t, ‖f t - h t‖ ^ 2) ≤
      2 * ((∫ t, ‖f t - g t‖ ^ 2) + ∫ t, ‖g t - h t‖ ^ 2) := by
  have hi {u w : ℝ → E} (hu : MemLp u 2 volume) (hw : MemLp w 2 volume) :
      Integrable (fun t => ‖u t - w t‖ ^ 2) :=
    (memLp_two_iff_integrable_sq_norm (hu.sub hw).aestronglyMeasurable).mp (hu.sub hw)
  rw [← integral_add (hi hf hg) (hi hg hh), ← integral_const_mul]
  apply integral_mono (hi hf hh) (((hi hf hg).add (hi hg hh)).const_mul 2)
  intro t
  have hn : ‖f t - h t‖ ≤ ‖f t - g t‖ + ‖g t - h t‖ := by
    simpa only [sub_add_sub_cancel] using norm_add_le (f t - g t) (g t - h t)
  have hp := pow_le_pow_left₀ (norm_nonneg _) hn 2
  dsimp only [Pi.add_apply]
  nlinarith [sq_nonneg (‖f t - g t‖ - ‖g t - h t‖)]

/-- Diagonal selection preserves simultaneous L² convergence in two spaces.
The second space can be the pivot space of actual time derivatives. -/
theorem simultaneous_L2_diagonal
    {V H : Type*} [NormedAddCommGroup V] [NormedAddCommGroup H]
    (U : ℕ → ℝ → V) (K : ℕ → ℝ → H)
    (P : ℕ → ℕ → ℝ → V) (Q : ℕ → ℕ → ℝ → H)
    (v : ℝ → V) (k : ℝ → H)
    (hU : ∀ n, MemLp (U n) 2 volume) (hK : ∀ n, MemLp (K n) 2 volume)
    (hP : ∀ n m, MemLp (P n m) 2 volume) (hQ : ∀ n m, MemLp (Q n m) 2 volume)
    (hv : MemLp v 2 volume) (hk : MemLp k 2 volume)
    (hlim : Filter.Tendsto (fun n => (∫ t, ‖U n t - v t‖ ^ 2) +
      ∫ t, ‖K n t - k t‖ ^ 2) Filter.atTop (nhds (0 : ℝ)))
    (happrox : ∀ n, Filter.Tendsto (fun m => (∫ t, ‖P n m t - U n t‖ ^ 2) +
      ∫ t, ‖Q n m t - K n t‖ ^ 2) Filter.atTop (nhds (0 : ℝ))) :
    ∃ j : ℕ → ℕ, Filter.Tendsto (fun n => (∫ t, ‖P n (j n) t - v t‖ ^ 2) +
      ∫ t, ‖Q n (j n) t - k t‖ ^ 2) Filter.atTop (nhds (0 : ℝ)) := by
  have hex (n : ℕ) : ∃ m, (∫ t, ‖P n m t - U n t‖ ^ 2) +
      (∫ t, ‖Q n m t - K n t‖ ^ 2) < 1 / ((n : ℝ) + 1) :=
    ((happrox n).eventually (gt_mem_nhds (by positivity))).exists
  choose j hj using hex
  refine ⟨j, squeeze_zero (fun n => add_nonneg
    (integral_nonneg (fun _ => sq_nonneg _)) (integral_nonneg (fun _ => sq_nonneg _)))
    (fun n => ?_) (show Filter.Tendsto (fun n : ℕ =>
      2 * (1 / ((n : ℝ) + 1) + ((∫ t, ‖U n t - v t‖ ^ 2) +
        ∫ t, ‖K n t - k t‖ ^ 2))) Filter.atTop (nhds (0 : ℝ)) from ?_)⟩
  · have h₁ := integral_sq_sub_triangle (hP n (j n)) (hU n) hv
    have h₂ := integral_sq_sub_triangle (hQ n (j n)) (hK n) hk
    linarith [hj n]
  · simpa using (tendsto_one_div_add_atTop_nhds_zero_nat.add hlim).const_mul 2

/-- A diagonal finite-tensor sequence approximates the limit of compact-time
smooth paths, in L²(V) and in the actual H-valued derivative norm. -/
theorem compactSmoothSequence_finiteTensor_approximation
    {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (A : V →L[ℝ] H) (U : ℕ → ℝ → V) {a b : ℝ}
    (hU : ∀ n, ContDiff ℝ ∞ (U n) ∧ HasCompactSupport (U n) ∧
      tsupport (U n) ⊆ Ioo a b)
    (v : ℝ → V) (k : ℝ → H) (hv : MemLp v 2 volume) (hk : MemLp k 2 volume)
    (hlim : Filter.Tendsto (fun n => (∫ t, ‖U n t - v t‖ ^ 2) +
      ∫ t, ‖A (deriv (U n) t) - k t‖ ^ 2) Filter.atTop (nhds (0 : ℝ))) :
    ∃ (N : ℕ → ℕ) (w : (n : ℕ) → Fin (N n) → V)
      (η : (n : ℕ) → Fin (N n) → ℝ → ℝ),
      (∀ n i, ContDiff ℝ ∞ (η n i) ∧ HasCompactSupport (η n i) ∧
        tsupport (η n i) ⊆ Ioo a b) ∧
      (∀ n t, HasDerivAt (fun τ => ∑ i, η n i τ • w n i)
        (∑ i, deriv (η n i) t • w n i) t) ∧
      Filter.Tendsto (fun n => (∫ t, ‖(∑ i, η n i t • w n i) - v t‖ ^ 2) +
        ∫ t, ‖A (∑ i, deriv (η n i) t • w n i) - k t‖ ^ 2)
        Filter.atTop (nhds (0 : ℝ)) := by
  classical
  choose N w η hη hdη happrox using fun n =>
    compactSmoothPath_finiteTensor_approximation A (hU n).1 (hU n).2.1 (hU n).2.2
  have hmem {l : ℕ} (z : Fin l → V) (ρ : Fin l → ℝ → ℝ)
      (hc : ∀ i, Continuous (ρ i)) (hs : ∀ i, HasCompactSupport (ρ i)) :
      MemLp (fun t => ∑ i, ρ i t • z i) 2 volume := by
    apply memLp_finsetSum
    intro i _
    exact ((hc i).smul continuous_const).memLp_of_hasCompactSupport
      ((hs i).comp_left (g := fun r : ℝ => r • z i) (zero_smul ℝ _))
  have hP (n m) : MemLp (fun t => ∑ i, η n m i t • w n m i) 2 volume :=
    hmem (w n m) (η n m) (fun i => (hη n m i).1.continuous)
      (fun i => (hη n m i).2.1)
  have hQ (n m) : MemLp (fun t => A (∑ i, deriv (η n m i) t • w n m i)) 2 volume :=
    A.comp_memLp' (hmem (w n m) (fun i => deriv (η n m i))
      (fun i => (hη n m i).1.continuous_deriv (by simp))
      (fun i => (hη n m i).2.1.deriv))
  obtain ⟨j, hj⟩ := simultaneous_L2_diagonal U (fun n t => A (deriv (U n) t))
    (fun n m t => ∑ i, η n m i t • w n m i)
    (fun n m t => A (∑ i, deriv (η n m i) t • w n m i)) v k
    (fun n => (hU n).1.continuous.memLp_of_hasCompactSupport (hU n).2.1)
    (fun n => A.comp_memLp' (((hU n).1.continuous_deriv (by simp)).memLp_of_hasCompactSupport
      (hU n).2.1.deriv)) hP hQ hv hk hlim happrox
  exact ⟨fun n => N n (j n), fun n => w n (j n), fun n => η n (j n),
    fun n i => ⟨(hη n (j n) i).1, (hη n (j n) i).2.1,
      (hη n (j n) i).2.2.trans (hU n).2.2⟩,
    fun n => hdη n (j n), hj⟩

end MathLeanDirichletHeatKernelBounds.Internal.Variational
