/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.Mollification
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.EnergyTensorOperator

/-! Time regularization of an interior Hilbert path tested by an energy dual.
The original path need not take values in the zero-exterior energy space. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Filter Set Function
open scoped ContDiff ENNReal

private theorem pivotTensor_reflected_mollifier_test (ε : ℝ) (hε : 0 < ε) (t : ℝ) (J : Set ℝ)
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

private theorem pivotTensor_integral_eq_setIntegral_of_scalar_support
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


/-- An actual tensor equation for an H-valued interior path gives the pivot
identity of its literal zero-extended time average. The reflected kernel is
constructed as an admissible compact time test. Its radius neighborhood must
lie inside the original time set; no identity across extension jumps is used. -/
theorem pivotTensor_timeMollify_identity
    {V H E : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : HilbertTriple V H) (Q : V →L[ℝ] E)
    (I : Set ℝ) (hI : MeasurableSet I)
    (U : Lp H 2 (volume.restrict I))
    (F : EnergyIntersection Q I →L[ℝ] ℝ)
    (heq : ∀ (η : ℝ → ℝ) (hη : ContDiff ℝ ∞ η)
      (hc : HasCompactSupport η), tsupport η ⊆ I → ∀ v : V,
      -(∫ τ in I, deriv η τ * T.pivot (U τ) v) =
        F (EnergyIntersection.smoothTensor Q I η hη.continuous hc v))
    (ε : ℝ) (hε : 0 < ε) (t : ℝ)
    (ht : ∀ z : ℝ, ‖z‖ ≤ ε → t - z ∈ I) :
    let η := fun τ : ℝ => timeMollifier ε hε (t - τ)
    ∃ (hη : ContDiff ℝ ∞ η) (hc : HasCompactSupport η),
      tsupport η ⊆ I ∧
      HasDerivAt (timeMollify ε hε (I.indicator (U : ℝ → H)))
        (timeMollifyKernelDerivative ε hε (I.indicator (U : ℝ → H)) t) t ∧
      ∀ v : V,
        T.pivot (timeMollifyKernelDerivative ε hε (I.indicator (U : ℝ → H)) t) v =
          F (EnergyIntersection.smoothTensor Q I η hη.continuous hc v) := by
  let : CompleteSpace H := T.completeH
  let η : ℝ → ℝ := fun τ => timeMollifier ε hε (t - τ)
  obtain ⟨hη, hc, hsupp, hder⟩ := pivotTensor_reflected_mollifier_test ε hε t I ht
  let u₀ : ℝ → H := I.indicator (U : ℝ → H)
  have hu₀ : MemLp u₀ 2 volume :=
    (memLp_indicator_iff_restrict hI.nullMeasurableSet).2 (Lp.memLp U)
  have hderiv : HasDerivAt (timeMollify ε hε u₀)
      (timeMollifyKernelDerivative ε hε u₀ t) t :=
    timeMollify_hasDerivAt ε hε u₀ (hu₀.locallyIntegrable (by norm_num)) t
  refine ⟨hη, hc, hsupp, hderiv, ?_⟩
  intro v
  let L : H →L[ℝ] ℝ := (ContinuousLinearMap.apply ℝ ℝ v).comp T.pivotCLM
  have hmap : timeMollifyKernelDerivative ε hε (fun τ => L (u₀ τ)) t =
      L (timeMollifyKernelDerivative ε hε u₀ t) := by
    have hρ : Continuous (deriv (timeMollifier ε hε)) :=
      (contDiff_infty_iff_deriv.mp (timeMollifier_smooth ε hε)).2.continuous
    have hi : Integrable
        (fun x => deriv (timeMollifier ε hε) x • u₀ (t - x)) volume :=
      (timeMollifier_compact ε hε).deriv.convolutionExists_left
        (ContinuousLinearMap.lsmul ℝ ℝ) hρ
        (hu₀.locallyIntegrable (by norm_num)) t
    change (∫ x, deriv (timeMollifier ε hε) x • L (u₀ (t - x))) =
      L (∫ x, deriv (timeMollifier ε hε) x • u₀ (t - x))
    simp_rw [← L.map_smul]
    exact L.integral_comp_comm hi
  change L (timeMollifyKernelDerivative ε hε u₀ t) = _
  rw [← hmap, timeMollifyKernelDerivative, convolution_lsmul_swap]
  simp only [smul_eq_mul]
  have hsupport : support (fun x => deriv (timeMollifier ε hε) (t - x)) ⊆ I := by
    intro x hx
    have hx' : deriv η x ≠ 0 := by
      intro hz
      apply hx
      rw [hder x] at hz
      exact neg_eq_zero.mp hz
    exact (support_deriv_subset.trans hsupp) hx'
  rw [pivotTensor_integral_eq_setIntegral_of_scalar_support I hI _ _ hsupport]
  have hleft : (∫ x in I, deriv (timeMollifier ε hε) (t - x) * L (u₀ x)) =
      -(∫ x in I, deriv η x * T.pivot (U x) v) := by
    rw [← integral_neg]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem hI] with x hx
    simp only [u₀, indicator_of_mem hx, L, ContinuousLinearMap.comp_apply,
      HilbertTriple.pivotCLM_apply, ContinuousLinearMap.apply_apply, η, hder x]
    ring
  rw [hleft]
  exact heq η hη hc hsupp v

/-- The same regularized equation holds as an equality of continuous dual
functionals. The right side is constructed by composing the original source
functional with the actual bounded tensor operator. -/
theorem pivotTensor_timeMollify_dual_identity
    {V H E : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : HilbertTriple V H) (Q : V →L[ℝ] E)
    (I : Set ℝ) (hI : MeasurableSet I)
    (U : Lp H 2 (volume.restrict I))
    (F : EnergyIntersection Q I →L[ℝ] ℝ)
    (heq : ∀ (η : ℝ → ℝ) (hη : ContDiff ℝ ∞ η)
      (hc : HasCompactSupport η), tsupport η ⊆ I → ∀ v : V,
      -(∫ τ in I, deriv η τ * T.pivot (U τ) v) =
        F (EnergyIntersection.smoothTensor Q I η hη.continuous hc v))
    (ε : ℝ) (hε : 0 < ε) (t : ℝ)
    (ht : ∀ z : ℝ, ‖z‖ ≤ ε → t - z ∈ I) :
    let η := fun τ : ℝ => timeMollifier ε hε (t - τ)
    ∃ (hη : ContDiff ℝ ∞ η) (hc : HasCompactSupport η),
      tsupport η ⊆ I ∧
      HasDerivAt (timeMollify ε hε (I.indicator (U : ℝ → H)))
        (timeMollifyKernelDerivative ε hε (I.indicator (U : ℝ → H)) t) t ∧
      T.pivot (timeMollifyKernelDerivative ε hε (I.indicator (U : ℝ → H)) t) =
        F.comp (EnergyIntersection.smoothTensorCLM Q I η hη.continuous hc) := by
  obtain ⟨hη, hc, hsupp, hder, hpair⟩ :=
    pivotTensor_timeMollify_identity T Q I hI U F heq ε hε t ht
  refine ⟨hη, hc, hsupp, hder, ?_⟩
  ext v
  simpa only [ContinuousLinearMap.comp_apply, EnergyIntersection.smoothTensorCLM_apply]
    using hpair v

end MathLeanDirichletHeatKernelBounds.Internal.Variational
