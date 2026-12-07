/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.PivotMollification
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.PositivePartPotential

/-! Pointwise pivot inequalities under actual nonnegative reflected tests. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Filter Set Function
open scoped ContDiff ENNReal InnerProductSpace

private theorem pivotOrder_reflected_mollifier_test (ε : ℝ) (hε : 0 < ε) (t : ℝ)
    (J : Set ℝ) (ht : ∀ s : ℝ, ‖s‖ ≤ ε → t - s ∈ J) :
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

private theorem pivotOrder_integral_eq_setIntegral_of_scalar_support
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

/-- A nonnegative weak tensor inequality transfers to the actual derivative of
the zero-extended time average. The reflected mollifier is an admissible
nonnegative compactly supported test whenever its full radius neighborhood is
inside `I`. -/
theorem pivotTensor_timeMollify_le
    {V E X : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace X]
    (μ : Measure X) (T : HilbertTriple V (Lp ℝ 2 μ)) (Q : V →L[ℝ] E)
    (I : Set ℝ) (hI : MeasurableSet I)
    (U : Lp (Lp ℝ 2 μ) 2 (volume.restrict I))
    (F : EnergyIntersection Q I →L[ℝ] ℝ)
    (hweak : ∀ (η : ℝ → ℝ) (hη : ContDiff ℝ ∞ η)
      (hc : HasCompactSupport η), tsupport η ⊆ I → (∀ x : ℝ, 0 ≤ η x) →
      ∀ v : V, (∀ᵐ x ∂μ, 0 ≤ (T.inclusion v : X → ℝ) x) →
      -(∫ τ in I, deriv η τ * T.pivot (U τ) v) ≤
        F (EnergyIntersection.smoothTensor Q I η hη.continuous hc v))
    (ε : ℝ) (hε : 0 < ε) (t : ℝ)
    (ht : ∀ z : ℝ, ‖z‖ ≤ ε → t - z ∈ I) :
    let η := fun τ : ℝ => timeMollifier ε hε (t - τ)
    ∃ (hη : ContDiff ℝ ∞ η) (hc : HasCompactSupport η),
      tsupport η ⊆ I ∧
      HasDerivAt (timeMollify ε hε (I.indicator (U : ℝ → Lp ℝ 2 μ)))
        (timeMollifyKernelDerivative ε hε (I.indicator (U : ℝ → Lp ℝ 2 μ)) t) t ∧
      ∀ v : V, (∀ᵐ x ∂μ, 0 ≤ (T.inclusion v : X → ℝ) x) →
        T.pivot (timeMollifyKernelDerivative ε hε
          (I.indicator (U : ℝ → Lp ℝ 2 μ)) t) v ≤
          F (EnergyIntersection.smoothTensor Q I η hη.continuous hc v) := by
  let : CompleteSpace (Lp ℝ 2 μ) := T.completeH
  let η : ℝ → ℝ := fun τ => timeMollifier ε hε (t - τ)
  obtain ⟨hη, hc, hsupp, hder⟩ := pivotOrder_reflected_mollifier_test ε hε t I ht
  let u₀ : ℝ → Lp ℝ 2 μ := I.indicator (U : ℝ → Lp ℝ 2 μ)
  have hu₀ : MemLp u₀ 2 volume :=
    (memLp_indicator_iff_restrict hI.nullMeasurableSet).2 (Lp.memLp U)
  have hderiv : HasDerivAt (timeMollify ε hε u₀)
      (timeMollifyKernelDerivative ε hε u₀ t) t :=
    timeMollify_hasDerivAt ε hε u₀ (hu₀.locallyIntegrable (by norm_num)) t
  refine ⟨hη, hc, hsupp, hderiv, ?_⟩
  intro v hv
  let L : Lp ℝ 2 μ →L[ℝ] ℝ :=
    (ContinuousLinearMap.apply ℝ ℝ v).comp T.pivotCLM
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
  change L (timeMollifyKernelDerivative ε hε u₀ t) ≤ _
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
  rw [pivotOrder_integral_eq_setIntegral_of_scalar_support I hI _ _ hsupport]
  have hleft : (∫ x in I,
      deriv (timeMollifier ε hε) (t - x) * L (u₀ x)) =
      -(∫ x in I, deriv η x * T.pivot (U x) v) := by
    rw [← integral_neg]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem hI] with x hx
    simp only [u₀, indicator_of_mem hx, L, ContinuousLinearMap.comp_apply,
      HilbertTriple.pivotCLM_apply, ContinuousLinearMap.apply_apply, η, hder x]
    ring
  rw [hleft]
  have hηnonneg : ∀ x : ℝ, 0 ≤ η x := by
    intro x
    exact timeMollifier_nonneg ε hε (t - x)
  exact hweak η hη hc hsupp hηnonneg v hv

/-- The actual positive-part potential of the averaged path has its genuine
derivative represented by the compatible positive-part vector; testing the
nonnegative inequality bounds that derivative by the reflected source value. -/
theorem pivotTensor_positivePart_timeMollify_deriv_le
    {V E X : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace X]
    (μ : Measure X) (T : HilbertTriple V (Lp ℝ 2 μ)) (Q : V →L[ℝ] E)
    (I : Set ℝ) (hI : MeasurableSet I)
    (U : Lp (Lp ℝ 2 μ) 2 (volume.restrict I))
    (F : EnergyIntersection Q I →L[ℝ] ℝ)
    (hweak : ∀ (η : ℝ → ℝ) (hη : ContDiff ℝ ∞ η)
      (hc : HasCompactSupport η), tsupport η ⊆ I → (∀ x : ℝ, 0 ≤ η x) →
      ∀ v : V, (∀ᵐ x ∂μ, 0 ≤ (T.inclusion v : X → ℝ) x) →
      -(∫ τ in I, deriv η τ * T.pivot (U τ) v) ≤
        F (EnergyIntersection.smoothTensor Q I η hη.continuous hc v))
    (ε : ℝ) (hε : 0 < ε) (t : ℝ)
    (ht : ∀ z : ℝ, ‖z‖ ≤ ε → t - z ∈ I)
    (v : V)
    (hv : T.inclusion v = positivePartL2
      (timeMollify ε hε (I.indicator (U : ℝ → Lp ℝ 2 μ)) t)) :
    let η := fun τ : ℝ => timeMollifier ε hε (t - τ)
    ∃ (hη : ContDiff ℝ ∞ η) (hc : HasCompactSupport η),
      tsupport η ⊆ I ∧
      HasDerivAt (fun r => positivePartPotential
        (timeMollify ε hε (I.indicator (U : ℝ → Lp ℝ 2 μ)) r))
        (T.pivot (timeMollifyKernelDerivative ε hε
          (I.indicator (U : ℝ → Lp ℝ 2 μ)) t) v) t ∧
      deriv (fun r => positivePartPotential
        (timeMollify ε hε (I.indicator (U : ℝ → Lp ℝ 2 μ)) r)) t ≤
        F (EnergyIntersection.smoothTensor Q I η hη.continuous hc v) := by
  obtain ⟨hη, hc, hsupp, hder, hbound⟩ :=
    pivotTensor_timeMollify_le μ T Q I hI U F hweak ε hε t ht
  have hpotential := hasDerivAt_positivePartPotential hder
  have hscalar : T.pivot (timeMollifyKernelDerivative ε hε
      (I.indicator (U : ℝ → Lp ℝ 2 μ)) t) v =
      ⟪positivePartL2 (timeMollify ε hε
        (I.indicator (U : ℝ → Lp ℝ 2 μ)) t),
        timeMollifyKernelDerivative ε hε
          (I.indicator (U : ℝ → Lp ℝ 2 μ)) t⟫_ℝ := by
    rw [HilbertTriple.pivot_apply, hv, real_inner_comm]
  refine ⟨hη, hc, hsupp, ?_, ?_⟩
  · simpa only [hscalar] using hpotential
  · have hderiv := hpotential.deriv.trans hscalar.symm
    have hle := hbound v (by
      rw [hv]
      filter_upwards [positivePartL2_ae
        (timeMollify ε hε (I.indicator (U : ℝ → Lp ℝ 2 μ)) t)] with x hx
      rw [hx]
      exact le_max_right _ _)
    rw [hderiv]
    exact hle

end MathLeanDirichletHeatKernelBounds.Internal.Variational
