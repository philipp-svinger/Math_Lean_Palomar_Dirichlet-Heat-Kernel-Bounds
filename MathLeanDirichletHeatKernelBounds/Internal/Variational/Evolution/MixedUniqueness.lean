/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Evolution.MixedWeakLimit

/-! Uniqueness for compatible solutions of the same mixed tensor equation. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set
open scoped ContDiff InnerProductSpace

private theorem mixedTensorPivotTest_integrable
    {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : HilbertTriple V H) {I : Set ℝ}
    (η : ℝ → ℝ) (hη : ContDiff ℝ ∞ η) (hc : HasCompactSupport η)
    (u : Lp V 2 (volume.restrict I)) (v : V) :
    Integrable
      (fun t => deriv η t * T.pivot (T.inclusion (u t)) v)
      (volume.restrict I) := by
  let L : V →L[ℝ] ℝ :=
    (ContinuousLinearMap.apply ℝ ℝ v).comp (T.pivotCLM.comp T.inclusion)
  have hη' : ContDiff ℝ ∞ (deriv η) := (contDiff_infty_iff_deriv.mp hη).2
  have hηLp : MemLp (deriv η) 2 (volume.restrict I) :=
    (hη'.continuous.memLp_of_hasCompactSupport hc.deriv).mono_measure
      Measure.restrict_le_self
  have hL : MemLp (fun t => L (u t)) 2 (volume.restrict I) := by
    change MemLp (L ∘ (u : ℝ → V)) 2 (volume.restrict I)
    exact L.comp_memLp' (Lp.memLp u)
  change Integrable (deriv η * fun t => L (u t)) (volume.restrict I)
  exact memLp_one_iff_integrable.mp (hηLp.mul hL)

private theorem mixedTensorFormTest_integrable
    {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : HilbertTriple V H) (A : MeasurableEnergyForm T) {I : Set ℝ}
    (η : ℝ → ℝ) (hη : ContDiff ℝ ∞ η) (hc : HasCompactSupport η)
    (u : Lp V 2 (volume.restrict I)) (v : V) :
    Integrable (fun t => η t * A.formOperator t (u t) v)
      (volume.restrict I) := by
  let μ : Measure ℝ := volume.restrict I
  let E : (V →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ v
  have hηLp : MemLp η 2 μ :=
    (hη.continuous.memLp_of_hasCompactSupport hc).mono_measure
      Measure.restrict_le_self
  have hE : MemLp (fun t => (A.timeAction μ u) t v) 2 μ := by
    change MemLp (E ∘ (A.timeAction μ u : ℝ → V →L[ℝ] ℝ)) 2 μ
    exact E.comp_memLp' (Lp.memLp (A.timeAction μ u))
  have hi : Integrable (fun t => η t * (A.timeAction μ u) t v) μ := by
    change Integrable (η * fun t => (A.timeAction μ u) t v) μ
    exact memLp_one_iff_integrable.mp (hηLp.mul hE)
  have heq : (fun t => η t * (A.timeAction μ u) t v) =ᵐ[μ]
      (fun t => η t * A.formOperator t (u t) v) := by
    filter_upwards [A.timeAction_apply_ae u] with t ht
    exact congrArg (fun L : V →L[ℝ] ℝ => η t * L v) ht
  exact hi.congr heq

private theorem mixedTensor_zero_solution
    {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : HilbertTriple V H) (A : MeasurableEnergyForm T) (a b : ℝ) :
    IsParabolicSolutionL1H T A a b
      (0 : Lp (V →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b)))
      (fun _ => 0) (0 : H) 0 0 (fun _ => 0) := by
  have hu := Lp.coeFn_zero (E := V) (p := 2) (μ := volume.restrict (Ioo a b))
  have hg := Lp.coeFn_zero (E := V →L[ℝ] ℝ) (p := 2)
    (μ := volume.restrict (Ioo a b))
  refine ⟨integrable_zero _ _ _, ?_, ?_, continuousOn_const, ?_, rfl⟩
  · intro η hη hc hI v
    have hleft : (∫ t in Ioo a b,
        deriv η t * T.pivot (T.inclusion ((0 : Lp V 2
          (volume.restrict (Ioo a b))) t)) v) = 0 := by
      calc
        _ = ∫ t in Ioo a b, (0 : ℝ) := by
          apply integral_congr_ae
          filter_upwards [hu] with t ht
          simp only [Pi.zero_apply] at ht
          rw [ht]
          simp [HilbertTriple.pivot]
        _ = 0 := integral_zero _ _
    have hright : (∫ t in Ioo a b,
        η t * (((0 : Lp (V →L[ℝ] ℝ) 2
          (volume.restrict (Ioo a b))) t) + T.pivot (0 : H)) v) = 0 := by
      calc
        _ = ∫ t in Ioo a b, (0 : ℝ) := by
          apply integral_congr_ae
          filter_upwards [hg] with t ht
          simp only [Pi.zero_apply] at ht
          rw [ht]
          simp [HilbertTriple.pivot]
        _ = 0 := integral_zero _ _
    change -(∫ t in Ioo a b,
        deriv η t * T.pivot (T.inclusion ((0 : Lp V 2
          (volume.restrict (Ioo a b))) t)) v) =
      ∫ t in Ioo a b, η t * (((0 : Lp (V →L[ℝ] ℝ) 2
        (volume.restrict (Ioo a b))) t) + T.pivot (0 : H)) v
    rw [hleft, hright, neg_zero]
  · simp only [map_zero, add_zero]
  · filter_upwards [hu] with t ht
    simp only [Pi.zero_apply] at ht
    change (0 : H) = T.inclusion ((0 : Lp V 2 (volume.restrict (Ioo a b))) t)
    rw [ht, map_zero]

/-- Two continuous-trace L²V paths with the same full scalar tensor equation
and the same initial H datum agree in L²V and at every closed-interval time.
Only their difference is shown to have an L²V* time derivative. -/
theorem mixedSource_tensor_solution_unique
    {V H K : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup K] [NormedSpace ℝ K]
    (T : HilbertTriple V H) (A : MeasurableEnergyForm T)
    (Q : V →L[ℝ] K) (a b : ℝ) (hab : a < b)
    (F₀ : Lp (V →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b)))
    (k : ℝ → H) (F : EnergyIntersection Q (Ioo a b) →L[ℝ] ℝ)
    (h₀ : H)
    (u₁ u₂ : Lp V 2 (volume.restrict (Ioo a b)))
    (h₁ h₂ : ℝ → H)
    (hcont₁ : ContinuousOn h₁ (Icc a b))
    (hcont₂ : ContinuousOn h₂ (Icc a b))
    (hae₁ : h₁ =ᵐ[volume.restrict (Ioo a b)]
      (fun t => T.inclusion (u₁ t)))
    (hae₂ : h₂ =ᵐ[volume.restrict (Ioo a b)]
      (fun t => T.inclusion (u₂ t)))
    (hinit₁ : h₁ a = h₀) (hinit₂ : h₂ a = h₀)
    (hEq₁ : ∀ (η : ℝ → ℝ) (hη : ContDiff ℝ ∞ η)
      (hc : HasCompactSupport η) (_hI : tsupport η ⊆ Ioo a b)
      (v : V),
        -(∫ t in Ioo a b,
            deriv η t * T.pivot (T.inclusion (u₁ t)) v) +
          (∫ t in Ioo a b, η t * A.formOperator t (u₁ t) v) =
            (∫ t in Ioo a b, η t * F₀ t v) +
              (∫ t in Ioo a b, η t * T.pivot (k t) v) +
              F (EnergyIntersection.smoothTensor Q (Ioo a b) η
                hη.continuous hc v))
    (hEq₂ : ∀ (η : ℝ → ℝ) (hη : ContDiff ℝ ∞ η)
      (hc : HasCompactSupport η) (_hI : tsupport η ⊆ Ioo a b)
      (v : V),
        -(∫ t in Ioo a b,
            deriv η t * T.pivot (T.inclusion (u₂ t)) v) +
          (∫ t in Ioo a b, η t * A.formOperator t (u₂ t) v) =
            (∫ t in Ioo a b, η t * F₀ t v) +
              (∫ t in Ioo a b, η t * T.pivot (k t) v) +
              F (EnergyIntersection.smoothTensor Q (Ioo a b) η
                hη.continuous hc v)) :
    u₁ = u₂ ∧ EqOn h₁ h₂ (Icc a b) := by
  let μ : Measure ℝ := volume.restrict (Ioo a b)
  let w : Lp V 2 μ := u₁ - u₂
  let g : Lp (V →L[ℝ] ℝ) 2 μ := -(A.timeAction μ w)
  let z : ℝ → H := fun t => h₁ t - h₂ t
  let k₀ : ℝ → H := fun _ => 0
  have hP₁ (η : ℝ → ℝ) (hη : ContDiff ℝ ∞ η)
      (hc : HasCompactSupport η) (v : V) :
      Integrable (fun t => deriv η t * T.pivot (T.inclusion (u₁ t)) v) μ :=
    mixedTensorPivotTest_integrable T η hη hc u₁ v
  have hP₂ (η : ℝ → ℝ) (hη : ContDiff ℝ ∞ η)
      (hc : HasCompactSupport η) (v : V) :
      Integrable (fun t => deriv η t * T.pivot (T.inclusion (u₂ t)) v) μ :=
    mixedTensorPivotTest_integrable T η hη hc u₂ v
  have hB₁ (η : ℝ → ℝ) (hη : ContDiff ℝ ∞ η)
      (hc : HasCompactSupport η) (v : V) :
      Integrable (fun t => η t * A.formOperator t (u₁ t) v) μ :=
    mixedTensorFormTest_integrable T A η hη hc u₁ v
  have hB₂ (η : ℝ → ℝ) (hη : ContDiff ℝ ∞ η)
      (hc : HasCompactSupport η) (v : V) :
      Integrable (fun t => η t * A.formOperator t (u₂ t) v) μ :=
    mixedTensorFormTest_integrable T A η hη hc u₂ v
  have hderiv : HasEnergyTimeDerivative T (Ioo a b) w g := by
    intro η hη hc hI v
    have hcancel :
        -(∫ t in Ioo a b,
            deriv η t * T.pivot (T.inclusion (u₁ t)) v) +
          (∫ t in Ioo a b, η t * A.formOperator t (u₁ t) v) =
        -(∫ t in Ioo a b,
            deriv η t * T.pivot (T.inclusion (u₂ t)) v) +
          (∫ t in Ioo a b, η t * A.formOperator t (u₂ t) v) := by
      rw [hEq₁ η hη hc hI v, hEq₂ η hη hc hI v]
    have hP :
        (∫ t in Ioo a b,
          deriv η t * T.pivot (T.inclusion (w t)) v) =
          (∫ t in Ioo a b,
            deriv η t * T.pivot (T.inclusion (u₁ t)) v) -
            (∫ t in Ioo a b,
              deriv η t * T.pivot (T.inclusion (u₂ t)) v) := by
      rw [← integral_sub (hP₁ η hη hc v) (hP₂ η hη hc v)]
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_sub u₁ u₂] with t ht
      have hsub : w t = u₁ t - u₂ t := by
        simpa only [w, Pi.sub_apply] using ht
      rw [hsub]
      simp [HilbertTriple.pivot, map_sub, mul_sub]
    have hB :
        (∫ t in Ioo a b, η t * A.formOperator t (w t) v) =
          (∫ t in Ioo a b, η t * A.formOperator t (u₁ t) v) -
            (∫ t in Ioo a b, η t * A.formOperator t (u₂ t) v) := by
      rw [← integral_sub (hB₁ η hη hc v) (hB₂ η hη hc v)]
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_sub u₁ u₂] with t ht
      have hsub : w t = u₁ t - u₂ t := by
        simpa only [w, Pi.sub_apply] using ht
      rw [hsub]
      have hlin : A.formOperator t (u₁ t - u₂ t) v =
          A.formOperator t (u₁ t) v - A.formOperator t (u₂ t) v :=
        congrArg (fun L : V →L[ℝ] ℝ => L v)
          ((A.formOperator t).map_sub (u₁ t) (u₂ t))
      rw [hlin]
      ring
    have hform :
        -(∫ t in Ioo a b,
          deriv η t * T.pivot (T.inclusion (w t)) v) =
          -(∫ t in Ioo a b, η t * A.formOperator t (w t) v) := by
      rw [hP, hB]
      linarith
    have haction :
        (∫ t in Ioo a b, η t * g t v) =
          -(∫ t in Ioo a b, η t * A.formOperator t (w t) v) := by
      rw [← integral_neg]
      apply integral_congr_ae
      filter_upwards [A.timeAction_apply_ae w,
        Lp.coeFn_neg (A.timeAction μ w)] with t htime hneg
      have hg : g t v = -(A.timeAction μ w t v) := by
        change ((-A.timeAction μ w : Lp (V →L[ℝ] ℝ) 2 μ) :
          ℝ → V →L[ℝ] ℝ) t v = _
        rw [hneg]
        rfl
      rw [hg, htime]
      ring
    exact hform.trans haction.symm
  have hmixed : HasMixedEnergyTimeDerivative T a b w g k₀ := by
    intro η hη hc hI v
    simpa [k₀] using hderiv η hη hc hI v
  have htrace : z =ᵐ[μ] (fun t => T.inclusion (w t)) := by
    filter_upwards [hae₁, hae₂, Lp.coeFn_sub u₁ u₂] with t ht₁ ht₂ hsub
    have hsub' : w t = u₁ t - u₂ t := by
      simpa only [w, Pi.sub_apply] using hsub
    change h₁ t - h₂ t = T.inclusion (w t)
    rw [ht₁, ht₂, hsub', map_sub]
  have hzeroTrace : z a = 0 := by
    simp [z, hinit₁, hinit₂]
  have hcont : ContinuousOn z (Icc a b) := hcont₁.sub hcont₂
  have hsolution : IsParabolicSolutionL1H T A a b
      (0 : Lp (V →L[ℝ] ℝ) 2 μ) k₀ (0 : H) w g z := by
    refine ⟨integrable_zero _ _ _, hmixed, ?_, hcont, htrace, hzeroTrace⟩
    change -A.timeAction μ w + A.timeAction μ w = 0
    exact neg_add_cancel _
  have hzero : IsParabolicSolutionL1H T A a b
      (0 : Lp (V →L[ℝ] ℝ) 2 μ) k₀ (0 : H) 0 0 (fun _ => 0) :=
    mixedTensor_zero_solution T A a b
  have huniq := IsParabolicSolutionL1H.unique hab hsolution hzero
  refine ⟨sub_eq_zero.mp huniq.1, ?_⟩
  intro t ht
  apply sub_eq_zero.mp
  simpa only [z] using huniq.2.2 ht

end MathLeanDirichletHeatKernelBounds.Internal.Variational
