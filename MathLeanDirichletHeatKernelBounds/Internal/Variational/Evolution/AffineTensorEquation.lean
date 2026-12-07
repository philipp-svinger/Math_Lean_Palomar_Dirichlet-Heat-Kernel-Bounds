/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Evolution.MixedWeakLimit

/-! Transfer an affine correction tensor equation to its total trace while
preserving an independent energy-functional source. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set
open scoped Topology ContDiff ENNReal

private theorem affineTensor_dual_integrable
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {I : Set ℝ} (G : Lp (V →L[ℝ] ℝ) 2 (volume.restrict I))
    (η : ℝ → ℝ) (hη : Continuous η) (hc : HasCompactSupport η) (v : V) :
    Integrable (fun t => η t * G t v) (volume.restrict I) := by
  have hη₂ : MemLp η 2 (volume.restrict I) :=
    (hη.memLp_of_hasCompactSupport hc).mono_measure Measure.restrict_le_self
  let E : (V →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ v
  have hG : MemLp (fun t => G t v) 2 (volume.restrict I) :=
    E.comp_memLp' (Lp.memLp G)
  exact memLp_one_iff_integrable.mp (hη₂.mul hG)

private theorem affineTensor_H_integrable
    {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {I : Set ℝ} (T : HilbertTriple V H) (k : ℝ → H)
    (hk : Integrable k (volume.restrict I)) (η : ℝ → ℝ)
    (hη : Continuous η) (hc : HasCompactSupport η) (v : V) :
    Integrable (fun t => η t * T.pivot (k t) v) (volume.restrict I) := by
  have hηTop : MemLp η ∞ (volume.restrict I) :=
    hη.memLp_top_of_hasCompactSupport hc _
  let E : H →L[ℝ] ℝ := (ContinuousLinearMap.apply ℝ ℝ v).comp T.pivotCLM
  have hE : MemLp (fun t => E (k t)) 1 (volume.restrict I) :=
    memLp_one_iff_integrable.mpr (E.integrable_comp hk)
  exact memLp_one_iff_integrable.mp (hηTop.mul hE)

private theorem affineTensor_trace_derivative_integrable
    {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : HilbertTriple V H) (a b : ℝ) (h : ℝ → H)
    (hh : ContinuousOn h (Icc a b)) (η : ℝ → ℝ)
    (hη : ContDiff ℝ (↑(⊤ : ℕ∞)) η) (v : V) :
    Integrable (fun t => deriv η t * T.pivot (h t) v)
      (volume.restrict (Ioo a b)) := by
  let E : H →L[ℝ] ℝ := (ContinuousLinearMap.apply ℝ ℝ v).comp T.pivotCLM
  have hdη : Continuous (deriv η) := (contDiff_infty_iff_deriv.mp hη).2.continuous
  exact ((hdη.continuousOn.mul (E.continuous.comp_continuousOn hh)).integrableOn_Icc).mono_set
    Ioo_subset_Icc_self

private theorem affineTensor_dual_shift
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {μ : Measure ℝ}
    (F G A : Lp (V →L[ℝ] ℝ) 2 μ) (η : ℝ → ℝ) (v : V) :
    (fun t => η t * (F - G - A) t v + η t * G t v) =ᵐ[μ]
      (fun t => η t * (F - A) t v) := by
  filter_upwards [Lp.coeFn_sub (F - G) A, Lp.coeFn_sub F G, Lp.coeFn_sub F A]
    with t h₀ h₁ h₂
  have heval (D E : Lp (V →L[ℝ] ℝ) 2 μ)
      (h : ⇑(D - E) t = (⇑D - ⇑E) t) : (D - E) t v = D t v - E t v := by
    simpa only [Pi.sub_apply, sub_apply] using congrArg (fun L : V →L[ℝ] ℝ => L v) h
  rw [heval _ _ h₀, heval _ _ h₁, heval _ _ h₂]
  ring

/-- Add the distributional equation of an admissible interior lift to an
already established correction tensor equation. The correction path is only
an L²-in-time V path; its continuous H trace and the lift's continuous H trace
are combined without differentiating either path as a V-valued function. The
energy-functional remainder is evaluated on the same smooth tensor. The lift
may carry its own functional component, and the conclusion retains their sum. -/
theorem affine_tensor_equation_of_correction_and_functional_lift
    {V H K : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup K] [NormedSpace ℝ K]
    (T : HilbertTriple V H) (A : MeasurableEnergyForm T) (Q : V →L[ℝ] K)
    (a b : ℝ)
    (W : Lp V 2 (volume.restrict (Ioo a b))) (hw hg : ℝ → H)
    (hw_cont : ContinuousOn hw (Icc a b))
    (hw_ae : hw =ᵐ[volume.restrict (Ioo a b)] (fun t => T.inclusion (W t)))
    (hg_cont : ContinuousOn hg (Icc a b))
    (F₀ gD Ag : Lp (V →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b)))
    (k gK : ℝ → H)
    (hk : Integrable k (volume.restrict (Ioo a b)))
    (hgK : Integrable gK (volume.restrict (Ioo a b)))
    (P Pg : EnergyIntersection Q (Ioo a b) →L[ℝ] ℝ)
    (hcorr : ∀ (η : ℝ → ℝ) (hη : ContDiff ℝ (↑(⊤ : ℕ∞)) η)
      (hc : HasCompactSupport η) (_hI : tsupport η ⊆ Ioo a b), ∀ v : V,
      -(∫ t in Ioo a b, deriv η t * T.pivot (T.inclusion (W t)) v) +
        (∫ t in Ioo a b, η t * A.formOperator t (W t) v) =
      (∫ t in Ioo a b, η t * (F₀ - gD - Ag) t v) +
        (∫ t in Ioo a b, η t * T.pivot (k t - gK t) v) +
        P (EnergyIntersection.smoothTensor Q (Ioo a b) η hη.continuous hc v))
    (hlift : ∀ (η : ℝ → ℝ) (hη : ContDiff ℝ (↑(⊤ : ℕ∞)) η)
      (hc : HasCompactSupport η) (_hI : tsupport η ⊆ Ioo a b), ∀ v : V,
      -(∫ t in Ioo a b, deriv η t * T.pivot (hg t) v) =
        (∫ t in Ioo a b, η t * (gD t + T.pivot (gK t)) v) +
          Pg (EnergyIntersection.smoothTensor Q (Ioo a b) η hη.continuous hc v)) :
    ∀ (η : ℝ → ℝ) (hη : ContDiff ℝ (↑(⊤ : ℕ∞)) η)
      (hc : HasCompactSupport η) (_hI : tsupport η ⊆ Ioo a b), ∀ v : V,
      -(∫ t in Ioo a b, deriv η t * T.pivot (hw t + hg t) v) =
        (∫ t in Ioo a b, η t * (F₀ - A.timeAction (volume.restrict (Ioo a b)) W - Ag) t v) +
          (∫ t in Ioo a b, η t * T.pivot (k t) v) +
          (P + Pg) (EnergyIntersection.smoothTensor Q (Ioo a b) η hη.continuous hc v) := by
  intro η hη hc hI v
  let μ : Measure ℝ := volume.restrict (Ioo a b)
  let E : H →L[ℝ] ℝ := (ContinuousLinearMap.apply ℝ ℝ v).comp T.pivotCLM
  let dW : ℝ := ∫ t in Ioo a b, deriv η t * T.pivot (hw t) v
  let dG : ℝ := ∫ t in Ioo a b, deriv η t * T.pivot (hg t) v
  let dTotal : ℝ := ∫ t in Ioo a b, deriv η t * T.pivot (hw t + hg t) v
  let form : ℝ := ∫ t in Ioo a b, η t * A.formOperator t (W t) v
  let action : ℝ := ∫ t in Ioo a b,
    η t * (A.timeAction μ W) t v
  let corrDual : ℝ := ∫ t in Ioo a b, η t * (F₀ - gD - Ag) t v
  let corrHilbert : ℝ := ∫ t in Ioo a b, η t * T.pivot (k t - gK t) v
  let liftSource : ℝ := ∫ t in Ioo a b, η t * (gD t + T.pivot (gK t)) v
  let baseDual : ℝ := ∫ t in Ioo a b, η t * (F₀ - Ag) t v
  let targetDual : ℝ := ∫ t in Ioo a b,
    η t * (F₀ - A.timeAction μ W - Ag) t v
  let targetHilbert : ℝ := ∫ t in Ioo a b, η t * T.pivot (k t) v
  let remainder : ℝ := P (EnergyIntersection.smoothTensor Q (Ioo a b) η
    hη.continuous hc v)
  let liftRemainder : ℝ := Pg (EnergyIntersection.smoothTensor Q (Ioo a b) η
    hη.continuous hc v)
  have hderivW : Integrable (fun t => deriv η t * T.pivot (hw t) v) μ :=
    affineTensor_trace_derivative_integrable T a b hw hw_cont η hη v
  have hderivG : Integrable (fun t => deriv η t * T.pivot (hg t) v) μ :=
    affineTensor_trace_derivative_integrable T a b hg hg_cont η hη v
  have hderivTraceAE :
      (fun t => deriv η t * T.pivot (T.inclusion (W t)) v) =ᵐ[μ]
        (fun t => deriv η t * T.pivot (hw t) v) := by
    filter_upwards [hw_ae] with t ht
    rw [← ht]
  have hderivW_eq :
      (∫ t in Ioo a b, deriv η t * T.pivot (T.inclusion (W t)) v) = dW := by
    dsimp [dW]
    exact integral_congr_ae hderivTraceAE
  have hcorr0 := hcorr η hη hc hI v
  have hcorr' : -dW + form = corrDual + corrHilbert + remainder := by
    rw [← hderivW_eq]
    exact hcorr0
  have hlift0 := hlift η hη hc hI v
  have hlift' : -dG = liftSource + liftRemainder := by
    dsimp only [dG, liftSource, liftRemainder]
    exact hlift0
  have hdualCorr : Integrable (fun t => η t * (F₀ - gD - Ag) t v) μ :=
    affineTensor_dual_integrable (F₀ - gD - Ag) η hη.continuous hc v
  have hhilbertCorr : Integrable
      (fun t => η t * T.pivot (k t - gK t) v) μ :=
    affineTensor_H_integrable T (fun t => k t - gK t) (hk.sub hgK)
      η hη.continuous hc v
  have hdualLift : Integrable (fun t => η t * gD t v) μ :=
    affineTensor_dual_integrable gD η hη.continuous hc v
  have hhilbertLift : Integrable (fun t => η t * T.pivot (gK t) v) μ :=
    affineTensor_H_integrable T gK hgK η hη.continuous hc v
  have hliftPoint :
      (fun t => η t * (gD t + T.pivot (gK t)) v) =
        (fun t => η t * gD t v + η t * T.pivot (gK t) v) := by
    funext t
    simp only [add_apply, mul_add]
  have hliftIntegrable : Integrable
      (fun t => η t * (gD t + T.pivot (gK t)) v) μ := by
    rw [hliftPoint]
    exact hdualLift.add hhilbertLift
  have hdualBase : Integrable (fun t => η t * (F₀ - Ag) t v) μ :=
    affineTensor_dual_integrable (F₀ - Ag) η hη.continuous hc v
  have hhilbertTarget : Integrable (fun t => η t * T.pivot (k t) v) μ :=
    affineTensor_H_integrable T k hk η hη.continuous hc v
  have haction : Integrable (fun t => η t * (A.timeAction μ W) t v) μ :=
    affineTensor_dual_integrable (A.timeAction μ W) η hη.continuous hc v
  have hdualTarget : Integrable
      (fun t => η t * (F₀ - A.timeAction μ W - Ag) t v) μ :=
    affineTensor_dual_integrable (F₀ - A.timeAction μ W - Ag) η
      hη.continuous hc v
  have hdualShiftAE := affineTensor_dual_shift F₀ gD Ag η v
  have hhilbertShiftAE :
      (fun t => η t * T.pivot (k t - gK t) v +
        η t * T.pivot (gK t) v) =ᵐ[μ]
        (fun t => η t * T.pivot (k t) v) := by
    filter_upwards [] with t
    have hsub : T.pivot (k t - gK t) v =
        T.pivot (k t) v - T.pivot (gK t) v := map_sub E (k t) (gK t)
    rw [hsub]
    ring
  have hsourceAE :
      (fun t =>
        (η t * (F₀ - gD - Ag) t v +
          η t * T.pivot (k t - gK t) v) +
          η t * (gD t + T.pivot (gK t)) v) =ᵐ[μ]
        (fun t => η t * (F₀ - Ag) t v + η t * T.pivot (k t) v) := by
    filter_upwards [hdualShiftAE, hhilbertShiftAE] with t hdual hhilbert
    have hliftEval : (gD t + T.pivot (gK t)) v =
        gD t v + T.pivot (gK t) v := by
      simp only [add_apply]
    calc
      _ = (η t * (F₀ - gD - Ag) t v + η t * gD t v) +
          (η t * T.pivot (k t - gK t) v +
            η t * T.pivot (gK t) v) := by rw [hliftEval]; ring
      _ = _ := by rw [hdual, hhilbert]
  have hsourceIntegral : corrDual + corrHilbert + liftSource =
      baseDual + targetHilbert := by
    calc
      _ = ∫ t in Ioo a b,
          (η t * (F₀ - gD - Ag) t v +
            η t * T.pivot (k t - gK t) v) +
            η t * (gD t + T.pivot (gK t)) v := by
        dsimp only [corrDual, corrHilbert, liftSource]
        rw [← integral_add hdualCorr hhilbertCorr]
        simpa only [Pi.add_apply, μ] using
          (integral_add (hdualCorr.add hhilbertCorr) hliftIntegrable).symm
      _ = ∫ t in Ioo a b,
          η t * (F₀ - Ag) t v + η t * T.pivot (k t) v :=
        integral_congr_ae hsourceAE
      _ = baseDual + targetHilbert := by
        rw [integral_add hdualBase hhilbertTarget]
  have htargetSplitAE := affineTensor_dual_shift F₀ (A.timeAction μ W) Ag η v
  have htargetSplit : targetDual + action = baseDual := by
    calc
      _ = ∫ t in Ioo a b,
          (η t * (F₀ - A.timeAction μ W - Ag) t v +
            η t * (A.timeAction μ W) t v) := by
        dsimp only [targetDual, action]
        rw [← integral_add hdualTarget haction]
      _ = baseDual := by
        exact integral_congr_ae htargetSplitAE
  have hformAction : form = action := by
    apply integral_congr_ae
    filter_upwards [A.timeAction_apply_ae W] with t ht
    rw [ht]
  have hderivTotal : dTotal = dW + dG := by
    have hsumAE :
        (fun t => deriv η t * T.pivot (hw t + hg t) v) =ᵐ[μ]
          (fun t => deriv η t * T.pivot (hw t) v +
            deriv η t * T.pivot (hg t) v) := by
      filter_upwards [] with t
      change deriv η t * E (hw t + hg t) =
        deriv η t * E (hw t) + deriv η t * E (hg t)
      rw [map_add, mul_add]
    calc
      _ = ∫ t in Ioo a b,
          deriv η t * T.pivot (hw t) v + deriv η t * T.pivot (hg t) v :=
        integral_congr_ae hsumAE
      _ = dW + dG := by
        rw [integral_add hderivW hderivG]
  have hsum : -(dW + dG) + form = baseDual + targetHilbert + remainder + liftRemainder := by
    linarith only [hcorr', hlift', hsourceIntegral]
  have hresult : -dTotal = targetDual + targetHilbert + (remainder + liftRemainder) := by
    linarith only [hsum, hderivTotal, hformAction, htargetSplit]
  simpa only [dTotal, targetDual, targetHilbert, remainder, liftRemainder, μ, add_apply] using
    hresult

/-- The affine tensor addition rule specialized to a lift derivative in
L² V* + L¹ H. The correction's independent functional source is retained. -/
theorem affine_tensor_equation_of_correction_and_lift
    {V H K : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup K] [NormedSpace ℝ K]
    (T : HilbertTriple V H) (A : MeasurableEnergyForm T) (Q : V →L[ℝ] K)
    (a b : ℝ)
    (W : Lp V 2 (volume.restrict (Ioo a b))) (hw hg : ℝ → H)
    (hw_cont : ContinuousOn hw (Icc a b))
    (hw_ae : hw =ᵐ[volume.restrict (Ioo a b)] (fun t => T.inclusion (W t)))
    (hg_cont : ContinuousOn hg (Icc a b))
    (F₀ gD Ag : Lp (V →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b)))
    (k gK : ℝ → H)
    (hk : Integrable k (volume.restrict (Ioo a b)))
    (hgK : Integrable gK (volume.restrict (Ioo a b)))
    (P : EnergyIntersection Q (Ioo a b) →L[ℝ] ℝ)
    (hcorr : ∀ (η : ℝ → ℝ) (hη : ContDiff ℝ (↑(⊤ : ℕ∞)) η)
      (hc : HasCompactSupport η) (_hI : tsupport η ⊆ Ioo a b), ∀ v : V,
      -(∫ t in Ioo a b, deriv η t * T.pivot (T.inclusion (W t)) v) +
        (∫ t in Ioo a b, η t * A.formOperator t (W t) v) =
      (∫ t in Ioo a b, η t * (F₀ - gD - Ag) t v) +
        (∫ t in Ioo a b, η t * T.pivot (k t - gK t) v) +
        P (EnergyIntersection.smoothTensor Q (Ioo a b) η hη.continuous hc v))
    (hlift : ∀ (η : ℝ → ℝ) (_hη : ContDiff ℝ (↑(⊤ : ℕ∞)) η)
      (_hc : HasCompactSupport η) (_hI : tsupport η ⊆ Ioo a b), ∀ v : V,
      -(∫ t in Ioo a b, deriv η t * T.pivot (hg t) v) =
        ∫ t in Ioo a b, η t * (gD t + T.pivot (gK t)) v) :
    ∀ (η : ℝ → ℝ) (hη : ContDiff ℝ (↑(⊤ : ℕ∞)) η)
      (hc : HasCompactSupport η) (_hI : tsupport η ⊆ Ioo a b), ∀ v : V,
      -(∫ t in Ioo a b, deriv η t * T.pivot (hw t + hg t) v) =
        (∫ t in Ioo a b, η t * (F₀ - A.timeAction (volume.restrict (Ioo a b)) W - Ag) t v) +
          (∫ t in Ioo a b, η t * T.pivot (k t) v) +
          P (EnergyIntersection.smoothTensor Q (Ioo a b) η hη.continuous hc v) := by
  have hlift0 : ∀ (η : ℝ → ℝ) (hη : ContDiff ℝ (↑(⊤ : ℕ∞)) η)
      (hc : HasCompactSupport η) (hI : tsupport η ⊆ Ioo a b), ∀ v : V,
      -(∫ t in Ioo a b, deriv η t * T.pivot (hg t) v) =
        (∫ t in Ioo a b, η t * (gD t + T.pivot (gK t)) v) +
          (0 : EnergyIntersection Q (Ioo a b) →L[ℝ] ℝ)
            (EnergyIntersection.smoothTensor Q (Ioo a b) η hη.continuous hc v) := by
    intro η hη hc hI v
    simpa only [zero_apply, add_zero] using hlift η hη hc hI v
  have ht := affine_tensor_equation_of_correction_and_functional_lift
    T A Q a b W hw hg hw_cont hw_ae hg_cont F₀ gD Ag k gK hk hgK P 0 hcorr hlift0
  simpa only [add_zero] using ht

end MathLeanDirichletHeatKernelBounds.Internal.Variational
