/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.BallCutoffRegionalTensorEquation
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.MixedTesting
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.CommonTensorTrace
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.LocalizedPivotBound
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.SpatialTraceRestriction
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.LocalizedMixedForcing

/-! Exact-radius continuous traces obtained from the actual regional cutoff equation. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ENNReal InnerProductSpace

private theorem regionalTrace_zeroSource_cancel (lhs rhs source : ℝ)
    (heq : lhs = rhs + source) (hzero : source = 0) : lhs = rhs := by
  exact heq.trans ((congrArg (fun z : ℝ => rhs + z) hzero).trans (add_zero rhs))

private theorem regional_ballCutoff_trace_restrict
    {d : ℕ} (Ω : Set (Space d)) (hΩ : IsOpen Ω) (x₀ : Space d)
    {R : ℝ} (hR : 0 < R) {a b : ℝ} (u : SpaceTime d → ℝ)
    (hbig : ℝ → Lp ℝ 2
      (volume.restrict (Ω ∩ Metric.ball x₀ (7 * R / 8))))
    (hcont : ContinuousOn hbig (Icc a b))
    (hrep : ∀ᵐ t ∂volume.restrict (Ioo a b),
      (hbig t : Space d → ℝ) =ᵐ[volume.restrict (Ω ∩ Metric.ball x₀ (7 * R / 8))]
        (fun x => ballCutoff x₀ R hR x * u (t, x))) :
    ∃ hsmall : ℝ → Lp ℝ 2
      (volume.restrict (Ω ∩ Metric.ball x₀ (R / 2))),
      ContinuousOn hsmall (Icc a b) ∧
        (∀ᵐ t ∂volume.restrict (Ioo a b),
          (hsmall t : Space d → ℝ) =ᵐ[
            volume.restrict (Ω ∩ Metric.ball x₀ (R / 2))]
            (fun x => u (t, x))) ∧
        ∀ t, ‖hsmall t‖ ≤ ‖hbig t‖ := by
  let E : Set (Space d) := Ω ∩ Metric.ball x₀ (7 * R / 8)
  let Dsmall : Set (Space d) := Ω ∩ Metric.ball x₀ (R / 2)
  have hDsmall : IsOpen Dsmall := hΩ.inter Metric.isOpen_ball
  have hDsmallE : Dsmall ⊆ E := by
    intro x hx
    refine ⟨hx.1, Metric.ball_subset_ball ?_ hx.2⟩
    nlinarith [hR]
  have htrace := continuousTrace_restrict_of_multiplier_one
    hDsmall.measurableSet hDsmallE (Ioo a b) (Icc a b)
    (ballCutoff x₀ R hR)
    (fun x hx => ballCutoff_one x₀ R hR
      (Metric.ball_subset_closedBall hx.2))
    u hbig hcont hrep
  exact ⟨fun t => domainL2RestrictCLM hDsmallE (hbig t), htrace.1,
    htrace.2, fun t => domainL2Restrict_norm_le hDsmallE (hbig t)⟩

/-- Strict mixed forcing on the original radius-R region yields an actual
continuous trace on the regional cutoff domain Ω ∩ B(x₀,7R/8), and hence on
Ω ∩ B(x₀,R/2). The localized path and its tensor sources are constructed
from the original public solution. -/
theorem localizedWeak_timeTrace_exactRadius
    {d : ℕ} {s lambda Lambda : ℝ}
    (hd : 0 < d) (hs0 : 0 < s) (hs1 : s < 1) (hds : 2 * s < (d : ℝ))
    {q r : ℝ≥0∞} (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hgap : 2 * s * invExponent q + (d : ℝ) * invExponent r < 2 * s)
    {a b : ℝ} (hab : a < b)
    (Ω : Set (Space d)) (hΩ : IsOpen Ω) (x₀ : Space d)
    {R : ℝ} (hR : 0 < R) {K : Kernel d}
    (hK : IsEllipticKernel s lambda Lambda K)
    (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda)
    {u f : SpaceTime d → ℝ}
    (hu : IsWeakSolution s K (Ioo a b)
      (Ω ∩ Metric.ball x₀ R) u f)
    (hfnorm : mixedLpNorm q r (Ioo a b) (Ω ∩ Metric.ball x₀ R) f < ∞)
    (hzero : u =ᵐ[volume.restrict
      (Ioo a b ×ˢ (Metric.ball x₀ R \ Ω))] 0) :
    ∃ hbig : ℝ → Lp ℝ 2
      (volume.restrict (Ω ∩ Metric.ball x₀ (7 * R / 8))),
      ∃ hsmall : ℝ → Lp ℝ 2
        (volume.restrict (Ω ∩ Metric.ball x₀ (R / 2))),
        ContinuousOn hbig (Icc a b) ∧
        (∀ᵐ t ∂volume.restrict (Ioo a b),
          (hbig t : Space d → ℝ) =ᵐ[
            volume.restrict (Ω ∩ Metric.ball x₀ (7 * R / 8))]
            (fun x => ballCutoff x₀ R hR x * u (t, x))) ∧
        ContinuousOn hsmall (Icc a b) ∧
        (∀ᵐ t ∂volume.restrict (Ioo a b),
          (hsmall t : Space d → ℝ) =ᵐ[
            volume.restrict (Ω ∩ Metric.ball x₀ (R / 2))]
            (fun x => u (t, x))) ∧
        ∀ t, ‖hsmall t‖ ≤ ‖hbig t‖ := by
  let I : Set ℝ := Ioo a b
  let D : Set (Space d) := Ω ∩ Metric.ball x₀ R
  let E : Set (Space d) := Ω ∩ Metric.ball x₀ (7 * R / 8)
  have hE : IsOpen E := hΩ.inter Metric.isOpen_ball
  have hbE : Bornology.IsBounded E := Metric.isBounded_ball.subset inter_subset_right
  have hED : E ⊆ D := by
    intro x hx
    refine ⟨hx.1, Metric.ball_subset_ball ?_ hx.2⟩
    nlinarith [hR]
  let exactNormedAddCommGroup : NormedAddCommGroup (HsZero d s E) := inferInstance
  let exactInnerProductSpaceHsZero : InnerProductSpace ℝ (HsZero d s E) := inferInstance
  let T : HilbertTriple (HsZero d s E) (Lp ℝ 2 (volume.restrict E)) :=
    energyTriple hd s hs0 hs1 E hE
  let A : MeasurableEnergyForm T :=
    kernelEnergyForm hd hs0 hs1 E hE hbE hK hlambda hLambda
  have hfOriginal : AEStronglyMeasurable f (volume.restrict (I ×ˢ D)) :=
    hu.2.2.2.2.1
  let fcut : SpaceTime d → ℝ :=
    fun z => ballCutoff x₀ R hR z.2 * f z
  have hfcutData := mixedLpNorm_ballCutoff_restrict_le q r I
    hE.measurableSet hED x₀ R hR f hfOriginal
  have hfcut : AEStronglyMeasurable fcut (volume.restrict (I ×ˢ E)) := by
    simpa only [fcut] using hfcutData.1
  have hcutLe : mixedLpNorm q r I E fcut ≤ mixedLpNorm q r I D f := by
    simpa only [fcut] using hfcutData.2
  have hcutNorm : mixedLpNorm q r I E fcut < ∞ :=
    lt_of_le_of_lt hcutLe hfnorm
  have hlocal := publicWeak_ballCutoff_tensor_equation_exactRadius
    hd hs0 hs1 Ω hΩ x₀ hR hK hlambda hLambda hu hzero
  let W : Lp (HsZero d s E) 2 (volume.restrict I) := Classical.choose hlocal
  have hlocal₁ := Classical.choose_spec hlocal
  let G : Lp (HsZero d s E →L[ℝ] ℝ) 2 (volume.restrict I) :=
    Classical.choose hlocal₁
  have hlocal₂ := Classical.choose_spec hlocal₁
  let k : ℝ → Lp ℝ 2 (volume.restrict E) := Classical.choose hlocal₂
  have hlocalData := Classical.choose_spec hlocal₂
  have hW : ∀ᵐ t ∂volume.restrict I,
      (Hs.toL2 s ((W : ℝ → HsZero d s E) t : Hs d s) : Space d → ℝ)
        =ᵐ[volume] (fun x => ballCutoff x₀ R hR x * u (t, x)) :=
    hlocalData.1
  have hk : Integrable k (volume.restrict I) := hlocalData.2.2.1
  have hraw := hlocalData.2.2.2.2.2.2
  have hT : T.inclusion = HsZero.toL2DomainCLM s E := rfl
  have htraceResult :
      ∃ h : ℝ → Lp ℝ 2 (volume.restrict E),
        ContinuousOn h (Icc a b) ∧
          h =ᵐ[volume.restrict I]
            (fun t => T.inclusion ((W : ℝ → HsZero d s E) t)) :=
    mixed_energy_timeTrace_of_strict_tensorEquation
      (d := d) (s := s) ⟨hs0, hs1⟩ hds q r hq hr hgap a b hab E hE hbE
      T A hT fcut hfcut hcutNorm G k hk W hraw
  let hbig : ℝ → Lp ℝ 2 (volume.restrict E) := Classical.choose htraceResult
  have hbigSpec := Classical.choose_spec htraceResult
  have hbigRep : ∀ᵐ t ∂volume.restrict I,
      (hbig t : Space d → ℝ) =ᵐ[volume.restrict E]
        (fun x => ballCutoff x₀ R hR x * u (t, x)) := by
    filter_upwards [hbigSpec.2, hW] with t htbig hwt
    have hbigValue : hbig t = HsZero.toL2Domain s E
        ((W : ℝ → HsZero d s E) t) := htbig
    have hrestricted :
        (HsZero.toL2Domain s E ((W : ℝ → HsZero d s E) t) : Space d → ℝ)
          =ᵐ[volume.restrict E]
            (fun x => ballCutoff x₀ R hR x * u (t, x)) :=
      (LpToLpRestrictCLM_coeFn ℝ E
        (Hs.toL2 s ((W : ℝ → HsZero d s E) t : Hs d s))).trans
          (ae_restrict_of_ae hwt)
    have hvalueCoe :
        (hbig t : Space d → ℝ) =
          (HsZero.toL2Domain s E ((W : ℝ → HsZero d s E) t) : Space d → ℝ) :=
      congrArg (fun z : Lp ℝ 2 (volume.restrict E) => (z : Space d → ℝ)) hbigValue
    exact (Filter.EventuallyEq.of_eq hvalueCoe).trans hrestricted
  obtain ⟨hsmall, hsmallCont, hsmallRep, hsmallBound⟩ :=
    regional_ballCutoff_trace_restrict Ω hΩ x₀ hR u hbig hbigSpec.1 hbigRep
  exact ⟨hbig, hsmall, hbigSpec.1, hbigRep, hsmallCont, hsmallRep, hsmallBound⟩

/-- The homogeneous zero-source branch obtains the same regional trace without
the strict mixed exponent gap. Its continuous trace follows from the actual
cutoff tensor equation and the pivot bound inherited from the original public
solution. -/
theorem localizedWeak_zero_timeTrace_exactRadius
    {d : ℕ} {s lambda Lambda : ℝ}
    (hd : 0 < d) (hs0 : 0 < s) (hs1 : s < 1)
    {a b : ℝ} (hab : a < b)
    (Ω : Set (Space d)) (hΩ : IsOpen Ω) (x₀ : Space d)
    {R : ℝ} (hR : 0 < R) {K : Kernel d}
    (hK : IsEllipticKernel s lambda Lambda K)
    (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda)
    {u : SpaceTime d → ℝ}
    (hu : IsWeakSolution s K (Ioo a b)
      (Ω ∩ Metric.ball x₀ R) u 0)
    (hzero : u =ᵐ[volume.restrict
      (Ioo a b ×ˢ (Metric.ball x₀ R \ Ω))] 0) :
    ∃ hbig : ℝ → Lp ℝ 2
      (volume.restrict (Ω ∩ Metric.ball x₀ (7 * R / 8))),
      ∃ hsmall : ℝ → Lp ℝ 2
        (volume.restrict (Ω ∩ Metric.ball x₀ (R / 2))),
        ContinuousOn hbig (Icc a b) ∧
        (∀ᵐ t ∂volume.restrict (Ioo a b),
          (hbig t : Space d → ℝ) =ᵐ[
            volume.restrict (Ω ∩ Metric.ball x₀ (7 * R / 8))]
            (fun x => ballCutoff x₀ R hR x * u (t, x))) ∧
        ContinuousOn hsmall (Icc a b) ∧
        (∀ᵐ t ∂volume.restrict (Ioo a b),
          (hsmall t : Space d → ℝ) =ᵐ[
            volume.restrict (Ω ∩ Metric.ball x₀ (R / 2))]
            (fun x => u (t, x))) ∧
        ∀ t, ‖hsmall t‖ ≤ ‖hbig t‖ := by
  let I : Set ℝ := Ioo a b
  let D : Set (Space d) := Ω ∩ Metric.ball x₀ R
  let E : Set (Space d) := Ω ∩ Metric.ball x₀ (7 * R / 8)
  have hE : IsOpen E := hΩ.inter Metric.isOpen_ball
  have hbE : Bornology.IsBounded E := Metric.isBounded_ball.subset inter_subset_right
  have hED : E ⊆ D := by
    intro x hx
    refine ⟨hx.1, Metric.ball_subset_ball ?_ hx.2⟩
    nlinarith [hR]
  let exactNormedAddCommGroup : NormedAddCommGroup (HsZero d s E) := inferInstance
  let exactInnerProductSpaceHsZero : InnerProductSpace ℝ (HsZero d s E) := inferInstance
  let T : HilbertTriple (HsZero d s E) (Lp ℝ 2 (volume.restrict E)) :=
    energyTriple hd s hs0 hs1 E hE
  let A : MeasurableEnergyForm T :=
    kernelEnergyForm hd hs0 hs1 E hE hbE hK hlambda hLambda
  have hlocal := publicWeak_ballCutoff_tensor_equation_exactRadius
    hd hs0 hs1 Ω hΩ x₀ hR hK hlambda hLambda hu hzero
  let W : Lp (HsZero d s E) 2 (volume.restrict I) := Classical.choose hlocal
  have hlocal₁ := Classical.choose_spec hlocal
  let G : Lp (HsZero d s E →L[ℝ] ℝ) 2 (volume.restrict I) :=
    Classical.choose hlocal₁
  have hlocal₂ := Classical.choose_spec hlocal₁
  let k : ℝ → Lp ℝ 2 (volume.restrict E) := Classical.choose hlocal₂
  have hlocalData := Classical.choose_spec hlocal₂
  have hW : ∀ᵐ t ∂volume.restrict I,
      (Hs.toL2 s ((W : ℝ → HsZero d s E) t : Hs d s) : Space d → ℝ)
        =ᵐ[volume] (fun x => ballCutoff x₀ R hR x * u (t, x)) :=
    hlocalData.1
  have hk : Integrable k (volume.restrict I) := hlocalData.2.2.1
  have hraw := hlocalData.2.2.2.2.2.2
  have hrawCommon :
      ∀ (ζ : ℝ → ℝ), ContDiff ℝ (↑(⊤ : ℕ∞)) ζ → HasCompactSupport ζ →
        tsupport ζ ⊆ I → ∀ v : HsZero d s E,
        -(∫ t in I, deriv ζ t * T.pivot (T.inclusion (W t)) v) +
          (∫ t in I, ζ t * A.formOperator t (W t) v) =
          (∫ t in I, ζ t * (G : ℝ → HsZero d s E →L[ℝ] ℝ) t v) +
            ∫ t in I, ζ t * T.pivot (k t) v := by
    intro ζ hζ hc hζI v
    have hEq := hraw ζ hζ hc hζI v
    have hsource :
        (∫ t in I, ζ t * ∫ x in E,
          (ballCutoff x₀ R hR x * (0 : SpaceTime d → ℝ) (t, x)) *
            energyTestRep v x) = 0 := by
      simp only [Pi.zero_apply, mul_zero, zero_mul, integral_zero]
    exact regionalTrace_zeroSource_cancel _ _ _ hEq hsource
  have huOriginal : AEStronglyMeasurable u (volume.restrict (I ×ˢ D)) :=
    hu.2.2.2.1.mono_measure
      (Measure.restrict_mono (prod_mono_right (subset_univ D)) le_rfl)
  have huBound : mixedLpNorm ∞ 2 I D u < ∞ := hu.2.2.2.2.2.1
  have hM := ballCutoff_energy_pivot_bound hE.measurableSet hED
    x₀ R hR W u hW huOriginal huBound
  have htraceResult :
      ∃ h : ℝ → Lp ℝ 2 (volume.restrict E),
        ContinuousOn h (Icc a b) ∧
          h =ᵐ[volume.restrict I]
            (fun t => T.inclusion ((W : ℝ → HsZero d s E) t)) :=
    energy_timeTrace_of_common_tensorEquation T A a b hab W G k hk hrawCommon
      (mixedLpNorm ∞ 2 I D u).toReal hM
  let hbig : ℝ → Lp ℝ 2 (volume.restrict E) := Classical.choose htraceResult
  have hbigSpec := Classical.choose_spec htraceResult
  have hbigRep : ∀ᵐ t ∂volume.restrict I,
      (hbig t : Space d → ℝ) =ᵐ[volume.restrict E]
        (fun x => ballCutoff x₀ R hR x * u (t, x)) := by
    filter_upwards [hbigSpec.2, hW] with t htbig hwt
    have hbigValue : hbig t = HsZero.toL2Domain s E
        ((W : ℝ → HsZero d s E) t) := htbig
    have hrestricted :
        (HsZero.toL2Domain s E ((W : ℝ → HsZero d s E) t) : Space d → ℝ)
          =ᵐ[volume.restrict E]
            (fun x => ballCutoff x₀ R hR x * u (t, x)) :=
      (LpToLpRestrictCLM_coeFn ℝ E
        (Hs.toL2 s ((W : ℝ → HsZero d s E) t : Hs d s))).trans
          (ae_restrict_of_ae hwt)
    have hvalueCoe :
        (hbig t : Space d → ℝ) =
          (HsZero.toL2Domain s E ((W : ℝ → HsZero d s E) t) : Space d → ℝ) :=
      congrArg (fun z : Lp ℝ 2 (volume.restrict E) => (z : Space d → ℝ)) hbigValue
    exact (Filter.EventuallyEq.of_eq hvalueCoe).trans hrestricted
  obtain ⟨hsmall, hsmallCont, hsmallRep, hsmallBound⟩ :=
    regional_ballCutoff_trace_restrict Ω hΩ x₀ hR u hbig hbigSpec.1 hbigRep
  exact ⟨hbig, hsmall, hbigSpec.1, hbigRep, hsmallCont, hsmallRep, hsmallBound⟩

end MathLeanDirichletHeatKernelBounds.Internal.Variational
