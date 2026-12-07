/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.LocalizedTensorEquation
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.ParabolicEnergy
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.CommonTensorTrace
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.LocalizedDualSource
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.LocalizedPivotBound
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.SpatialTraceRestriction
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.LocalizedMixedForcing

/-! Boundary traces for original represented L²-dual forcing. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ENNReal InnerProductSpace

/-- A buffered public weak solution with represented L²-time dual forcing has
a continuous trace on a smaller boundary domain. The source characterization
is solution-independent and ranges over every represented energy test; no
strict mixed scalar norm or critical Sobolev dimension is required. -/
theorem localizedWeak_dual_timeTrace
    {d : ℕ} {s lambda Lambda : ℝ}
    (hdpos : 0 < d) (hs0 : 0 < s) (hs1 : s < 1)
    {a b : ℝ} (hab : a < b)
    {D₀ U Ω : Set (Space d)}
    (hU : IsOpen U) (hΩ : IsOpen Ω) (x₀ : Space d) {R : ℝ} (hR : 0 < R)
    (hNU : Metric.ball x₀ (2 * R) ⊆ U)
    (hΩN : Ω ∩ Metric.ball x₀ (2 * R) ⊆ D₀)
    {K : Kernel d} (hK : IsEllipticKernel s lambda Lambda K)
    (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda)
    {u f : SpaceTime d → ℝ}
    (hu : IsWeakSolution s K (Ioo a b) D₀ u f)
    (hE : (∫⁻ t in Ioo a b,
      fractionalEnergy s D₀ U (fun x => u (t, x))) < ∞)
    (hzero : u =ᵐ[volume.restrict
      (Ioo a b ×ˢ (Metric.ball x₀ (2 * R) \ Ω))] 0) :
    letI : NormedAddCommGroup (HsZero d s D₀) := inferInstance
    letI : InnerProductSpace ℝ (HsZero d s D₀) := inferInstance
    ∀ (F₀ : Lp (HsZero d s D₀ →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b)))
      (_hsource : ∀ (Z : ParabolicEnergy d s D₀ (Ioo a b)) (φ : SpaceTime d → ℝ),
        ParabolicEnergy.Represents Z φ →
        Integrable (fun z => f z * φ z) (volume.restrict (Ioo a b ×ˢ D₀)) ∧
          (∫ t in Ioo a b, F₀ t ((Z.val.1 : ℝ → HsZero d s D₀) t)) =
            ∫ z in Ioo a b ×ˢ D₀, f z * φ z),
    ∃ hbig : ℝ → Lp ℝ 2 (volume.restrict (Ω ∩ Metric.ball x₀ R)),
      ∃ hsmall : ℝ → Lp ℝ 2
        (volume.restrict (Ω ∩ Metric.ball x₀ (R / 2))),
        ContinuousOn hbig (Icc a b) ∧
        (∀ᵐ t ∂volume.restrict (Ioo a b),
          (hbig t : Space d → ℝ) =ᵐ[volume.restrict (Ω ∩ Metric.ball x₀ R)]
            (fun x => ballCutoff x₀ R hR x * u (t, x))) ∧
        ContinuousOn hsmall (Icc a b) ∧
        (∀ᵐ t ∂volume.restrict (Ioo a b),
          (hsmall t : Space d → ℝ) =ᵐ[
            volume.restrict (Ω ∩ Metric.ball x₀ (R / 2))]
            (fun x => u (t, x))) ∧
        ∀ t, ‖hsmall t‖ ≤ ‖hbig t‖ := by
  let : NormedAddCommGroup (HsZero d s D₀) := inferInstance
  let : InnerProductSpace ℝ (HsZero d s D₀) := inferInstance
  intro F₀ hsource
  let I : Set ℝ := Ioo a b
  let N : Set (Space d) := Metric.ball x₀ (2 * R)
  let D₁ : Set (Space d) := Ω ∩ Metric.ball x₀ R
  have hD₁ : IsOpen D₁ := hΩ.inter Metric.isOpen_ball
  have hbD₁ : Bornology.IsBounded D₁ := Metric.isBounded_ball.subset inter_subset_right
  let exactNormedAddCommGroup : NormedAddCommGroup (HsZero d s D₁) := inferInstance
  let exactInnerProductSpaceHsZero : InnerProductSpace ℝ (HsZero d s D₁) := inferInstance
  let T : HilbertTriple (HsZero d s D₁) (Lp ℝ 2 (volume.restrict D₁)) :=
    energyTriple hdpos s hs0 hs1 D₁ hD₁
  let A : MeasurableEnergyForm T :=
    kernelEnergyForm hdpos hs0 hs1 D₁ hD₁ hbD₁ hK hlambda hLambda
  have hD₁D₀ : D₁ ⊆ D₀ := by
    intro x hx
    apply hΩN
    exact ⟨hx.1, Metric.ball_subset_ball (by linarith only [hR]) hx.2⟩
  have hfOriginal : AEStronglyMeasurable f
      (volume.restrict (I ×ˢ D₀)) := hu.2.2.2.2.1
  have hsourceLocal := representedDual_ballCutoff_source
    hdpos hs0 hs1 hD₁.measurableSet hu.2.1.measurableSet hD₁D₀
    x₀ R hR F₀ f hfOriginal hsource
  let F : Lp (HsZero d s D₁ →L[ℝ] ℝ) 2 (volume.restrict I) :=
    Classical.choose hsourceLocal
  have hFpair := (Classical.choose_spec hsourceLocal).2
  have hlocal := publicWeak_ballCutoff_tensor_equation hdpos hs0 hs1
    hU hΩ x₀ hR hNU hΩN hK hlambda hLambda hu hE hzero
  let W : Lp (HsZero d s D₁) 2 (volume.restrict I) := Classical.choose hlocal
  have hlocal₁ := Classical.choose_spec hlocal
  let G : Lp (HsZero d s D₁ →L[ℝ] ℝ) 2 (volume.restrict I) :=
    Classical.choose hlocal₁
  have hlocal₂ := Classical.choose_spec hlocal₁
  let k : ℝ → Lp ℝ 2 (volume.restrict D₁) := Classical.choose hlocal₂
  have hlocalData := Classical.choose_spec hlocal₂
  have hW : ∀ᵐ t ∂volume.restrict I,
      (Hs.toL2 s ((W : ℝ → HsZero d s D₁) t : Hs d s) : Space d → ℝ)
        =ᵐ[volume] (fun x => ballCutoff x₀ R hR x * u (t, x)) :=
    hlocalData.1
  have hk : Integrable k (volume.restrict I) := hlocalData.2.2.1
  have hraw :
      ∀ (ζ : ℝ → ℝ), ContDiff ℝ (↑(⊤ : ℕ∞)) ζ → HasCompactSupport ζ →
        tsupport ζ ⊆ I → ∀ v : HsZero d s D₁,
        -(∫ t in I, deriv ζ t *
            T.pivot (T.inclusion ((W : ℝ → HsZero d s D₁) t)) v) +
          (∫ t in I, ζ t *
            A.formOperator t ((W : ℝ → HsZero d s D₁) t) v) =
          (∫ t in I, ζ t * (G : ℝ → HsZero d s D₁ →L[ℝ] ℝ) t v) +
            (∫ t in I, ζ t * T.pivot (k t) v) +
            (∫ t in I, ζ t * ∫ x in D₁,
              (ballCutoff x₀ R hR x * f (t, x)) * energyTestRep v x) :=
    hlocalData.2.2.2.2.2.2
  have huOriginal : AEStronglyMeasurable u (volume.restrict (I ×ˢ D₀)) :=
    hu.2.2.2.1.mono_measure
      (Measure.restrict_mono (Set.prod_mono (Subset.refl I) (subset_univ D₀)) le_rfl)
  have huBound : mixedLpNorm ∞ 2 I D₀ u < ∞ := hu.2.2.2.2.2.1
  have hM := ballCutoff_energy_pivot_bound hD₁.measurableSet hD₁D₀
    x₀ R hR W u hW huOriginal huBound
  have hrawCommon :
      ∀ (ζ : ℝ → ℝ), ContDiff ℝ (↑(⊤ : ℕ∞)) ζ → HasCompactSupport ζ →
        tsupport ζ ⊆ I → ∀ v : HsZero d s D₁,
        -(∫ t in I, deriv ζ t * T.pivot (T.inclusion (W t)) v) +
          (∫ t in I, ζ t * A.formOperator t (W t) v) =
          (∫ t in I, ζ t * (G + F) t v) +
            ∫ t in I, ζ t * T.pivot (k t) v := by
    intro ζ hζ hc hI v
    have he := hraw ζ hζ hc hI v
    have hf := hFpair ζ hζ.continuous hc v
    have ha := dualSource_add_tensor I G F ζ hζ.continuous hc v
    linarith only [he, hf, ha]
  have htraceResult :
      ∃ h : ℝ → Lp ℝ 2 (volume.restrict D₁),
        ContinuousOn h (Icc a b) ∧
          h =ᵐ[volume.restrict I] (fun t => T.inclusion (W t)) :=
    energy_timeTrace_of_common_tensorEquation T A a b hab W (G + F) k hk
      hrawCommon (mixedLpNorm ∞ 2 I D₀ u).toReal hM
  let hbig : ℝ → Lp ℝ 2 (volume.restrict D₁) :=
    Classical.choose htraceResult
  have hbigSpec :
      ContinuousOn hbig (Icc a b) ∧
        hbig =ᵐ[volume.restrict I]
          (fun t => T.inclusion ((W : ℝ → HsZero d s D₁) t)) :=
    Classical.choose_spec htraceResult
  have hbigRep : ∀ᵐ t ∂volume.restrict I,
      (hbig t : Space d → ℝ) =ᵐ[volume.restrict D₁]
        (fun x => ballCutoff x₀ R hR x * u (t, x)) := by
    filter_upwards [hbigSpec.2, hW] with t htbig hwt
    have hbigValue : hbig t = HsZero.toL2Domain s D₁
        ((W : ℝ → HsZero d s D₁) t) := by
      exact htbig
    have hrestricted :
        (HsZero.toL2Domain s D₁ ((W : ℝ → HsZero d s D₁) t) : Space d → ℝ)
          =ᵐ[volume.restrict D₁]
            (fun x => ballCutoff x₀ R hR x * u (t, x)) :=
      (LpToLpRestrictCLM_coeFn ℝ D₁
        (Hs.toL2 s ((W : ℝ → HsZero d s D₁) t : Hs d s))).trans
          (ae_restrict_of_ae hwt)
    have hvalueCoe :
        (hbig t : Space d → ℝ) =
          (HsZero.toL2Domain s D₁ ((W : ℝ → HsZero d s D₁) t) : Space d → ℝ) :=
      congrArg (fun z : Lp ℝ 2 (volume.restrict D₁) => (z : Space d → ℝ)) hbigValue
    exact (Filter.EventuallyEq.of_eq hvalueCoe).trans hrestricted
  have hsmallExists := ballCutoff_trace_restrict Ω hΩ.measurableSet x₀ R hR
    I (Icc a b) u hbig hbigSpec.1 hbigRep
  let hsmall : ℝ → Lp ℝ 2
      (volume.restrict (Ω ∩ Metric.ball x₀ (R / 2))) :=
    Classical.choose hsmallExists
  have hsmallSpec :
      ContinuousOn hsmall (Icc a b) ∧
        (∀ᵐ t ∂volume.restrict I,
          (hsmall t : Space d → ℝ) =ᵐ[
            volume.restrict (Ω ∩ Metric.ball x₀ (R / 2))]
            (fun x => u (t, x))) ∧
        ∀ t, ‖hsmall t‖ ≤ ‖hbig t‖ :=
    Classical.choose_spec hsmallExists
  exact ⟨hbig, hsmall, hbigSpec.1, hbigRep, hsmallSpec.1,
    hsmallSpec.2.1, hsmallSpec.2.2⟩

end MathLeanDirichletHeatKernelBounds.Internal.Variational
