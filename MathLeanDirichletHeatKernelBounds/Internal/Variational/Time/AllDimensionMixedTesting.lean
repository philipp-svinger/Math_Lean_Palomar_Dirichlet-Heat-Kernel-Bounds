/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Evolution.AllDimensionMixedIntervalSolver
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.TensorRepresentatives
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.PublicMixedUniqueness
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.Trace

/-! An all-dimension continuous H trace for arbitrary paths satisfying strict mixed tensor
equations. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set Filter
open MathLeanDirichletHeatKernelBounds.Internal
open scoped Topology ENNReal InnerProductSpace

private theorem allDimensionMixedTesting_trace_add_difference
    {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : HilbertTriple V H) (a b : ℝ)
    (u w : Lp V 2 (volume.restrict (Ioo a b)))
    (h z : ℝ → H) (hh : ContinuousOn h (Icc a b)) (hz : ContinuousOn z (Icc a b))
    (hw : h =ᵐ[volume.restrict (Ioo a b)] (fun t => T.inclusion (w t)))
    (hdiff : z =ᵐ[volume.restrict (Ioo a b)]
      (fun t => T.inclusion ((u - w : Lp V 2 (volume.restrict (Ioo a b))) t))) :
    ∃ Htrace : ℝ → H, ContinuousOn Htrace (Icc a b) ∧
      Htrace =ᵐ[volume.restrict (Ioo a b)] (fun t => T.inclusion (u t)) := by
  refine ⟨fun t => z t + h t, hz.add hh, ?_⟩
  filter_upwards [hdiff, hw, Lp.coeFn_sub u w] with t ht hw₀ hsub
  rw [ht, hw₀, hsub, Pi.sub_apply, map_sub, sub_add_cancel]

/-- In every positive dimension, an arbitrary L²V path satisfying the strict
mixed-source tensor equation has a continuous H trace on the closed interval.
A comparison path is constructed with the same actual forcing; only their
difference is assigned an L²V* derivative. This trace result gives no initial
value or energy identity for the supplied path. -/
theorem all_dimension_mixed_energy_timeTrace_of_strict_tensorEquation
    {d : ℕ} {s : ℝ} (hs : 0 < s ∧ s < 1) (hdNat : 0 < d)
    (q r : ℝ≥0∞) (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hgap : 2 * s * invExponent q + (d : ℝ) * invExponent r < 2 * s)
    (a b : ℝ) (hab : a < b) (D : Set (Space d))
    (hD : IsOpen D) (hbD : Bornology.IsBounded D) :
    letI : NormedAddCommGroup (HsZero d s D) := inferInstance
    letI : InnerProductSpace ℝ (HsZero d s D) := inferInstance
    ∀ (T : HilbertTriple (HsZero d s D) (Lp ℝ 2 (volume.restrict D)))
      (A : MeasurableEnergyForm T) (_hT : T.inclusion = HsZero.toL2DomainCLM s D)
      (f : SpaceTime d → ℝ)
      (_hf : AEStronglyMeasurable f (volume.restrict (Ioo a b ×ˢ D)))
      (_hN : mixedLpNorm q r (Ioo a b) D f < ∞)
      (F₀ : Lp (HsZero d s D →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b)))
      (k : ℝ → Lp ℝ 2 (volume.restrict D))
      (_hk : Integrable k (volume.restrict (Ioo a b)))
      (u : Lp (HsZero d s D) 2 (volume.restrict (Ioo a b))),
    (∀ (η : ℝ → ℝ) (_hη : ContDiff ℝ (↑(⊤ : ℕ∞)) η)
      (_hc : HasCompactSupport η), tsupport η ⊆ Ioo a b → ∀ v : HsZero d s D,
      -(∫ t in Ioo a b,
          deriv η t * T.pivot (T.inclusion ((u : ℝ → HsZero d s D) t)) v) +
        (∫ t in Ioo a b,
          η t * A.formOperator t ((u : ℝ → HsZero d s D) t) v) =
        (∫ t in Ioo a b, η t * F₀ t v) +
          (∫ t in Ioo a b, η t * T.pivot (k t) v) +
          (∫ t in Ioo a b, η t * ∫ x in D, f (t, x) * energyTestRep v x)) →
    ∃ h : ℝ → Lp ℝ 2 (volume.restrict D),
      ContinuousOn h (Icc a b) ∧
      h =ᵐ[volume.restrict (Ioo a b)]
        (fun t => T.inclusion ((u : ℝ → HsZero d s D) t)) := by
  let canonicalHsZeroNormed : NormedAddCommGroup (HsZero d s D) := inferInstance
  let canonicalHsZeroInner : InnerProductSpace ℝ (HsZero d s D) := inferInstance
  intro T A hT f hf hN F₀ k hk u hEq
  have hconstruction := all_dimension_mixedSource_exists_tensor_solution_interval hs hdNat q r hq
    hr hgap
  have hgeometry := (Classical.choose_spec hconstruction).2
  have hRdata := hgeometry a b hab D hD.measurableSet hbD
  have hforData := (Classical.choose_spec hRdata).2.2.2
  have hcomparison := hforData T A hT f hf hN F₀ k hk
    (0 : Lp ℝ 2 (volume.restrict D))
  let w : Lp (HsZero d s D) 2 (volume.restrict (Ioo a b)) := Classical.choose hcomparison
  have hw := Classical.choose_spec hcomparison
  let hstar : ℝ → Lp ℝ 2 (volume.restrict D) := Classical.choose hw
  have hh := Classical.choose_spec hw
  let F : ParabolicEnergy d s D (Ioo a b) →L[ℝ] ℝ := Classical.choose hh
  have hp := Classical.choose_spec hh
  have hcont : ContinuousOn hstar (Icc a b) := hp.2.1
  have hcompat : hstar =ᵐ[volume.restrict (Ioo a b)]
      (fun t => T.inclusion ((w : ℝ → HsZero d s D) t)) := hp.2.2.1
  have hpair := hp.2.2.2.2.1
  have heqstar := hp.2.2.2.2.2
  have hEqSame : ∀ (η : ℝ → ℝ), ContDiff ℝ (↑(⊤ : ℕ∞)) η →
      HasCompactSupport η → tsupport η ⊆ Ioo a b → ∀ v : HsZero d s D,
      -(∫ t in Ioo a b,
          deriv η t * T.pivot (T.inclusion ((u : ℝ → HsZero d s D) t)) v) +
        (∫ t in Ioo a b, η t * A.formOperator t ((u : ℝ → HsZero d s D) t) v) =
      -(∫ t in Ioo a b,
          deriv η t * T.pivot (T.inclusion ((w : ℝ → HsZero d s D) t)) v) +
        (∫ t in Ioo a b, η t * A.formOperator t ((w : ℝ → HsZero d s D) t) v) := by
    intro η hη hc hηI v
    have hsource := parabolicEnergy_smoothTensor_source_eq hD.measurableSet F f hpair
      v η hη.continuous hc
    have hstarEq := heqstar η hη hc hηI v
    have hstarRaw := hstarEq.trans (congrArg
      (fun c : ℝ => (∫ t in Ioo a b, η t * F₀ t v) +
        (∫ t in Ioo a b, η t * T.pivot (k t) v) + c) hsource)
    exact (hEq η hη hc hηI v).trans hstarRaw.symm
  have hdiff := tensor_difference_hasEnergyTimeDerivative T A a b u w hEqSame
  let gdiff : Lp (HsZero d s D →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b)) :=
    -A.timeAction (volume.restrict (Ioo a b)) (u - w)
  have htrace := energy_timeTrace_ae T a b hab (u - w) gdiff hdiff
  let z : ℝ → Lp ℝ 2 (volume.restrict D) := Classical.choose htrace
  have hz := Classical.choose_spec htrace
  exact allDimensionMixedTesting_trace_add_difference T a b u w hstar z hcont hz.1 hcompat hz.2

end MathLeanDirichletHeatKernelBounds.Internal.Variational
