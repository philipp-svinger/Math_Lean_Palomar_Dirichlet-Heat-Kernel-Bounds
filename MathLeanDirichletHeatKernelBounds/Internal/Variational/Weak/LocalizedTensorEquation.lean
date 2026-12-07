/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.NearCutoffSource
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.BallCutoffFarSource
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.LocalEnergyTailSections
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.PublicCutoffTesting
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Hilbert.KernelForms
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.MixedL2Embedding

/-! The actual raw tensor equation for a ball-localized public weak solution.

The energy path and both commutator sources are constructed from the original
public data. The mixed forcing remains as its physical scalar integral. This
module makes no derivative, trace, or reconstructed public-solution claim.
-/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ENNReal InnerProductSpace

private theorem localized_tensor_scalar_algebra (p A G k f : ℝ)
    (h : -p + (A - G - k) = f) : -p + A = G + k + f := by
  linarith only [h]

private theorem localized_tensor_commutator_algebra (A a G k : ℝ)
    (h : A - a = G + k) : a = A - G - k := by
  linarith only [h]

/-- Scalar integration of a represented commutator. Only the three separated
weighted terms need integrability; no whole-time unweighted commutator
integrability is used. -/
private theorem localized_tensor_integral_algebra
    (μ : Measure ℝ) (ζ a A G k : ℝ → ℝ) (p f : ℝ)
    (hA : Integrable (fun t => ζ t * A t) μ)
    (hG : Integrable (fun t => ζ t * G t) μ)
    (hk : Integrable (fun t => ζ t * k t) μ)
    (ha : a =ᵐ[μ] (fun t => A t - G t - k t))
    (heq : -p + (∫ t, ζ t * a t ∂μ) = f) :
    -p + (∫ t, ζ t * A t ∂μ) =
      (∫ t, ζ t * G t ∂μ) + (∫ t, ζ t * k t ∂μ) + f := by
  have hpoint : (fun t => ζ t * a t) =ᵐ[μ]
      (fun t => (ζ t * A t - ζ t * G t) - ζ t * k t) := by
    filter_upwards [ha] with t ht
    rw [ht, mul_sub, mul_sub]
  have hint : (∫ t, ζ t * a t ∂μ) =
      (∫ t, ζ t * A t ∂μ) - (∫ t, ζ t * G t ∂μ) -
        (∫ t, ζ t * k t ∂μ) := by
    have h₁ : (∫ t, ζ t * A t - ζ t * G t - ζ t * k t ∂μ) =
        (∫ t, ζ t * A t - ζ t * G t ∂μ) - ∫ t, ζ t * k t ∂μ := by
      simpa only [Pi.sub_apply] using integral_sub (hA.sub hG) hk
    have h₂ : (∫ t, ζ t * A t - ζ t * G t ∂μ) =
        (∫ t, ζ t * A t ∂μ) - ∫ t, ζ t * G t ∂μ := by
      simpa only [Pi.sub_apply] using integral_sub hA hG
    exact (integral_congr_ae hpoint).trans
      (h₁.trans (congrArg (fun z : ℝ => z - ∫ t, ζ t * k t ∂μ) h₂))
  exact localized_tensor_scalar_algebra _ _ _ _ _ (hint ▸ heq)

private theorem localized_tensor_integrable_terms
    {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : HilbertTriple V H) (A : MeasurableEnergyForm T) (I : Set ℝ)
    (W : Lp V 2 (volume.restrict I))
    (G : Lp (V →L[ℝ] ℝ) 2 (volume.restrict I))
    (k : ℝ → H) (hk : Integrable k (volume.restrict I))
    (ζ : ℝ → ℝ) (hζ : ContDiff ℝ (↑(⊤ : ℕ∞)) ζ) (hζc : HasCompactSupport ζ) (v : V) :
    Integrable (fun t => ζ t * A.formOperator t ((W : ℝ → V) t) v)
        (volume.restrict I) ∧
    Integrable (fun t => ζ t * (G : ℝ → V →L[ℝ] ℝ) t v)
        (volume.restrict I) ∧
    Integrable (fun t => ζ t * T.pivot (k t) v) (volume.restrict I) := by
  let μ := volume.restrict I
  let E : (V →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ v
  have hζ₂ : MemLp ζ 2 μ :=
    (hζ.continuous.memLp_of_hasCompactSupport hζc).mono_measure
      Measure.restrict_le_self
  have hζTop : MemLp ζ ⊤ μ :=
    hζ.continuous.memLp_top_of_hasCompactSupport hζc μ
  have hi (P : Lp (V →L[ℝ] ℝ) 2 μ) :
      Integrable (fun t => ζ t * (P : ℝ → V →L[ℝ] ℝ) t v) μ :=
    memLp_one_iff_integrable.mp (hζ₂.mul (E.comp_memLp' (Lp.memLp P)))
  have hform : (fun t => ζ t * (A.timeAction μ W) t v) =ᵐ[μ]
      (fun t => ζ t * A.formOperator t ((W : ℝ → V) t) v) := by
    filter_upwards [A.timeAction_apply_ae W] with t ht
    exact congrArg (fun L : V →L[ℝ] ℝ => ζ t * L v) ht
  have hki : Integrable (fun t => (E.comp T.pivotCLM) (k t)) μ :=
    (E.comp T.pivotCLM).integrable_comp hk
  refine ⟨(hi (A.timeAction μ W)).congr hform, hi G, ?_⟩
  change Integrable (ζ * fun t => (E.comp T.pivotCLM) (k t)) μ
  exact memLp_one_iff_integrable.mp
    (hζTop.mul (memLp_one_iff_integrable.mpr hki))

/-- Construct the actual localized energy path and near/far sources, and
derive their raw tensor equation from the original public weak equation.

The far constant depends only on spatial geometry, dimension and order; its
definition is selected before any interval, kernel or solution data. The near
estimate retains the fixed geometric multiplier norm. No mixed exponent
premise, global energy of `u`, derivative, or trace is assumed.
-/
theorem publicWeak_ballCutoff_tensor_equation
    {d : ℕ} (hd : 0 < d) {s lambda Lambda : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1)
    {a b : ℝ} {D₀ U Ω : Set (Space d)}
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
    let I : Set ℝ := Ioo a b
    let N : Set (Space d) := Metric.ball x₀ (2 * R)
    let D₁ : Set (Space d) := Ω ∩ Metric.ball x₀ R
    let hD₁ : IsOpen D₁ := hΩ.inter Metric.isOpen_ball
    let hbD₁ : Bornology.IsBounded D₁ := Metric.isBounded_ball.subset inter_subset_right
    letI : NormedAddCommGroup (HsZero d s D₁) := inferInstance
    letI : InnerProductSpace ℝ (HsZero d s D₁) := inferInstance
    let T : HilbertTriple (HsZero d s D₁) (Lp ℝ 2 (volume.restrict D₁)) :=
      energyTriple hd s hs0 hs1 D₁ hD₁
    let A : MeasurableEnergyForm T :=
      kernelEnergyForm hd hs0 hs1 D₁ hD₁ hbD₁ hK hlambda hLambda
    let C := (ballCutoff_farSource hd s hs0 D₁ hD₁.measurableSet
      x₀ R hR inter_subset_right).choose
    ∃ (W : Lp (HsZero d s D₁) 2 (volume.restrict I))
      (G : Lp (HsZero d s D₁ →L[ℝ] ℝ) 2 (volume.restrict I))
      (k : ℝ → Lp ℝ 2 (volume.restrict D₁)),
      (∀ᵐ t ∂volume.restrict I,
        (Hs.toL2 s ((W : ℝ → HsZero d s D₁) t : Hs d s) : Space d → ℝ)
          =ᵐ[volume] (fun x => ballCutoff x₀ R hR x * u (t, x))) ∧
      (∀ᵐ t ∂volume.restrict I,
        (∀ v : HsZero d s D₁,
          (G : ℝ → HsZero d s D₁ →L[ℝ] ℝ) t v =
            localInteractionPair K t N N
              (fun x => ballCutoff x₀ R hR x * u (t, x)) (energyTestRep v) -
            localInteractionPair K t N N (fun x => u (t, x))
              (fun x => ballCutoff x₀ R hR x * energyTestRep v x)) ∧
        ‖(G : ℝ → HsZero d s D₁ →L[ℝ] ℝ) t‖ ≤ (Lambda / 2) *
          ((fractionalEnergy s N N
              (fun x => ballCutoff x₀ R hR x * u (t, x))).toReal ^ (1 / 2 : ℝ) +
            ‖ballCutoffHsCLM hd hs0 hs1 x₀ R hR‖ *
              (fractionalEnergy s N N (fun x => u (t, x))).toReal ^ (1 / 2 : ℝ))) ∧
      Integrable k (volume.restrict I) ∧
      (∀ᵐ t ∂volume.restrict I,
        (k t : Space d → ℝ) =ᵐ[volume.restrict D₁]
          (fun x => separatedTailSource K N (ballCutoff x₀ R hR) u t x)) ∧
      (∀ᵐ t ∂volume.restrict I,
        ‖k t‖ ≤ C * Lambda * Real.sqrt (volume D₁).toReal *
          (weightedTailNorm s (fun y => u (t, y))).toReal) ∧
      ((∫ t in I, ‖k t‖) ≤ C * Lambda * Real.sqrt (volume D₁).toReal *
        (∫ t in I, (weightedTailNorm s (fun y => u (t, y))).toReal)) ∧
      ∀ (ζ : ℝ → ℝ), ContDiff ℝ (↑(⊤ : ℕ∞)) ζ → HasCompactSupport ζ →
        tsupport ζ ⊆ I → ∀ v : HsZero d s D₁,
        -(∫ t in I, deriv ζ t *
            T.pivot (T.inclusion ((W : ℝ → HsZero d s D₁) t)) v) +
          (∫ t in I, ζ t * A.formOperator t ((W : ℝ → HsZero d s D₁) t) v) =
          (∫ t in I, ζ t * (G : ℝ → HsZero d s D₁ →L[ℝ] ℝ) t v) +
            (∫ t in I, ζ t * T.pivot (k t) v) +
            (∫ t in I, ζ t * ∫ x in D₁,
              (ballCutoff x₀ R hR x * f (t, x)) * energyTestRep v x) := by
  let I : Set ℝ := Ioo a b
  let N : Set (Space d) := Metric.ball x₀ (2 * R)
  let D : Set (Space d) := Ω ∩ Metric.ball x₀ R
  have hD : IsOpen D := hΩ.inter Metric.isOpen_ball
  have hbD : Bornology.IsBounded D := Metric.isBounded_ball.subset inter_subset_right
  let exactNormedAddCommGroup : NormedAddCommGroup (HsZero d s D) := inferInstance
  let exactInnerProductSpaceHsZero : InnerProductSpace ℝ (HsZero d s D) := inferInstance
  let T : HilbertTriple (HsZero d s D) (Lp ℝ 2 (volume.restrict D)) :=
    energyTriple hd s hs0 hs1 D hD
  let A : MeasurableEnergyForm T :=
    kernelEnergyForm hd hs0 hs1 D hD hbD hK hlambda hLambda
  have hum : AEStronglyMeasurable u (volume.restrict (I ×ˢ univ)) := hu.2.2.2.1
  have htail : (∫⁻ t in I, weightedTailNorm s (fun x => u (t, x))) < ∞ :=
    hu.2.2.2.2.2.2.2.2.1
  have humD : AEStronglyMeasurable u (volume.restrict (I ×ˢ D₀)) :=
    hum.mono_measure (Measure.restrict_mono (prod_mono_right (subset_univ D₀)) le_rfl)
  have hL2 : MemLp u 2 (volume.restrict (I ×ˢ D₀)) :=
    memLp_two_of_finite_mixedLpNorm 2 2 le_rfl le_rfl I measure_Ioo_lt_top
      D₀ hu.2.2.1.measure_lt_top u humD hu.2.2.2.2.2.2.1
  have hnearData := ballCutoff_nearSource_of_localZero hd hs0 hs1
    hu.2.1.measurableSet hU.measurableSet hΩ.measurableSet x₀ hR hNU hΩN
    u hum hL2 hE hzero K hK hlambda hLambda
  let W : Lp (HsZero d s D) 2 (volume.restrict I) := Classical.choose hnearData
  have hnearSpec := Classical.choose_spec hnearData
  have hW := hnearSpec.1
  let G : Lp (HsZero d s D →L[ℝ] ℝ) 2 (volume.restrict I) :=
    Classical.choose hnearSpec.2
  have hG := Classical.choose_spec hnearSpec.2
  have hfar := (ballCutoff_farSource hd s hs0 D hD.measurableSet
    x₀ R hR inter_subset_right).choose_spec
  have hfarData := hfar.2 I u K Lambda hK.1
    (hlambda.le.trans hLambda) (fun t x y hxy => (hK.2.2 t x y hxy).2) hum htail
  let k : ℝ → Lp ℝ 2 (volume.restrict D) := Classical.choose hfarData
  have hfarSpec := Classical.choose_spec hfarData
  have hk := hfarSpec.1
  have hkrep := hfarSpec.2.1
  have hkpair := hfarSpec.2.2.1
  have hknorm := hfarSpec.2.2.2.1
  have hkint := hfarSpec.2.2.2.2
  have hsections := localZero_regionalEnergy_tail_ae s I D₀ N U Ω
    hu.2.1.measurableSet Metric.isOpen_ball.measurableSet hNU hΩN
    u hum hL2 hE htail hzero
  have hDB : D ⊆ Metric.ball x₀ R := inter_subset_right
  have hD₀ : D ⊆ D₀ := by
    intro x hx
    apply hΩN
    exact ⟨hx.1, Metric.ball_subset_ball (by linarith only [hR]) hx.2⟩
  refine ⟨W, G, k, hW, hG, hk, hkrep, hknorm, hkint, ?_⟩
  intro ζ hζ hζc hζI v
  have hpivot : (fun t => T.pivot (T.inclusion ((W : ℝ → HsZero d s D) t)) v)
      =ᵐ[volume.restrict I] (fun t => ∫ x in D,
        (ballCutoff x₀ R hR x * u (t, x)) * energyTestRep v x) := by
    filter_upwards [hW] with t ht
    have hrep : (HsZero.toL2Domain s D ((W : ℝ → HsZero d s D) t) : Space d → ℝ)
        =ᵐ[volume.restrict D] (fun x => ballCutoff x₀ R hR x * u (t, x)) :=
      (LpToLpRestrictCLM_coeFn ℝ D
        (Hs.toL2 s ((W : ℝ → HsZero d s D) t : Hs d s))).trans
          (ae_restrict_of_ae ht)
    exact (domainL2_energyTest_pairing hD.measurableSet
      (HsZero.toL2Domain s D ((W : ℝ → HsZero d s D) t)) _ hrep v).2
  have hphysical : (fun t => energyForm K t (fun x => u (t, x))
      (fun x => ballCutoff x₀ R hR x * energyTestRep v x)) =ᵐ[volume.restrict I]
      (fun t => A.formOperator t ((W : ℝ → HsZero d s D) t) v -
        (G : ℝ → HsZero d s D →L[ℝ] ℝ) t v - T.pivot (k t) v) := by
    filter_upwards [hW, hG, hkpair, hsections] with t hWt hGt hkt hst
    have hcomm := ballCutoff_energy_commutator hd hs0 hs1 hK hlambda hLambda
      t x₀ R hR D hD.measurableSet hDB (fun x => u (t, x))
      hst.1 hst.2.1 hst.2.2 v
    have hcanonical : A.formOperator t ((W : ℝ → HsZero d s D) t) v =
        energyForm K t (fun x => ballCutoff x₀ R hR x * u (t, x))
          (energyTestRep v) :=
      (kernelEnergyForm_apply hd hs0 hs1 D hD hbD hK hlambda hLambda
        t ((W : ℝ → HsZero d s D) t) v).trans
        (energyForm_congr_ae K t hWt (energyTestRep_spec hD.measurableSet v).1.symm)
    have hnear := hGt.1 v
    have hfarPair : T.pivot (k t) v =
        ∫ x in D, ballCutoff x₀ R hR x *
          (∫ y in Nᶜ, u (t, y) * (K t x y).toReal) * energyTestRep v x :=
      (hkt v).2
    have hcomm' : A.formOperator t ((W : ℝ → HsZero d s D) t) v -
        energyForm K t (fun x => u (t, x))
          (fun x => ballCutoff x₀ R hR x * energyTestRep v x) =
        (G : ℝ → HsZero d s D →L[ℝ] ℝ) t v + T.pivot (k t) v := by
      have ha := congrArg (fun z : ℝ => z -
        energyForm K t (fun x => u (t, x))
          (fun x => ballCutoff x₀ R hR x * energyTestRep v x)) hcanonical
      have hsources := congrArg₂ (fun x y : ℝ => x + y) hnear.symm hfarPair.symm
      exact ha.trans (hcomm.2.2.2.trans hsources)
    exact localized_tensor_commutator_algebra _ _ _ _ hcomm'
  have hraw := publicWeak_ballCutoff_tensor_identity hu hD.measurableSet hD₀
    hd hs0 hs1 x₀ hR v ζ hζ hζc hζI
  have hpivotInt : (∫ t in I, deriv ζ t *
      T.pivot (T.inclusion ((W : ℝ → HsZero d s D) t)) v) =
      ∫ t in I, deriv ζ t * ∫ x in D,
        (ballCutoff x₀ R hR x * u (t, x)) * energyTestRep v x := by
    apply integral_congr_ae
    filter_upwards [hpivot] with t ht
    exact congrArg (fun r : ℝ => deriv ζ t * r) ht
  have hi := localized_tensor_integrable_terms T A I W G k hk ζ hζ hζc v
  apply localized_tensor_integral_algebra (volume.restrict I) ζ
    (fun t => energyForm K t (fun x => u (t, x))
      (fun x => ballCutoff x₀ R hR x * energyTestRep v x))
    (fun t => A.formOperator t ((W : ℝ → HsZero d s D) t) v)
    (fun t => (G : ℝ → HsZero d s D →L[ℝ] ℝ) t v)
    (fun t => T.pivot (k t) v) _ _ hi.1 hi.2.1 hi.2.2 hphysical
  rw [hpivotInt]
  exact hraw

end MathLeanDirichletHeatKernelBounds.Internal.Variational

end
