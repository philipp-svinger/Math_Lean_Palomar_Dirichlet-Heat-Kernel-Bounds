/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.BallCutoffRegionalTensorEquation
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.BallCutoffRegionalTrace
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.BallCutoffRegionalLevelData

import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.BallCutoffRegionalLevelTensorSupport

/-! The physical exact-radius tensor equation for a localized homogeneous level.

The level is the actual cutoff `ξ_R (u - κ)`. Its exterior values are
nonpositive and need not vanish. The constant-lift form action, continuous
trace, near correction, and far source are all constructed from the original
zero-source weak solution. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ENNReal InnerProductSpace

private theorem homogeneousLevel_zero_source_cancel
    (lhs rhs source : ℝ) (heq : lhs = rhs + source)
    (hzero : source = 0) : lhs = rhs := by
  exact heq.trans ((congrArg (fun z : ℝ => rhs + z) hzero).trans (add_zero rhs))

/-- The actual homogeneous tensor equation for the physical localized level
`w = ξ_R (u - κ)` on `Ω ∩ B(x₀,7R/8)`. The trace is shifted from the continuous
trace of `ξ_R u`, and the equation retains the exact-radius regional near and
far corrections together with the form action of `-κξ_R`. -/
theorem publicWeak_zero_ballCutoff_level_tensor_equation_exactRadius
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
      (Ioo a b ×ˢ (Metric.ball x₀ R \ Ω))] 0)
    (κ : ℝ) (hκ : 0 ≤ κ) :
    let I : Set ℝ := Ioo a b
    let E : Set (Space d) := Ω ∩ Metric.ball x₀ (7 * R / 8)
    let w : SpaceTime d → ℝ := fun z =>
      ballCutoff x₀ R hR z.2 * (u z - κ)
    ∃ (Gnear : Lp (HsZero d s E →L[ℝ] ℝ) 2 (volume.restrict I))
      (Bκ : Lp (HsZero d s E →L[ℝ] ℝ) 2 (volume.restrict I))
      (kfar : ℝ → Lp ℝ 2 (volume.restrict E))
      (hlevel : ℝ → Lp ℝ 2 (volume.restrict E)),
      w ≤ᵐ[volume.restrict (I ×ˢ
        (Metric.ball x₀ R \ Ω))] 0 ∧
      ContinuousOn hlevel (Icc a b) ∧
      (∀ᵐ t ∂volume.restrict I,
        (hlevel t : Space d → ℝ) =ᵐ[volume.restrict E]
          (fun x => ballCutoff x₀ R hR x * (u (t, x) - κ))) ∧
      (∀ᵐ t ∂volume.restrict I,
        (positivePartL2 (hlevel t) : Space d → ℝ) =ᵐ[
          volume.restrict E]
          (fun x => ballCutoff x₀ R hR x * levelPositivePart κ (u (t, x)))) ∧
      Integrable kfar (volume.restrict I) ∧
      (∀ᵐ t ∂volume.restrict I, ∀ v : HsZero d s E,
        Gnear t v = localInteractionPair K t (Metric.ball x₀ R)
          (Metric.ball x₀ R)
          (fun x => ballCutoff x₀ R hR x * u (t, x)) (energyTestRep v) -
          localInteractionPair K t (Metric.ball x₀ R) (Metric.ball x₀ R)
            (fun x => u (t, x))
            (fun x => ballCutoff x₀ R hR x * energyTestRep v x)) ∧
      (∀ᵐ t ∂volume.restrict I,
        (kfar t : Space d → ℝ) =ᵐ[volume.restrict E]
          (fun x => separatedTailSource K (Metric.ball x₀ R)
            (ballCutoff x₀ R hR) u t x)) ∧
      (∀ᵐ t ∂volume.restrict I, ∀ v : HsZero d s E,
        IntegrableOn
          (fun x => separatedTailSource K (Metric.ball x₀ R)
            (ballCutoff x₀ R hR) u t x * energyTestRep v x) E volume ∧
        (energyTriple hd s hs0 hs1 E (hΩ.inter Metric.isOpen_ball)).pivot
            (kfar t) v =
          ∫ x in E, separatedTailSource K (Metric.ball x₀ R)
            (ballCutoff x₀ R hR) u t x * energyTestRep v x) ∧
      (∀ᵐ t ∂volume.restrict I, ∀ v : HsZero d s E,
        Bκ t v = energyForm K t
          (fun x => ballCutoff x₀ R hR x * (0 - κ))
          (Hs.toL2 s (v : Hs d s))) ∧
      (∀ᵐ t ∂volume.restrict I, ∀ v : HsZero d s E,
        Integrable (energyIntegrand K t
          (fun x => ballCutoff x₀ R hR x * (0 - κ))
          (Hs.toL2 s (v : Hs d s))) volume) ∧
      (∀ᵐ t ∂volume.restrict I, ∀ v : HsZero d s E,
        Integrable (energyIntegrand K t
          (fun x => w (t, x)) (energyTestRep v)) volume) ∧
      ∀ (η : ℝ → ℝ), ContDiff ℝ (↑(⊤ : ℕ∞)) η → HasCompactSupport η →
        tsupport η ⊆ I → ∀ v : HsZero d s E,
        -(∫ t in I, deriv η t *
          (energyTriple hd s hs0 hs1 E (hΩ.inter Metric.isOpen_ball)).pivot
            (hlevel t) v) +
          (∫ t in I, η t * energyForm K t
            (fun x => w (t, x)) (energyTestRep v)) =
        (∫ t in I, η t * (Gnear + Bκ) t v) +
          (∫ t in I, η t *
            (energyTriple hd s hs0 hs1 E
              (hΩ.inter Metric.isOpen_ball)).pivot (kfar t) v) := by
  let I : Set ℝ := Ioo a b
  let N : Set (Space d) := Metric.ball x₀ R
  let D : Set (Space d) := Ω ∩ N
  let E : Set (Space d) := Ω ∩ Metric.ball x₀ (7 * R / 8)
  let ξ : Space d → ℝ := ballCutoff x₀ R hR
  let w : SpaceTime d → ℝ := fun z => ξ z.2 * (u z - κ)
  have hwExterior : w ≤ᵐ[volume.restrict (I ×ˢ (N \ Ω))] 0 := by
    filter_upwards [hzero] with z hz
    dsimp [w, ξ]
    rw [hz]
    exact mul_nonpos_of_nonneg_of_nonpos
      (ballCutoff_mem_Icc x₀ R hR z.2).1 (sub_nonpos.mpr hκ)
  have hE : IsOpen E := hΩ.inter Metric.isOpen_ball
  have hEmeas : MeasurableSet E := hE.measurableSet
  have hbE : Bornology.IsBounded E :=
    Metric.isBounded_ball.subset inter_subset_right
  have hED : E ⊆ D := by
    intro x hx
    refine ⟨hx.1, ?_⟩
    change dist x x₀ < R
    have hx' : dist x x₀ < 7 * R / 8 := hx.2
    nlinarith [hR]
  let : NormedAddCommGroup (HsZero d s E) := inferInstance
  let : InnerProductSpace ℝ (HsZero d s E) := inferInstance
  let T : HilbertTriple (HsZero d s E) (Lp ℝ 2 (volume.restrict E)) :=
    energyTriple hd s hs0 hs1 E hE
  let A : MeasurableEnergyForm T :=
    kernelEnergyForm hd hs0 hs1 E hE hbE hK hlambda hLambda
  obtain ⟨W, Gnear, kfar, hW, hnear, hk, hkrep, hkpair, _, hraw⟩ :=
    publicWeak_ballCutoff_tensor_equation_exactRadius
      hd hs0 hs1 Ω hΩ x₀ hR hK hlambda hLambda hu hzero
  have hT : T.inclusion = HsZero.toL2DomainCLM s E := rfl
  have htraceResult := localizedWeak_zero_timeTrace_exactRadius
    hd hs0 hs1 hab Ω hΩ x₀ hR hK hlambda hLambda hu hzero
  let hbig : ℝ → Lp ℝ 2 (volume.restrict E) := Classical.choose htraceResult
  have htrace₁ := Classical.choose_spec htraceResult
  have htraceFacts := Classical.choose_spec htrace₁
  have hbigCont : ContinuousOn hbig (Icc a b) := htraceFacts.1
  have hbigRep : ∀ᵐ t ∂volume.restrict I,
      (hbig t : Space d → ℝ) =ᵐ[volume.restrict E]
        (fun x => ξ x * u (t, x)) := by
    simpa only [ξ] using htraceFacts.2.1
  have hbigAe : hbig =ᵐ[volume.restrict I]
      (fun t => T.inclusion ((W : ℝ → HsZero d s E) t)) := by
    filter_upwards [hbigRep, hW] with t htbig hwt
    have hWrestrict :
        (HsZero.toL2Domain s E ((W : ℝ → HsZero d s E) t) : Space d → ℝ)
          =ᵐ[volume.restrict E] (fun x => ξ x * u (t, x)) :=
      (LpToLpRestrictCLM_coeFn ℝ E
        (Hs.toL2 s ((W : ℝ → HsZero d s E) t : Hs d s))).trans
          (ae_restrict_of_ae hwt)
    apply Lp.ext
    filter_upwards [htbig, hWrestrict] with x hxbig hxW
    have hvalue :
        (T.inclusion ((W : ℝ → HsZero d s E) t) : Space d → ℝ) x =
          (HsZero.toL2Domain s E
            ((W : ℝ → HsZero d s E) t) : Space d → ℝ) x := rfl
    exact hxbig.trans (hxW.symm.trans hvalue.symm)
  obtain ⟨hlevel, _, hlevelCont, hlevelRep, hlevelPos, hlevelDeriv⟩ :=
    ballCutoff_level_trace hd hs0 hs1 a b hab Ω hΩ x₀ R hR κ hκ u hbig hbigCont hbigRep
  obtain ⟨hgHs, Bκ, hBform, hBpair⟩ :=
    ballCutoffLevel_constant_form hd hs0 hs1 hK hlambda hLambda a b x₀ hR κ E hEmeas
  obtain ⟨hphysicalPair, hformShift⟩ :=
    ballCutoffLevel_form_shift hd hs0 hs1 hK hlambda hLambda hE hbE I ξ κ u W Bκ hgHs hW hBform
  have hrawZero :
      ∀ (η : ℝ → ℝ), ContDiff ℝ (↑(⊤ : ℕ∞)) η → HasCompactSupport η →
        tsupport η ⊆ I → ∀ v : HsZero d s E,
        -(∫ t in I, deriv η t * T.pivot (T.inclusion (W t)) v) +
          (∫ t in I, η t * A.formOperator t (W t) v) =
        (∫ t in I, η t * Gnear t v) +
          ∫ t in I, η t * T.pivot (kfar t) v := by
    intro η hη hc hηI v
    have hrawEq := hraw η hη hc hηI v
    have hsource : (∫ t in I, η t * ∫ x in E,
        (ξ x * (0 : SpaceTime d → ℝ) (t, x)) * energyTestRep v x) = 0 := by
      simp only [Pi.zero_apply, mul_zero, zero_mul, integral_zero]
    exact homogeneousLevel_zero_source_cancel _ _ _ hrawEq hsource
  refine ⟨Gnear, Bκ, kfar, hlevel, hwExterior, hlevelCont, hlevelRep, hlevelPos,
    hk, hnear, hkrep, hkpair, hBform, hBpair, hphysicalPair, ?_⟩
  intro η hη hc hηI v
  have hrawEq := (hrawZero η hη hc hηI v).trans (add_zero _).symm
  simpa only [add_zero] using ballCutoffLevel_shift_tensor_pair T A W Gnear Bκ
    kfar hbig hlevel w hbigAe hformShift η hη.continuous hc v 0 (hlevelDeriv η hη hηI v) hrawEq

end MathLeanDirichletHeatKernelBounds.Internal.Variational

end
