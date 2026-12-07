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
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.LocalizedMixedForcing
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.MixedTesting

/-! The physical exact-radius tensor equation for a localized positive level.

The time trace is shifted by the actual cutoff level. Its exterior values are
nonpositive and need not vanish. The constant-lift form action is constructed
as an L²-time dual functional before it is added to the near correction. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ENNReal InnerProductSpace

/-- The actual strict-mixed tensor equation for the physical localized level
`w = ξ_R (u - κ)` on `Ω ∩ B(x₀,7R/8)`. It is obtained from the original public
solution and its local exterior-zero condition. The dual correction for
`-κξ_R` is constructed from its actual interaction action; the result retains
the original `ξ_R f` source and the exact-radius near and far corrections. -/
theorem publicWeak_mixed_ballCutoff_level_tensor_equation_exactRadius
    {d : ℕ} {s lambda Lambda : ℝ}
    (hd : 0 < d) (hs0 : 0 < s) (hs1 : s < 1)
    (hds : 2 * s < (d : ℝ))
    {q r : ℝ≥0∞} (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hgap : 2 * s * invExponent q + (d : ℝ) * invExponent r < 2 * s)
    {a b : ℝ} (hab : a < b)
    (Ω : Set (Space d)) (hΩ : IsOpen Ω) (x₀ : Space d)
    {R : ℝ} (hR : 0 < R) {K : Kernel d}
    (hK : IsEllipticKernel s lambda Lambda K)
    (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda)
    {u f : SpaceTime d → ℝ}
    (hu : IsWeakSolution s K (Ioo a b) (Ω ∩ Metric.ball x₀ R) u f)
    (hfnorm : mixedLpNorm q r (Ioo a b)
      (Ω ∩ Metric.ball x₀ R) f < ∞)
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
      ContinuousOn hlevel (Icc a b) ∧
      (∀ᵐ t ∂volume.restrict I,
        (hlevel t : Space d → ℝ) =ᵐ[volume.restrict E]
          (fun x => ballCutoff x₀ R hR x * (u (t, x) - κ))) ∧
      (∀ᵐ t ∂volume.restrict I,
        (positivePartL2 (hlevel t) : Space d → ℝ) =ᵐ[
          volume.restrict E]
          (fun x => ballCutoff x₀ R hR x * levelPositivePart κ (u (t, x)))) ∧
      AEStronglyMeasurable
        (fun z => ballCutoff x₀ R hR z.2 * f z)
        (volume.restrict (I ×ˢ E)) ∧
      mixedLpNorm q r I E (fun z => ballCutoff x₀ R hR z.2 * f z) < ∞ ∧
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
              (hΩ.inter Metric.isOpen_ball)).pivot (kfar t) v) +
          (∫ t in I, η t * ∫ x in E,
            (ballCutoff x₀ R hR x * f (t, x)) * energyTestRep v x) := by
  let I : Set ℝ := Ioo a b
  let N : Set (Space d) := Metric.ball x₀ R
  let D : Set (Space d) := Ω ∩ N
  let E : Set (Space d) := Ω ∩ Metric.ball x₀ (7 * R / 8)
  let ξ : Space d → ℝ := ballCutoff x₀ R hR
  let w : SpaceTime d → ℝ := fun z => ξ z.2 * (u z - κ)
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
  let fcut : SpaceTime d → ℝ := fun z => ξ z.2 * f z
  have hfOriginal : AEStronglyMeasurable f (volume.restrict (I ×ˢ D)) :=
    hu.2.2.2.2.1
  have hfcutData := mixedLpNorm_ballCutoff_restrict_le q r I hEmeas hED
    x₀ R hR f hfOriginal
  have hfcut : AEStronglyMeasurable fcut (volume.restrict (I ×ˢ E)) := by
    simpa only [fcut, ξ] using hfcutData.1
  have hcutLe : mixedLpNorm q r I E fcut ≤ mixedLpNorm q r I D f := by
    simpa only [fcut, ξ] using hfcutData.2
  have hcutNorm : mixedLpNorm q r I E fcut < ∞ :=
    lt_of_le_of_lt hcutLe hfnorm
  have hT : T.inclusion = HsZero.toL2DomainCLM s E := rfl
  obtain ⟨hbig, hbigCont, hbigAe⟩ := mixed_energy_timeTrace_of_strict_tensorEquation
    (d := d) (s := s) ⟨hs0, hs1⟩ hds q r hq hr hgap a b hab E hE hbE
    T A hT fcut hfcut hcutNorm Gnear kfar hk W hraw
  have hbigRep := ballCutoffLevel_trace_of_path T hT W hbig (fun z => ξ z.2 * u z) hbigAe hW
  obtain ⟨hlevel, _, hlevelCont, hlevelRep, hlevelPos, hlevelDeriv⟩ :=
    ballCutoff_level_trace hd hs0 hs1 a b hab Ω hΩ x₀ R hR κ hκ u hbig hbigCont hbigRep
  obtain ⟨hgHs, Bκ, hBform, hBpair⟩ :=
    ballCutoffLevel_constant_form hd hs0 hs1 hK hlambda hLambda a b x₀ hR κ E hEmeas
  obtain ⟨hphysicalPair, hformShift⟩ :=
    ballCutoffLevel_form_shift hd hs0 hs1 hK hlambda hLambda hE hbE I ξ κ u W Bκ hgHs hW hBform
  refine ⟨Gnear, Bκ, kfar, hlevel, hlevelCont, hlevelRep, hlevelPos,
    hfcut, hcutNorm, hk, hnear, hkrep, hkpair, hBform, hBpair,
    hphysicalPair, ?_⟩
  intro η hη hc hηI v
  exact ballCutoffLevel_shift_tensor_pair T A W Gnear Bκ kfar hbig hlevel w hbigAe
    hformShift η hη.continuous hc v _ (hlevelDeriv η hη hηI v) (hraw η hη hc hηI v)

end MathLeanDirichletHeatKernelBounds.Internal.Variational

end
