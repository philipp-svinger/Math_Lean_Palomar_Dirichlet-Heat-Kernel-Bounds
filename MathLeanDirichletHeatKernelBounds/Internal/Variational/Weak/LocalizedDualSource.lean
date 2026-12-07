/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.TensorRepresentatives
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.SpatialCutoffMultiplier

/-! The actual L²-time dual-source localization for a represented common
source, without a strict mixed-norm hypothesis. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set Filter
open MathLeanDirichletHeatKernelBounds.Internal
open scoped Topology ENNReal

/-- Pull back an actual L²-time spatial-dual source through the ball cutoff.
The source representation is assumed on every parabolic-energy path in the
larger region. The resulting smaller dual has the original scalar source
pairing against the cutoff product, with no mixed-norm or dimension-gap
assumption. -/
theorem representedDual_ballCutoff_source
    {d : ℕ} (hd : 0 < d) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {I : Set ℝ} {D E : Set (Space d)}
    (hD : MeasurableSet D) (hE : MeasurableSet E) (hDE : D ⊆ E)
    (x₀ : Space d) (R : ℝ) (hR : 0 < R)
    (F₀ : Lp (HsZero d s E →L[ℝ] ℝ) 2 (volume.restrict I))
    (f : SpaceTime d → ℝ)
    (_hf : AEStronglyMeasurable f (volume.restrict (I ×ˢ E)))
    (hsource : ∀ (W : ParabolicEnergy d s E I) (φ : SpaceTime d → ℝ),
      ParabolicEnergy.Represents W φ →
      Integrable (fun z => f z * φ z) (volume.restrict (I ×ˢ E)) ∧
        (∫ t in I, F₀ t ((W.val.1 : ℝ → HsZero d s E) t)) =
          ∫ z in I ×ˢ E, f z * φ z) :
    letI : NormedAddCommGroup (HsZero d s D) := inferInstance
    letI : InnerProductSpace ℝ (HsZero d s D) := inferInstance
    letI : NormedAddCommGroup (HsZero d s E) := inferInstance
    letI : InnerProductSpace ℝ (HsZero d s E) := inferInstance
    ∃ F : Lp (HsZero d s D →L[ℝ] ℝ) 2 (volume.restrict I),
      (∀ᵐ t ∂(volume.restrict I),
        ∀ v : HsZero d s D,
          F t v = F₀ t (ballCutoffTestCLM hd hs0 hs1 x₀ R hR hDE v)) ∧
      ∀ (ζ : ℝ → ℝ) (_hζ : Continuous ζ) (_hζc : HasCompactSupport ζ)
        (v : HsZero d s D),
        (∫ t in I, ζ t * F t v) =
          ∫ t in I, ζ t * ∫ x in D,
            (ballCutoff x₀ R hR x * f (t, x)) * energyTestRep v x := by
  let : NormedAddCommGroup (HsZero d s D) := inferInstance
  let : InnerProductSpace ℝ (HsZero d s D) := inferInstance
  let : NormedAddCommGroup (HsZero d s E) := inferInstance
  let : InnerProductSpace ℝ (HsZero d s E) := inferInstance
  let M : HsZero d s D →L[ℝ] HsZero d s E :=
    ballCutoffTestCLM hd hs0 hs1 x₀ R hR hDE
  let P : (HsZero d s E →L[ℝ] ℝ) →L[ℝ]
      (HsZero d s D →L[ℝ] ℝ) :=
    (ContinuousLinearMap.compL ℝ (HsZero d s D) (HsZero d s E) ℝ).flip M
  let F : Lp (HsZero d s D →L[ℝ] ℝ) 2 (volume.restrict I) :=
    P.compLp F₀
  have hFpoint : ∀ᵐ t ∂(volume.restrict I),
      F t = P (F₀ t) := by
    filter_upwards [P.coeFn_compLp F₀] with t ht
    exact ht
  have hFtest : ∀ᵐ t ∂(volume.restrict I),
      ∀ v : HsZero d s D, F t v = F₀ t (M v) := by
    filter_upwards [hFpoint] with t ht
    intro v
    calc
      F t v = P (F₀ t) v := congrArg (fun L : HsZero d s D →L[ℝ] ℝ => L v) ht
      _ = F₀ t (M v) := rfl
  have hTensorPairing : ∀ (ζ : ℝ → ℝ) (hζ : Continuous ζ)
      (hζc : HasCompactSupport ζ) (v : HsZero d s D),
      (∫ t in I, ζ t * F₀ t (M v)) =
        ∫ t in I, ζ t * ∫ x in E, f (t, x) * energyTestRep (M v) x := by
    intro ζ hζ hζc v
    let Q : HsZero d s E →L[ℝ] Lp ℝ 2 (volume : Measure (Space d)) :=
      parabolicEnergyInclusion d s E
    let W : ParabolicEnergy d s E I :=
      EnergyIntersection.smoothTensor Q I ζ hζ hζc (M v)
    let φ : SpaceTime d → ℝ := fun z => ζ z.1 * energyTestRep (M v) z.2
    have hrep := parabolicEnergy_smoothTensor_represents hE I (M v) ζ hζ hζc
    have hsrc := hsource W φ hrep
    have hfst := EnergyIntersection.smoothTensor_fst_ae Q I ζ hζ hζc (M v)
    have hF₀ae : (fun t => F₀ t ((W.val.1 : ℝ → HsZero d s E) t)) =ᵐ[
        volume.restrict I] (fun t => ζ t * F₀ t (M v)) := by
      filter_upwards [hfst] with t ht
      exact (congrArg (fun z : HsZero d s E => F₀ t z) ht).trans
        ((F₀ t).map_smul (ζ t) (M v))
    have hsrcProd : Integrable (fun z : SpaceTime d => f z * φ z)
        ((volume.restrict I).prod (volume.restrict E)) := by
      rw [← spacetime_restrict_eq_prod I E]
      exact hsrc.1
    calc
      _ = ∫ t in I, F₀ t ((W.val.1 : ℝ → HsZero d s E) t) :=
        (integral_congr_ae hF₀ae).symm
      _ = ∫ z in I ×ˢ E, f z * φ z := hsrc.2
      _ = ∫ z : SpaceTime d, f z * φ z
          ∂((volume.restrict I).prod (volume.restrict E)) := by
        rw [spacetime_restrict_eq_prod I E]
      _ = ∫ t in I, ∫ x in E, f (t, x) * φ (t, x) :=
        integral_prod _ hsrcProd
      _ = ∫ t in I, ζ t * ∫ x in E, f (t, x) * energyTestRep (M v) x := by
        apply integral_congr_ae
        filter_upwards [] with t
        calc
          (∫ x in E, f (t, x) * φ (t, x)) =
              ∫ x in E, ζ t * (f (t, x) * energyTestRep (M v) x) := by
            apply integral_congr_ae
            filter_upwards [] with x
            dsimp only [φ]
            ring
          _ = ζ t * ∫ x in E, f (t, x) * energyTestRep (M v) x := by
            rw [integral_const_mul]
  have hSpatialPairing : ∀ (t : ℝ) (v : HsZero d s D),
      (∫ x in E, f (t, x) * energyTestRep (M v) x) =
        ∫ x in D, (ballCutoff x₀ R hR x * f (t, x)) * energyTestRep v x := by
    intro t v
    have hvRep := energyTestRep_spec hD v
    have hcutRep := ballCutoffTestCLM_rep hd hs0 hs1 x₀ R hR hD hE hDE v
    let g : Space d → ℝ := fun x =>
      f (t, x) * (ballCutoff x₀ R hR x * energyTestRep v x)
    have hED : (∫ x in E, g x) = ∫ x in D, g x := by
      calc
        (∫ x in E, g x) = ∫ x, g x :=
          setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
            have hxD : x ∉ D := fun hx' => hx (hDE hx')
            change f (t, x) *
              (ballCutoff x₀ R hR x * energyTestRep v x) = 0
            rw [hvRep.2.2 x hxD]
            ring)
        _ = ∫ x in D, g x :=
          (setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
            change f (t, x) *
              (ballCutoff x₀ R hR x * energyTestRep v x) = 0
            rw [hvRep.2.2 x hx]
            ring)).symm
    calc
      (∫ x in E, f (t, x) * energyTestRep (M v) x) = ∫ x in E, g x := by
        apply setIntegral_congr_ae hE
        filter_upwards [hcutRep] with x hx
        intro _
        dsimp only [g]
        rw [hx]
      _ = ∫ x in D, g x := hED
      _ = ∫ x in D,
          (ballCutoff x₀ R hR x * f (t, x)) * energyTestRep v x := by
        apply setIntegral_congr_fun hD
        intro x hx
        dsimp only [g]
        ring
  refine ⟨F, hFtest, ?_⟩
  intro ζ hζ hζc v
  have hFintegral : (∫ t in I, ζ t * F t v) =
      ∫ t in I, ζ t * F₀ t (M v) := by
    apply integral_congr_ae
    filter_upwards [hFtest] with t ht
    exact congrArg (fun r : ℝ => ζ t * r) (ht v)
  have hSpatialIntegral :
      (∫ t in I, ζ t * ∫ x in E, f (t, x) * energyTestRep (M v) x) =
        ∫ t in I, ζ t * ∫ x in D,
          (ballCutoff x₀ R hR x * f (t, x)) * energyTestRep v x := by
    apply integral_congr_ae
    filter_upwards [] with t
    exact congrArg (fun r : ℝ => ζ t * r) (hSpatialPairing t v)
  exact hFintegral.trans
    ((hTensorPairing ζ hζ hζc v).trans hSpatialIntegral)

end MathLeanDirichletHeatKernelBounds.Internal.Variational
