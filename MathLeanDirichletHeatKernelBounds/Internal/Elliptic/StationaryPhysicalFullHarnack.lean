/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.StationaryFullHarnack
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.HarmonicInteractionLiftScaling
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.KernelScaling
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.ParabolicChangeOfVariables
import Mathlib.Tactic.Ring

/-! A physical-coordinate adapter for the all-dimension stationary Harnack
comparison, obtained by transporting an actual InteractionLift. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open MeasureTheory Set Metric
open MathLeanDirichletHeatKernelBounds.Internal
open MathLeanDirichletHeatKernelBounds.Internal.Variational
open scoped ENNReal

/-- The stationary full Harnack comparison holds on an arbitrary physical
ball. Its constant depends only on dimension, order, and ellipticity, and is
chosen before the center, radius, kernel, and lift. -/
theorem elliptic_stationary_physical_full_harnack_exists
    {d : ℕ} (hd : 0 < d) {s lambda Lambda : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1)
    (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (x₀ : Space d) (R : ℝ), 0 < R →
      ∀ (K0 : Space d → Space d → ℝ≥0∞),
      IsEllipticKernel s lambda Lambda (fun _ : ℝ => K0) →
      ∀ (u : InteractionLift d s (ball x₀ (16 * R / 7))),
      (∀ p : HsZero d s (ball x₀ (16 * R / 7)),
        energyForm (fun _ : ℝ => K0) 0 u
          (Hs.toL2 s (p : Hs d s)) = 0) →
      (∀ᵐ x ∂(volume : Measure (Space d)), 0 ≤ u x) →
      ContinuousOn (u : Space d → ℝ) (ball x₀ R) →
      ∀ x ∈ ball x₀ (R / 8 : ℝ),
        ∀ y ∈ ball x₀ (R / 8 : ℝ),
          u x ≤ C * u y := by
  obtain ⟨C, hC, hunitFactory⟩ :=
    elliptic_stationary_full_harnack_exists hd hs0 hs1 hlambda hLambda
  refine ⟨C, hC, ?_⟩
  intro x₀ R hR K0 hK u hform hnonneg hcontinuous
  let O : Space d ≃ₗᵢ[ℝ] Space d := LinearIsometryEquiv.refl ℝ (Space d)
  let S := spatialAffine x₀ R hR O
  let Kscaled : Space d → Space d → ℝ≥0∞ := fun x y =>
    ENNReal.ofReal (R ^ ((d : ℝ) + 2 * s)) * K0 (S x) (S y)
  have hS0 : spatialAffine x₀ R hR O 0 = x₀ := by
    simp only [spatialAffine_apply, map_zero, smul_zero, add_zero]
  have hpreBall (r : ℝ) :
      spatialAffine x₀ R hR O ⁻¹' ball x₀ (R * r) = ball 0 r := by
    simpa only [hS0] using
      spatialAffine_preimage_ball x₀ R hR O 0 r
  have hpreParent :
      spatialAffine x₀ R hR O ⁻¹' ball x₀ (16 * R / 7) =
        ball 0 (16 / 7 : ℝ) := by
    rw [show (16 * R / 7 : ℝ) = R * (16 / 7) by ring]
    exact hpreBall (16 / 7)
  have hpreUnit :
      spatialAffine x₀ R hR O ⁻¹' ball x₀ R = ball 0 (1 : ℝ) := by
    simpa only [mul_one] using hpreBall 1
  have hpreInner :
      spatialAffine x₀ R hR O ⁻¹' ball x₀ (R / 8) =
        ball 0 (1 / 8 : ℝ) := by
    rw [show (R / 8 : ℝ) = R * (1 / 8) by ring]
    exact hpreBall (1 / 8)
  obtain ⟨v', hv', hform'⟩ :=
    exists_harmonic_interactionLift_spatialAffine (d := d) (s := s)
      (lambda := lambda) (Lambda := Lambda) hd hs0 K0 hK hlambda hLambda
      (ball x₀ (16 * R / 7)) measurableSet_ball u hform x₀ R hR O
  have hvfun : (v' : Space d → ℝ) = (fun x => u (S x)) := by
    funext x
    exact hv' x
  have hlocal : MemLocalEnergy s (ball 0 (16 / 7 : ℝ)) univ
      (fun x => u (S x)) := by
    have hlocal' := v'.localEnergy
    rw [hvfun] at hlocal'
    rw [hpreParent] at hlocal'
    exact hlocal' 
  have htail : weightedTailNorm s (fun x => u (S x)) < ∞ := by
    simpa only [hvfun] using v'.tail
  let v : InteractionLift d s (ball 0 (16 / 7 : ℝ)) :=
    ⟨(fun x => u (S x)), hlocal, htail⟩
  have htransportForm := hform'
  rw [hvfun] at htransportForm
  rw [hpreParent] at htransportForm
  have hunitForm :
      ∀ p : HsZero d s (ball 0 (16 / 7 : ℝ)),
        energyForm (fun _ : ℝ => Kscaled) 0 v
          (Hs.toL2 s (p : Hs d s)) = 0 := by
    intro p
    change energyForm (fun _ : ℝ => Kscaled) 0 (fun x => u (S x))
      (Hs.toL2 s (p : Hs d s)) = 0
    have hp := htransportForm p
    change energyForm (fun _ : ℝ => Kscaled) 0 (fun x => u (S x))
      (Hs.toL2 s (p : Hs d s)) = 0 at hp
    exact hp
  have hKscaled : IsEllipticKernel s lambda Lambda (fun _ : ℝ => Kscaled) := by
    exact MathLeanDirichletHeatKernelBounds.Internal.IsEllipticKernel.rescale
      hK 0 x₀ R hR O
  have hnonnegRestricted :
      ∀ᵐ x ∂(volume : Measure (Space d)).restrict univ, 0 ≤ u x := by
    simpa only [Measure.restrict_univ] using hnonneg
  have hnonnegPulled :=
    spatialAffine_ae_pull x₀ R hR O univ hnonnegRestricted
  have hnonnegUnit :
      ∀ᵐ x ∂(volume : Measure (Space d)), 0 ≤ v x := by
    change ∀ᵐ x ∂(volume : Measure (Space d)), 0 ≤ (fun x => u (S x)) x
    simpa only [Set.preimage_univ, Measure.restrict_univ, S] using hnonnegPulled
  have hmaps : MapsTo S (ball 0 (1 : ℝ)) (ball x₀ R) := by
    intro x hx
    have hxpre : x ∈ S ⁻¹' ball x₀ R := by
      simpa only [S, hpreUnit] using hx
    exact hxpre
  have hcontinuousUnit :
      ContinuousOn (v : Space d → ℝ) (ball 0 (1 : ℝ)) := by
    change ContinuousOn (fun x => u (S x)) (ball 0 (1 : ℝ))
    exact hcontinuous.comp S.continuous.continuousOn hmaps
  have hunitBound := hunitFactory Kscaled hKscaled v hunitForm
    hnonnegUnit hcontinuousUnit
  intro x hx y hy
  have hxUnit : S.symm x ∈ ball 0 (1 / 8 : ℝ) := by
    have hxpre : S.symm x ∈ S ⁻¹' ball x₀ (R / 8) := by
      change S (S.symm x) ∈ ball x₀ (R / 8)
      rw [S.apply_symm_apply]
      exact hx
    simpa only [S, hpreInner] using hxpre
  have hyUnit : S.symm y ∈ ball 0 (1 / 8 : ℝ) := by
    have hypre : S.symm y ∈ S ⁻¹' ball x₀ (R / 8) := by
      change S (S.symm y) ∈ ball x₀ (R / 8)
      rw [S.apply_symm_apply]
      exact hy
    simpa only [S, hpreInner] using hypre
  have hpair := hunitBound (S.symm x) hxUnit (S.symm y) hyUnit
  change u (S (S.symm x)) ≤ C * u (S (S.symm y)) at hpair
  simpa only [S.apply_symm_apply] using hpair

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic
