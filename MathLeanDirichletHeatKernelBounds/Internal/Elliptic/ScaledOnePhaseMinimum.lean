/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.OnePhaseMinimumLocalization
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.HsAffineTransport
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.RelativeOnePhaseScaling

/-! A finite-domain interaction-lift minimum gives an actual rescaled
one-phase comparison for every rescaled zero-exterior Sobolev competitor.
The comparison is for the literal difference of quadratic integrands. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open MeasureTheory Set
open scoped ENNReal

variable {d : ℕ}

/-- A finite active-energy interaction-lift minimum yields the literal
relative one-phase comparison for every rescaled `HsZero` competitor.
The physical correction is obtained by inverse affine transport, and the
minimum itself supplies the relative-energy integrability needed to scale
the literal quadratic difference. -/
theorem interactionLift_relative_onePhase_comparison_spatialAffine_of_minimum
    {s lower upper : ℝ} {K : Kernel d}
    (hd : 0 < d) (hs : 0 < s)
    (hK : IsEllipticKernel s lower upper K)
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (Ω D : Set (Space d)) (hΩ : IsOpen Ω)
    (hΩbounded : Bornology.IsBounded Ω)
    (hDmeas : MeasurableSet D) (hDΩ : D ⊆ Ω)
    (M : ℝ) (u : Variational.InteractionLift d s Ω)
    (t₀ : ℝ) (x₀ : Space d) (R : ℝ) (hR : 0 < R)
    (O : Space d ≃ₗᵢ[ℝ] Space d) (t : ℝ)
    (hminimum : ∀ v : Variational.InteractionLift d s Ω,
      (v : Space d → ℝ) =ᵐ[volume.restrict Ωᶜ] (u : Space d → ℝ) →
      (∫ z in (Ωᶜ ×ˢ Ωᶜ)ᶜ,
        energyIntegrand K (timeAffine t₀ R s hR t) u u z) +
          M * (volume (Ω ∩ {x | 0 < u x})).toReal ≤
        (∫ z in (Ωᶜ ×ˢ Ωᶜ)ᶜ,
          energyIntegrand K (timeAffine t₀ R s hR t) v v z) +
          M * (volume (Ω ∩ {x | 0 < v x})).toReal)
    (a : ℝ) (ha : 0 < a) (w' : HsZero d s
      (spatialAffine x₀ R hR O ⁻¹' D)) (c : ℝ) :
    let S := spatialAffine x₀ R hR O
    let D' := S ⁻¹' D
    let u' := fun x => a * u (S x)
    let wScaled := (Hs.toL2 s (w' : Hs d s) : Space d → ℝ)
    let v' := fun x => u' x + c * wScaled x
    let K' := energyFormScaledKernel K s t₀ x₀ R hR O
    let G := fun z =>
      energyIntegrand K' t v' v' z - energyIntegrand K' t u' u' z
    let M' := M * a ^ 2 * R ^ (2 * s)
    Integrable G (volume : Measure (Space d × Space d)) ∧
      Integrable G ((volume : Measure (Space d × Space d)).restrict
        ((D'ᶜ ×ˢ D'ᶜ)ᶜ)) ∧
      0 ≤ (∫ z in (D'ᶜ ×ˢ D'ᶜ)ᶜ, G z) +
        M' * ((volume (D' ∩ {x | 0 < v' x})).toReal -
          (volume (D' ∩ {x | 0 < u' x})).toReal) := by
  intro S D' u' wScaled v' K' G M'
  have haNe : a ≠ 0 := ne_of_gt ha
  obtain ⟨w, hwtransport⟩ := exists_hsZero_of_spatialAffine
    s a haNe D x₀ R hR O w'
  let wfun := (Hs.toL2 s (w : Hs d s) : Space d → ℝ)
  let v := fun x => u x + c * wfun x
  let vScaled := fun x => a * (u (S x) + c * wfun (S x))
  let Gscaled := fun z =>
    energyIntegrand K' t vScaled vScaled z -
      energyIntegrand K' t (fun x => a * u (S x))
        (fun x => a * u (S x)) z
  let thetaV := (volume (D ∩ {x | 0 < v x})).toReal
  let thetaU := (volume (D ∩ {x | 0 < u x})).toReal
  let thetaVScaled := (volume (D' ∩ {x | 0 < vScaled x})).toReal
  let thetaUScaled := (volume (D' ∩ {x | 0 < a * u (S x)})).toReal
  have htest : vScaled =ᵐ[volume] v' := by
    filter_upwards [hwtransport] with x hx
    change a * (u (S x) + c * Hs.toL2 s (w : Hs d s) (S x)) =
      a * u (S x) + c * Hs.toL2 s (w' : Hs d s) x
    calc
      _ = a * u (S x) + c *
          (a * Hs.toL2 s (w : Hs d s) (S x)) := by ring
      _ = _ := by rw [hx]
  have hphysical :=
    interactionLift_relative_onePhase_comparison_on_subset_of_minimum
      hd hs hK hlower hupper (timeAffine t₀ R s hR t)
      Ω D hΩ hΩbounded hDmeas hDΩ M u hminimum w c
  have hscaled := relativeOnePhaseFunctional_spatialAffine_of_integrable
    K s a M 0 u v t₀ x₀ R hR O t D hDmeas ha hphysical.1
  rcases hscaled with ⟨hGscaled, hGactiveScaled, _⟩
  have hcomparisonScaled :=
    relativeOnePhaseFunctional_spatialAffine_nonneg_of_comparison
      K s a M 0 u v t₀ x₀ R hR O t D hDmeas ha hphysical.1
        (by simpa only [add_zero] using hphysical.2.2)
  have hGae : Gscaled =ᵐ[volume] G := by
    have hp := ae_pair_of_ae htest htest
    rw [← space_pair_volume_eq_prod] at hp
    filter_upwards [hp] with z hz
    simp only [Gscaled, G, energyIntegrand, u', hz.1, hz.2]
  have hG : Integrable G (volume : Measure (Space d × Space d)) :=
    hGscaled.congr hGae
  have hGactive : Integrable G
      ((volume : Measure (Space d × Space d)).restrict ((D'ᶜ ×ˢ D'ᶜ)ᶜ)) :=
    hGactiveScaled.congr (ae_restrict_of_ae hGae)
  have hIntegral : (∫ z in (D'ᶜ ×ˢ D'ᶜ)ᶜ, G z) =
      ∫ z in (D'ᶜ ×ˢ D'ᶜ)ᶜ, Gscaled z :=
    integral_congr_ae (ae_restrict_of_ae hGae.symm)
  have hphaseSet : D' ∩ {x | 0 < v' x} =ᵐ[volume]
      D' ∩ {x | 0 < vScaled x} := by
    filter_upwards [htest] with x hx
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, hx]
  have hphase : (volume (D' ∩ {x | 0 < v' x})).toReal =
      (volume (D' ∩ {x | 0 < vScaled x})).toReal :=
    congrArg ENNReal.toReal (measure_congr hphaseSet)
  refine ⟨hG, hGactive, ?_⟩
  rw [hIntegral, hphase]
  simpa only [mul_zero, add_zero, u'] using hcomparisonScaled

end MathLeanDirichletHeatKernelBounds.Internal
