/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.ScaledOnePhaseMinimum
public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.InteractionLiftAffineTransport
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.KernelScaling
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.EnergyCompactness
import Mathlib.Tactic.Linarith

/-! Affine transport of the actual finite-carrier minimum, using the proved
relative comparison and the actual zero-exterior difference of two lifts. -/

@[expose] public section
noncomputable section
namespace MathLeanDirichletHeatKernelBounds.Internal
open MeasureTheory Set Variational
open scoped ENNReal

/-- Every competitor in the rescaled interaction class is supplied by an
actual supported Sobolev difference on the chosen measurable subdomain.
The rescaled minimum retains the raw
rescaled function and the exact phase coefficient `M * a² * R^(2s)`. -/
theorem exists_interactionLift_minimum_spatialAffine_on_subset
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ} (hs : 0 < s)
    (K : Kernel d) (hK : IsEllipticKernel s lower upper K)
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (Ω D : Set (Space d)) (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hD : MeasurableSet D) (hDΩ : D ⊆ Ω)
    (M : ℝ) (u : InteractionLift d s Ω)
    (t₀ : ℝ) (x₀ : Space d) (R : ℝ) (hR : 0 < R)
    (O : Space d ≃ₗᵢ[ℝ] Space d) (t : ℝ)
    (hminimum : ∀ z : InteractionLift d s Ω,
      (z : Space d → ℝ) =ᵐ[volume.restrict Ωᶜ] (u : Space d → ℝ) →
      (∫ q in (Ωᶜ ×ˢ Ωᶜ)ᶜ,
        energyIntegrand K (timeAffine t₀ R s hR t) u u q) +
          M * (volume (Ω ∩ {x | 0 < u x})).toReal ≤
        (∫ q in (Ωᶜ ×ˢ Ωᶜ)ᶜ,
          energyIntegrand K (timeAffine t₀ R s hR t) z z q) +
          M * (volume (Ω ∩ {x | 0 < z x})).toReal)
    (a : ℝ) (ha : 0 < a) :
    ∃ v : InteractionLift d s (spatialAffine x₀ R hR O ⁻¹' D),
      (∀ x, v x = a * u (spatialAffine x₀ R hR O x)) ∧
      ∀ z : InteractionLift d s (spatialAffine x₀ R hR O ⁻¹' D),
        (z : Space d → ℝ) =ᵐ[volume.restrict (spatialAffine x₀ R hR O ⁻¹' D)ᶜ]
          (v : Space d → ℝ) →
        (∫ q in ((spatialAffine x₀ R hR O ⁻¹' D)ᶜ ×ˢ
            (spatialAffine x₀ R hR O ⁻¹' D)ᶜ)ᶜ,
          energyIntegrand (rescaleKernel K s t₀ x₀ R hR O) t v v q) +
            (M * a ^ 2 * R ^ (2*s)) *
              (volume ((spatialAffine x₀ R hR O ⁻¹' D) ∩ {x | 0 < v x})).toReal ≤
          (∫ q in ((spatialAffine x₀ R hR O ⁻¹' D)ᶜ ×ˢ
              (spatialAffine x₀ R hR O ⁻¹' D)ᶜ)ᶜ,
            energyIntegrand (rescaleKernel K s t₀ x₀ R hR O) t z z q) +
            (M * a ^ 2 * R ^ (2*s)) *
              (volume ((spatialAffine x₀ R hR O ⁻¹' D) ∩ {x | 0 < z x})).toReal := by
  let S := spatialAffine x₀ R hR O
  let D' := S ⁻¹' D
  let K' := rescaleKernel K s t₀ x₀ R hR O
  let f : Space d → ℝ := fun x => a * u (S x)
  let uD : InteractionLift d s D :=
    ⟨(u : Space d → ℝ), u.localEnergy.mono hDΩ (Subset.refl _), u.tail⟩
  obtain ⟨v,hv⟩ := exists_interactionLift_spatialAffine hd s hs a D
    hD uD x₀ R hR O
  change ∀ x, v x = a * u (spatialAffine x₀ R hR O x) at hv
  refine ⟨v,hv,?_⟩
  intro z hext
  have hD' : MeasurableSet D' := hD.preimage S.continuous.measurable
  let w : HsZero d s D' := interactionLift_sub_HsZero hD' z v hext
  let wfun : Space d → ℝ := Hs.toL2 s (w : Hs d s)
  let g : Space d → ℝ := fun x => f x + 1 * wfun x
  have hw : wfun =ᵐ[volume] (fun x => z x - v x) :=
    interactionLift_sub_HsZero_ae hD' z v hext
  have hg : g =ᵐ[volume] (z : Space d → ℝ) := by
    filter_upwards [hw] with x hx
    dsimp only [g, f, S]
    rw [hx, ← hv x]
    ring
  have hfv : f = (v : Space d → ℝ) := funext fun x => (hv x).symm
  have hcomp := interactionLift_relative_onePhase_comparison_spatialAffine_of_minimum
    hd hs hK hlower hupper Ω D hΩ hΩb hD hDΩ
    M u t₀ x₀ R hR O t hminimum a ha w 1
  change Integrable (fun q => energyIntegrand K' t g g q - energyIntegrand K' t f f q)
      (volume : Measure (Space d × Space d)) ∧
    Integrable (fun q => energyIntegrand K' t g g q - energyIntegrand K' t f f q)
      ((volume : Measure (Space d × Space d)).restrict ((D'ᶜ ×ˢ D'ᶜ)ᶜ)) ∧
    0 ≤ (∫ q in (D'ᶜ ×ˢ D'ᶜ)ᶜ,
      energyIntegrand K' t g g q - energyIntegrand K' t f f q) +
      (M * a ^ 2 * R ^ (2*s)) *
        ((volume (D' ∩ {x | 0 < g x})).toReal -
          (volume (D' ∩ {x | 0 < f x})).toReal) at hcomp
  have hpairs := ae_pair_of_ae hg hg
  rw [← space_pair_volume_eq_prod] at hpairs
  have hinc : (∫ q in (D'ᶜ ×ˢ D'ᶜ)ᶜ,
      energyIntegrand K' t g g q - energyIntegrand K' t f f q) =
      ∫ q in (D'ᶜ ×ˢ D'ᶜ)ᶜ,
        energyIntegrand K' t z z q - energyIntegrand K' t v v q := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae hpairs] with q hq
    simp only [energyIntegrand, hq.1, hq.2, hfv]
  have hphase : D' ∩ {x | 0 < g x} =ᵐ[volume] D' ∩ {x | 0 < z x} := by
    filter_upwards [hg] with x hx
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, hx]
  have hphaseReal := congrArg ENNReal.toReal (measure_congr hphase)
  have hvint := interactionLift_activeEnergy_integrable hd
    (IsEllipticKernel.rescale hK t₀ x₀ R hR O) hlower hupper t D' hD' v
  have hzint := interactionLift_activeEnergy_integrable hd
    (IsEllipticKernel.rescale hK t₀ x₀ R hR O) hlower hupper t D' hD' z
  have hresult := hcomp.2.2
  rw [hinc, integral_sub hzint hvint, hphaseReal, hfv] at hresult
  change (∫ q in (D'ᶜ ×ˢ D'ᶜ)ᶜ, energyIntegrand K' t v v q) +
      (M * a ^ 2 * R ^ (2*s)) * (volume (D' ∩ {x | 0 < v x})).toReal ≤
    (∫ q in (D'ᶜ ×ˢ D'ᶜ)ᶜ, energyIntegrand K' t z z q) +
      (M * a ^ 2 * R ^ (2*s)) * (volume (D' ∩ {x | 0 < z x})).toReal
  linarith only [hresult]

end MathLeanDirichletHeatKernelBounds.Internal
