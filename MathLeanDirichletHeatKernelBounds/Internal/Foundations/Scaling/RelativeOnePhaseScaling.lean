/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.RelativeEnergyScaling

/-! Exact spatial scaling for the literal relative one-phase functional.

The phase term is the volume of the actual positive phase in the domain. The
energy term is the integral of the literal difference of quadratic integrands.
-/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open MeasureTheory Set
open scoped ENNReal

variable {d : ℕ}

/-- Spatial affine volume scaling holds for arbitrary sets, including
nonmeasurable phase sets. -/
theorem spatialAffine_volume_preimage_allSets
    (x₀ : Space d) (R : ℝ) (hR : 0 < R)
    (O : Space d ≃ₗᵢ[ℝ] Space d) (A : Set (Space d)) :
    (volume : Measure (Space d)) (spatialAffine x₀ R hR O ⁻¹' A) =
      ENNReal.ofReal ((R ^ d)⁻¹) * (volume : Measure (Space d)) A := by
  let S := spatialAffine x₀ R hR O
  calc
    (volume : Measure (Space d)) (S ⁻¹' A) =
        Measure.map S (volume : Measure (Space d)) A :=
      (S.toMeasurableEquiv.map_apply A).symm
    _ = (ENNReal.ofReal ((R ^ d)⁻¹) •
        (volume : Measure (Space d))) A := by
      rw [spatialAffine_map_volume]
    _ = ENNReal.ofReal ((R ^ d)⁻¹) * (volume : Measure (Space d)) A := rfl

/-- The positive phase volume has the exact affine scaling for every raw
function. Positivity of the amplitude identifies the phase by preimage, and
the set-measure formula does not assume measurability or finite volume. -/
theorem positivePhaseVolume_spatialAffine
    (D : Set (Space d)) (u : Space d → ℝ) (a : ℝ) (ha : 0 < a)
    (x₀ : Space d) (R : ℝ) (hR : 0 < R)
    (O : Space d ≃ₗᵢ[ℝ] Space d) :
    ((volume : Measure (Space d))
      ((spatialAffine x₀ R hR O ⁻¹' D) ∩
        {x | 0 < a * u (spatialAffine x₀ R hR O x)})).toReal =
      (R ^ d)⁻¹ *
        ((volume : Measure (Space d)) (D ∩ {x | 0 < u x})).toReal := by
  let S := spatialAffine x₀ R hR O
  let D' := S ⁻¹' D
  have hphase : {x | 0 < a * u (S x)} = S ⁻¹' {x | 0 < u x} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_preimage]
    exact mul_pos_iff_of_pos_left ha
  have hset : D' ∩ {x | 0 < a * u (S x)} = S ⁻¹' (D ∩ {x | 0 < u x}) := by
    rw [hphase]
    ext x
    simp only [D', Set.mem_inter_iff, Set.mem_preimage]
  calc
    ((volume : Measure (Space d))
        (D' ∩ {x | 0 < a * u (S x)})).toReal =
        ((volume : Measure (Space d)) (S ⁻¹' (D ∩ {x | 0 < u x}))).toReal := by
      rw [hset]
    _ = (ENNReal.ofReal ((R ^ d)⁻¹) *
        (volume : Measure (Space d)) (D ∩ {x | 0 < u x})).toReal := by
      rw [spatialAffine_volume_preimage_allSets]
    _ = (R ^ d)⁻¹ *
        ((volume : Measure (Space d)) (D ∩ {x | 0 < u x})).toReal := by
      rw [ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (inv_nonneg.mpr (pow_nonneg hR.le d))]

/-- Scaling the literal active relative energy and positive-phase penalty.
The only energy hypothesis is global integrability of the physical difference
of quadratic integrands; individual energies need not be finite. -/
theorem relativeOnePhaseFunctional_spatialAffine_of_integrable
    (K : Kernel d) (s a M epsilon : ℝ) (u v : Space d → ℝ)
    (t₀ : ℝ) (x₀ : Space d) (R : ℝ) (hR : 0 < R)
    (O : Space d ≃ₗᵢ[ℝ] Space d) (t : ℝ)
    (D : Set (Space d)) (hD : MeasurableSet D) (ha : 0 < a)
    (hFi : Integrable (fun z =>
      energyIntegrand K (timeAffine t₀ R s hR t) v v z -
        energyIntegrand K (timeAffine t₀ R s hR t) u u z)
      (volume : Measure (Space d × Space d))) :
    let S := spatialAffine x₀ R hR O
    let D' := S ⁻¹' D
    let F := fun z =>
      energyIntegrand K (timeAffine t₀ R s hR t) v v z -
        energyIntegrand K (timeAffine t₀ R s hR t) u u z
    let G := fun z =>
      energyIntegrand (energyFormScaledKernel K s t₀ x₀ R hR O) t
        (fun x => a * v (S x)) (fun x => a * v (S x)) z -
      energyIntegrand (energyFormScaledKernel K s t₀ x₀ R hR O) t
        (fun x => a * u (S x)) (fun x => a * u (S x)) z
    let thetaV :=
      ((volume : Measure (Space d)) (D ∩ {x | 0 < v x})).toReal
    let thetaU :=
      ((volume : Measure (Space d)) (D ∩ {x | 0 < u x})).toReal
    let thetaV' :=
      ((volume : Measure (Space d))
        (D' ∩ {x | 0 < a * v (S x)})).toReal
    let thetaU' :=
      ((volume : Measure (Space d))
        (D' ∩ {x | 0 < a * u (S x)})).toReal
    let M' := M * a ^ 2 * R ^ (2 * s)
    let epsilon' := a ^ 2 * R ^ (2 * s - d) * epsilon
    Integrable G (volume : Measure (Space d × Space d)) ∧
      Integrable G ((volume : Measure (Space d × Space d)).restrict
        ((D'ᶜ ×ˢ D'ᶜ)ᶜ)) ∧
      (∫ z in (D'ᶜ ×ˢ D'ᶜ)ᶜ, G z) + M' * (thetaV' - thetaU') + epsilon' =
        a ^ 2 * R ^ (2 * s - d) *
          ((∫ z in (Dᶜ ×ˢ Dᶜ)ᶜ, F z) + M * (thetaV - thetaU) + epsilon) := by
  intro S D' F G thetaV thetaU thetaV' thetaU' M' epsilon'
  have henergy := relativeEnergy_spatialAffine_of_integrable
    K s a u v t₀ x₀ R hR O t D hD hFi
  rcases henergy with ⟨hG, hGactive, hEnergy⟩
  have hphaseV := positivePhaseVolume_spatialAffine D v a ha x₀ R hR O
  have hphaseU := positivePhaseVolume_spatialAffine D u a ha x₀ R hR O
  have hpower : R ^ (2 * s) * (R ^ d)⁻¹ = R ^ (2 * s - d) := by
    rw [← Real.rpow_natCast, ← div_eq_mul_inv, ← Real.rpow_sub hR]
  have hphaseTerm :
      (M * a ^ 2 * R ^ (2 * s)) *
          ((R ^ d)⁻¹ * thetaV - (R ^ d)⁻¹ * thetaU) =
        a ^ 2 * R ^ (2 * s - d) * (M * (thetaV - thetaU)) := by
    calc
      _ = M * a ^ 2 * (R ^ (2 * s) * (R ^ d)⁻¹) * (thetaV - thetaU) := by ring
      _ = M * a ^ 2 * R ^ (2 * s - d) * (thetaV - thetaU) := by rw [hpower]
      _ = _ := by ring
  refine ⟨hG, hGactive, ?_⟩
  change thetaV' = (R ^ d)⁻¹ * thetaV at hphaseV
  change thetaU' = (R ^ d)⁻¹ * thetaU at hphaseU
  change (∫ z in (D'ᶜ ×ˢ D'ᶜ)ᶜ, G z) =
    a ^ 2 * R ^ (2 * s - d) * (∫ z in (Dᶜ ×ˢ Dᶜ)ᶜ, F z) at hEnergy
  dsimp only [M', epsilon']
  rw [hEnergy, hphaseV, hphaseU, hphaseTerm]
  ring

/-- A physical relative one-phase comparison transports to the scaled domain
with the exact transformed penalty and error coefficients. -/
theorem relativeOnePhaseFunctional_spatialAffine_nonneg_of_comparison
    (K : Kernel d) (s a M epsilon : ℝ) (u v : Space d → ℝ)
    (t₀ : ℝ) (x₀ : Space d) (R : ℝ) (hR : 0 < R)
    (O : Space d ≃ₗᵢ[ℝ] Space d) (t : ℝ)
    (D : Set (Space d)) (hD : MeasurableSet D) (ha : 0 < a)
    (hFi : Integrable (fun z =>
      energyIntegrand K (timeAffine t₀ R s hR t) v v z -
        energyIntegrand K (timeAffine t₀ R s hR t) u u z)
      (volume : Measure (Space d × Space d))) :
    let S := spatialAffine x₀ R hR O
    let D' := S ⁻¹' D
    let F := fun z =>
      energyIntegrand K (timeAffine t₀ R s hR t) v v z -
        energyIntegrand K (timeAffine t₀ R s hR t) u u z
    let G := fun z =>
      energyIntegrand (energyFormScaledKernel K s t₀ x₀ R hR O) t
        (fun x => a * v (S x)) (fun x => a * v (S x)) z -
      energyIntegrand (energyFormScaledKernel K s t₀ x₀ R hR O) t
        (fun x => a * u (S x)) (fun x => a * u (S x)) z
    let thetaV :=
      ((volume : Measure (Space d)) (D ∩ {x | 0 < v x})).toReal
    let thetaU :=
      ((volume : Measure (Space d)) (D ∩ {x | 0 < u x})).toReal
    let thetaV' :=
      ((volume : Measure (Space d))
        (D' ∩ {x | 0 < a * v (S x)})).toReal
    let thetaU' :=
      ((volume : Measure (Space d))
        (D' ∩ {x | 0 < a * u (S x)})).toReal
    let M' := M * a ^ 2 * R ^ (2 * s)
    let epsilon' := a ^ 2 * R ^ (2 * s - d) * epsilon
    (0 ≤ (∫ z in (Dᶜ ×ˢ Dᶜ)ᶜ, F z) + M * (thetaV - thetaU) + epsilon) →
      0 ≤ (∫ z in (D'ᶜ ×ˢ D'ᶜ)ᶜ, G z) +
        M' * (thetaV' - thetaU') + epsilon' := by
  intro S D' F G thetaV thetaU thetaV' thetaU' M' epsilon' hcomparison
  have hscaled := relativeOnePhaseFunctional_spatialAffine_of_integrable
    K s a M epsilon u v t₀ x₀ R hR O t D hD ha hFi
  rcases hscaled with ⟨_, _, hEnergy⟩
  have hfactor : 0 < a ^ 2 * R ^ (2 * s - d) :=
    mul_pos (pow_pos ha 2) (Real.rpow_pos_of_pos hR _)
  rw [hEnergy]
  exact mul_nonneg hfactor.le hcomparison

/-- Actual local-energy data and a supported `MemHs` variation provide the
physical difference-integrability input for relative one-phase scaling. -/
theorem localEnergy_relativeOnePhaseFunctional_spatialAffine
    {s lower upper : ℝ} {K : Kernel d}
    (hd : 0 < d) (hs : 0 < s)
    (hK : IsEllipticKernel s lower upper K)
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (D U : Set (Space d))
    (hD : Bornology.IsBounded D) (hDmeas : MeasurableSet D)
    (hU : MeasurableSet U) (hDU : closure D ⊆ U)
    (δ : ℝ) (hδ : 0 < δ)
    (hsep : ∀ x ∈ D, ∀ y ∈ Uᶜ, δ ≤ ‖x - y‖)
    (u w : Space d → ℝ) (hu : MemLocalEnergy s D U u)
    (hext : AEMeasurable u ((volume : Measure (Space d)).restrict Uᶜ))
    (hutail : weightedTailNorm s u < ∞) (hw : MemHs s w)
    (hwzero : ∀ᵐ x ∂(volume : Measure (Space d)).restrict Dᶜ, w x = 0)
    (c a M epsilon t₀ : ℝ) (ha : 0 < a)
    (x₀ : Space d) (R : ℝ) (hR : 0 < R)
    (O : Space d ≃ₗᵢ[ℝ] Space d) (t : ℝ) :
    let S := spatialAffine x₀ R hR O
    let D' := S ⁻¹' D
    let F := fun z =>
      energyIntegrand K (timeAffine t₀ R s hR t)
        (fun x => u x + c * w x) (fun x => u x + c * w x) z -
        energyIntegrand K (timeAffine t₀ R s hR t) u u z
    let G := fun z =>
      energyIntegrand (energyFormScaledKernel K s t₀ x₀ R hR O) t
        (fun x => a * (u (S x) + c * w (S x)))
        (fun x => a * (u (S x) + c * w (S x))) z -
      energyIntegrand (energyFormScaledKernel K s t₀ x₀ R hR O) t
        (fun x => a * u (S x)) (fun x => a * u (S x)) z
    let thetaV :=
      ((volume : Measure (Space d))
        (D ∩ {x | 0 < u x + c * w x})).toReal
    let thetaU :=
      ((volume : Measure (Space d)) (D ∩ {x | 0 < u x})).toReal
    let thetaV' :=
      ((volume : Measure (Space d))
        (D' ∩ {x | 0 < a * (u (S x) + c * w (S x))})).toReal
    let thetaU' :=
      ((volume : Measure (Space d))
        (D' ∩ {x | 0 < a * u (S x)})).toReal
    let M' := M * a ^ 2 * R ^ (2 * s)
    let epsilon' := a ^ 2 * R ^ (2 * s - d) * epsilon
    Integrable G (volume : Measure (Space d × Space d)) ∧
      Integrable G ((volume : Measure (Space d × Space d)).restrict
        ((D'ᶜ ×ˢ D'ᶜ)ᶜ)) ∧
      (∫ z in (D'ᶜ ×ˢ D'ᶜ)ᶜ, G z) + M' * (thetaV' - thetaU') + epsilon' =
        a ^ 2 * R ^ (2 * s - d) *
          ((∫ z in (Dᶜ ×ˢ Dᶜ)ᶜ, F z) + M * (thetaV - thetaU) + epsilon) := by
  intro S D' F G thetaV thetaU thetaV' thetaU' M' epsilon'
  have hphysical := localEnergy_relative_increment
    hd hs hK hlower hupper (timeAffine t₀ R s hR t) D U hD hDmeas hU hDU
    δ hδ hsep u w hu hext hutail hw hwzero c
  exact relativeOnePhaseFunctional_spatialAffine_of_integrable
    K s a M epsilon u (fun x => u x + c * w x) t₀ x₀ R hR O t D hDmeas ha
    hphysical.1

end MathLeanDirichletHeatKernelBounds.Internal
