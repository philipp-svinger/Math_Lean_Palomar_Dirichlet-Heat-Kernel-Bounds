/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.EnergyTailScaling
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.LocalEnergyPairing

/-! Reusable mathematical consequences and concrete adapters. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.EnergyTailScaling

open MeasureTheory
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ENNReal

/-- A local witness `U` is transported by preimage in the public energy. -/
theorem local_energy_rescaling {d : ℕ} (s c : ℝ)
    (D U : Set (Space d)) (hD : MeasurableSet D) (hU : MeasurableSet U)
    (v : Space d → ℝ) (hv : Measurable v)
    (x₀ : Space d) (R : ℝ) (hR : 0 < R)
    (O : Space d ≃ₗᵢ[ℝ] Space d) :
    fractionalEnergy s (spatialAffine x₀ R hR O ⁻¹' D)
      (spatialAffine x₀ R hR O ⁻¹' U)
      (fun x => c * v (spatialAffine x₀ R hR O x)) =
      ENNReal.ofReal (c ^ 2) * ENNReal.ofReal (R ^ (2 * s - d)) *
        fractionalEnergy s D U v := by
  rw [fractionalEnergy_smul,
    fractionalEnergy_spatialAffine s D U hD hU v hv x₀ R hR O]
  ac_rfl

/-- The whole-space public energy is used with the same spatial homogeneity. -/
theorem full_energy_rescaling {d : ℕ} (s c : ℝ)
    (v : Space d → ℝ) (hv : Measurable v)
    (x₀ : Space d) (R : ℝ) (hR : 0 < R)
    (O : Space d ≃ₗᵢ[ℝ] Space d) :
    fractionalEnergy s Set.univ Set.univ
      (fun x => c * v (spatialAffine x₀ R hR O x)) =
      ENNReal.ofReal (c ^ 2) * ENNReal.ofReal (R ^ (2 * s - d)) *
        fractionalEnergy s Set.univ Set.univ v := by
  rw [fractionalEnergy_smul,
    fractionalEnergy_full_spatialAffine s v hv x₀ R hR O]
  ac_rfl

/-- A finite local pairing remains integrable in time after rescaling, with the
factor `cᵥc𝓌 R⁻ᵈ`. Spatial integrability is derived from the original local witness. -/
theorem local_time_integrable_form {d : ℕ} (hd : 0 < d)
    {s «λ» Λ : ℝ} {K : Kernel d} (hs : 0 < s)
    (hK : IsEllipticKernel s «λ» Λ K)
    (hlambda : 0 < «λ») (hLambda : «λ» ≤ Λ)
    (D U : Set (Space d)) (hD : Bornology.IsBounded D)
    (hDmeas : MeasurableSet D) (hU : MeasurableSet U)
    (hDU : closure D ⊆ U) (δ : ℝ) (hδ : 0 < δ)
    (hsep : ∀ x ∈ D, ∀ y ∈ Uᶜ, δ ≤ ‖x - y‖)
    (v w : ℝ → Space d → ℝ) (hv : ∀ t, MemLocalEnergy s D U (v t))
    (hext : ∀ t, AEMeasurable (v t) ((volume : Measure (Space d)).restrict Uᶜ))
    (htail : ∀ t, weightedTailNorm s (v t) < ∞) (hw : ∀ t, MemHs s (w t))
    (hwzero : ∀ t, ∀ᵐ x ∂(volume : Measure (Space d)).restrict Dᶜ, w t x = 0)
    (I : Set ℝ) (hI : MeasurableSet I)
    (htime : IntegrableOn (fun t => energyForm K t (v t) (w t)) I volume)
    (cᵥ c𝓌 : ℝ) (t₀ : ℝ) (x₀ : Space d)
    (R : ℝ) (hR : 0 < R) (O : Space d ≃ₗᵢ[ℝ] Space d) :
    let F := fun t =>
      energyForm (energyFormScaledKernel K s t₀ x₀ R hR O) t
        (fun x => cᵥ * v (timeAffine t₀ R s hR t) (spatialAffine x₀ R hR O x))
        (fun x => c𝓌 * w (timeAffine t₀ R s hR t) (spatialAffine x₀ R hR O x))
    IntegrableOn F (timeAffine t₀ R s hR ⁻¹' I) volume ∧
      (∫ t in timeAffine t₀ R s hR ⁻¹' I, F t) =
        cᵥ * c𝓌 * R ^ (-(d : ℝ)) *
          (∫ t in I, energyForm K t (v t) (w t)) := by
  apply energyForm_time_rescale_of_integrable K s cᵥ c𝓌 v w
    (fun t => localEnergy_testPair_integrable hd hs hK hlambda hLambda
      t D U hD hDmeas hU hDU δ hδ hsep (v t) (w t)
      (hv t) (hext t) (htail t) (hw t) (hwzero t)) I hI htime t₀ x₀ R hR O

end MathLeanDirichletHeatKernelBounds.Internal.EnergyTailScaling
