/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.CutoffCommutatorIdentity

/-! The spatial energy-form identity for cutting a function off at its buffer. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set

variable {d : ℕ}

/-- Cutting `u` off to a measurable buffer changes its form against a test
supported in `D` by the actual far-field pairing. The two full physical
pairing integrabilities are explicit inputs; separated-tail estimates supply
them in the localization application. -/
theorem energyForm_buffer_cutoff_identity_of_integrable_pairings
    {s lambda Lambda : ℝ} {K : Kernel d}
    (hK : IsEllipticKernel s lambda Lambda K) (t : ℝ)
    (D U : Set (Space d)) (hD : MeasurableSet D) (hU : MeasurableSet U)
    (hDU : D ⊆ U) (u v : Space d → ℝ)
    (hv : ∀ x ∉ D, v x = 0)
    (hcut : Integrable (energyIntegrand K t (U.indicator u) v) volume)
    (hraw : Integrable (energyIntegrand K t u v) volume) :
    IntegrableOn
        (fun x => (∫ y in Uᶜ, u y * (K t x y).toReal) * v x) D volume ∧
      energyForm K t (U.indicator u) v - energyForm K t u v =
        ∫ x in D, (∫ y in Uᶜ, u y * (K t x y).toReal) * v x := by
  let η : Space d → ℝ := U.indicator (fun _ => (1 : ℝ))
  have hηu : (fun x => η x * u x) = U.indicator u := by
    funext x
    by_cases hx : x ∈ U <;> simp [η, hx]
  have hηv : (fun x => η x * v x) = v := by
    funext x
    by_cases hx : x ∈ U
    · simp [η, hx]
    · have hxD : x ∉ D := fun h => hx (hDU h)
      simp [η, hx, hv x hxD]
  have hcutη :
      Integrable (energyIntegrand K t (fun x => η x * u x) v) volume := by
    simpa only [hηu] using hcut
  have hrawη :
      Integrable (energyIntegrand K t u (fun x => η x * v x)) volume := by
    simpa only [hηv] using hraw
  have hcomm := energyForm_cutoff_commutator hK t D U hD hU hDU η u v
    (by
      intro x hx
      simp [η, hx]) hv hcutη hrawη
  have hsourceEq :
      (fun x => η x * (∫ y in Uᶜ, u y * (K t x y).toReal) * v x) =ᵐ[volume.restrict D]
        (fun x => (∫ y in Uᶜ, u y * (K t x y).toReal) * v x) := by
    filter_upwards [ae_restrict_mem hD] with x hx
    simp [η, hDU hx]
  have hsource : IntegrableOn
      (fun x => (∫ y in Uᶜ, u y * (K t x y).toReal) * v x) D volume :=
    hcomm.1.congr hsourceEq
  have hregionCut :
      localInteractionPair K t U U (U.indicator u) v =
        localInteractionPair K t U U u v := by
    rw [localInteractionPair_regional, localInteractionPair_regional]
    congr 1
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (hU.prod hU)] with z hz
    simp only [energyIntegrand, Set.indicator_of_mem hz.1,
      Set.indicator_of_mem hz.2]
  have hfar := integral_congr_ae hsourceEq
  have hidentity := hcomm.2
  rw [hηu, hηv, hregionCut, hfar] at hidentity
  exact ⟨hsource, by simpa only [sub_self, zero_add] using hidentity⟩

end MathLeanDirichletHeatKernelBounds.Internal.Variational
