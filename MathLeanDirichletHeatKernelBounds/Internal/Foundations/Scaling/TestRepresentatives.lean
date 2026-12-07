/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.WeakDerivativeBasics
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.WeakTestScaling

/-! Reusable mathematical consequences and concrete adapters. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.WeakTestScaling

open MeasureTheory Set
open scoped ENNReal
open MathLeanDirichletHeatKernelBounds.Internal

/-- The spatial L² sections of an actual public test vanish on the exterior at almost
every time, after choosing a jointly measurable representative. -/
theorem public_test_l2_exterior_sections {d : ℕ}
    (s : ℝ) (I : Set ℝ) (D : Set (Space d))
    (φ φt : SpaceTime d → ℝ) (hφ : IsWeakTestFunction s I D φ φt) :
    ∃ ψ ψt : SpaceTime d → ℝ,
      Measurable ψ ∧ Measurable ψt ∧ HasWeakTimeDerivative I ψ ψt ∧
      φ =ᵐ[(volume : Measure (SpaceTime d)).restrict (I ×ˢ Set.univ)] ψ ∧
      φt =ᵐ[(volume : Measure (SpaceTime d)).restrict (I ×ˢ Set.univ)] ψt ∧
      (∀ᵐ t ∂(volume : Measure ℝ).restrict I,
        (spatialL2Section ψ t : Space d → ℝ) =ᵐ[
          (volume : Measure (Space d)).restrict Dᶜ] 0) := by
  obtain ⟨ψ, ψt, hψm, hψtm, hweak, heq, heqt⟩ :=
    HasWeakTimeDerivative.measurable_representatives I φ φt hφ.1
  have hsub : I ×ˢ Dᶜ ⊆ I ×ˢ Set.univ := by
    exact Set.prod_mono (Set.Subset.rfl) (Set.subset_univ _)
  have hext := ae_restrict_of_ae_restrict_of_subset hsub heq
  have hz : ψ =ᵐ[(volume : Measure (SpaceTime d)).restrict (I ×ˢ Dᶜ)] 0 := by
    filter_upwards [hext, hφ.2.1] with z he hzero
    exact he.symm.trans hzero
  exact ⟨ψ, ψt, hψm, hψtm, hweak, heq, heqt,
    ae_spatialL2Section_zero_exterior I D ψ hψm hweak.1 hz⟩

/-- The actual normalized public test has the transported L², support, and exterior fields. -/
theorem normalized_test_transport_inputs {d : ℕ}
    (s : ℝ) (I : Set ℝ) (D : Set (Space d))
    (hI : MeasurableSet I) (φ φt : SpaceTime d → ℝ)
    (hφ : IsWeakTestFunction s I D φ φt)
    (t₀ : ℝ) (x₀ : Space d) (R a : ℝ)
    (hR : 0 < R) (_ha : 0 < a)
    (O : Space d ≃ₗᵢ[ℝ] Space d) :
    MemLp (fun z => a⁻¹ * φ (spacetimeAffine t₀ x₀ R s hR O z)) 2
      ((volume : Measure (SpaceTime d)).restrict
        ((timeAffine t₀ R s hR ⁻¹' I) ×ˢ univ)) ∧
    MemLp (fun z => R ^ (2 * s) * a⁻¹ *
      φt (spacetimeAffine t₀ x₀ R s hR O z)) 2
      ((volume : Measure (SpaceTime d)).restrict
        ((timeAffine t₀ R s hR ⁻¹' I) ×ˢ univ)) ∧
    HasCompactSupport
      (fun z => a⁻¹ * φ (spacetimeAffine t₀ x₀ R s hR O z)) ∧
    tsupport (fun z => a⁻¹ * φ (spacetimeAffine t₀ x₀ R s hR O z)) ⊆
      (timeAffine t₀ R s hR ⁻¹' I) ×ˢ univ ∧
    (fun z => a⁻¹ * φ (spacetimeAffine t₀ x₀ R s hR O z)) =ᵐ[
      (volume : Measure (SpaceTime d)).restrict
        ((timeAffine t₀ R s hR ⁻¹' I) ×ˢ
          (spatialAffine x₀ R hR O ⁻¹' D)ᶜ)] 0 ∧
    (∫⁻ t in timeAffine t₀ R s hR ⁻¹' I,
      fractionalEnergy s univ univ
        (fun x => a⁻¹ * φ (timeAffine t₀ R s hR t,
          spatialAffine x₀ R hR O x))) < ∞ := by
  let ψ : SpaceTime d → ℝ := fun z => a⁻¹ * φ z
  let ψt : SpaceTime d → ℝ := fun z => a⁻¹ * φt z
  have hψ : IsWeakTestFunction s I D ψ ψt :=
    IsWeakTestFunction.const_mul s I D φ φt hφ a⁻¹
  obtain ⟨hLp, hLp_t⟩ :=
    weakTest_memLp_rescale s I D hI ψ ψt hψ t₀ x₀ R hR O
  refine ⟨hLp, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [ψt, mul_assoc] using hLp_t
  · exact weakTest_compactSupport_rescale s I D ψ ψt hψ t₀ x₀ R hR O
  · exact weakTest_tsupport_rescale s I D ψ ψt hψ t₀ x₀ R hR O
  · exact weakTest_zeroExterior_rescale s I D ψ ψt hψ t₀ x₀ R hR O
  · exact weakTest_integratedEnergy_rescale_lt_top s I hI D φ φt hφ
      t₀ x₀ R a hR O

end MathLeanDirichletHeatKernelBounds.Internal.WeakTestScaling
