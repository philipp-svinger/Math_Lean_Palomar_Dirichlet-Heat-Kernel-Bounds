/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.OnePhaseContinuousRepresentative
public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.OnePhasePositiveVariations
import Mathlib.Topology.Constructions

/-! The actual continuous positive phase of a bounded minimizer is open,
and its interaction form vanishes against all zero-exterior signed tests.
This composes preliminary continuity with the variational equation from
Ros-Oton--Weidner, lemma:aux(iv). It defines no selected representative. -/

@[expose] public section
noncomputable section
namespace MathLeanDirichletHeatKernelBounds.Internal
open MeasureTheory Set
open scoped ENNReal

/-- Produce continuity and signed-test harmonicity on the positive phase
from the actual bounded minimum. Continuity and positivity are conclusions. -/
theorem onePhase_bounded_minimizer_continuous_harmonic_representative_exists
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ}
    (hs : 0 < s) (hs1 : s < 1) (hlower : 0 < lower) (hupper : lower ≤ upper) :
      ∀ (K0 : Space d → Space d → ℝ≥0∞),
        IsEllipticKernel s lower upper (fun _ => K0) →
      (∀ x y a : Space d, K0 (x+a) (y+a) = K0 x y) →
      ∀ (D : Set (Space d)), IsOpen D → Bornology.IsBounded D →
      ∀ (u : Variational.InteractionLift d s D),
      (∀ᵐ x ∂volume, 0 ≤ u x ∧ u x ≤ 1) →
      ∀ M : ℝ, 0 ≤ M →
      (∀ z : Variational.InteractionLift d s D,
        (z : Space d → ℝ) =ᵐ[volume.restrict Dᶜ] (u : Space d → ℝ) →
        (∫ y in (Dᶜ ×ˢ Dᶜ)ᶜ, energyIntegrand (fun _ => K0) 0 u u y) +
            M*(volume (D ∩ {x | 0 < u x})).toReal ≤
          (∫ y in (Dᶜ ×ˢ Dᶜ)ᶜ, energyIntegrand (fun _ => K0) 0 z z y) +
            M*(volume (D ∩ {x | 0 < z x})).toReal) →
      ∃ w : D → ℝ, Continuous w ∧
        (∀ᵐ x ∂(volume : Measure (Space d)).comap (Subtype.val : D → Space d),
          u x.val = w x) ∧
        let V : Set (Space d) := Subtype.val '' {x : D | 0 < w x}
        IsOpen V ∧ V ⊆ D ∧
          (∀ᵐ x ∂(volume : Measure (Space d)).restrict V, 0 < u x) ∧
          ∀ p : HsZero d s V,
            energyForm (fun _ => K0) 0 u (Hs.toL2 s (p : Hs d s)) = 0 := by
  intro K0 hK htrans D hD hbD u hu M hM hminimum
  obtain ⟨w, hw, hrep⟩ := onePhase_bounded_minimizer_continuous_representative_exists
    hd hs hs1 hlower hupper K0 hK htrans D hD hbD u hu M hM hminimum
  let V : Set (Space d) := Subtype.val '' {x : D | 0 < w x}
  have hV : IsOpen V := hD.isOpenMap_subtypeVal _ (isOpen_lt continuous_const hw)
  have hVD : V ⊆ D := by
    rintro x ⟨y, hy, rfl⟩
    exact y.property
  have hrepD : ∀ᵐ x ∂(volume : Measure (Space d)).restrict D,
      ∀ hx : x ∈ D, u x = w ⟨x, hx⟩ := by
    apply (ae_restrict_iff_subtype hD.measurableSet).mpr
    filter_upwards [hrep] with x hx
    intro hxD
    exact hx
  have hpositive : ∀ᵐ x ∂(volume : Measure (Space d)).restrict V, 0 < u x := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hVD hrepD,
      ae_restrict_mem hV.measurableSet] with x hx hxV
    obtain ⟨y, hy, rfl⟩ := hxV
    rw [hx y.property]
    exact hy
  refine ⟨w, hw, hrep, hV, hVD, hpositive, ?_⟩
  exact onePhase_interactionLift_minimizer_harmonic_on_open_positive_phase
    hd hs hs1 hK hlower hupper 0 D hD hbD M hM u hminimum V hV hVD hpositive

end MathLeanDirichletHeatKernelBounds.Internal
