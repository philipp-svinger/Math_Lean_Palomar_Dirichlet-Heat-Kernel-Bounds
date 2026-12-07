/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.ParabolicEnergy

/-! A represented source functional acts on time cutoffs by the restricted source integral. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set

/-- Localize an actual all-representative source characterization. Both the
restricted integrability and the actual source action are derived, with no
solution derivative or spatial boundedness requirement. -/
theorem parabolicEnergy_sourceAction_timeIndicator
    {d : ℕ} {s : ℝ} {D : Set (Space d)} {I S : Set ℝ}
    (F : ParabolicEnergy d s D I →L[ℝ] ℝ) (f : SpaceTime d → ℝ)
    (hF : ∀ (W : ParabolicEnergy d s D I) (φ : SpaceTime d → ℝ),
      ParabolicEnergy.Represents W φ →
      Integrable (fun z => f z * φ z) (volume.restrict (I ×ˢ D)) ∧
      F W = ∫ z in I ×ˢ D, f z * φ z)
    (U : ParabolicEnergy d s D I) (φ : SpaceTime d → ℝ)
    (hU : ParabolicEnergy.Represents U φ) (hS : MeasurableSet S) (hSI : S ⊆ I) :
    Integrable (fun z => f z * φ z) (volume.restrict (S ×ˢ D)) ∧
      F (EnergyIntersection.timeIndicator U S hS) = ∫ z in S ×ˢ D, f z * φ z := by
  let : NormedAddCommGroup (HsZero d s D) := inferInstance
  let : InnerProductSpace ℝ (HsZero d s D) := inferInstance
  have hcut : ParabolicEnergy.Represents (EnergyIntersection.timeIndicator U S hS)
      ((S ×ˢ univ).indicator φ) :=
    EnergyIntersection.represents_timeIndicator (parabolicEnergyInclusion d s D) hU S hS
  have hpair := (hF (EnergyIntersection.timeIndicator U S hS)
    ((S ×ˢ univ).indicator φ) hcut).2
  have hint := (hF U φ hU).1.mono_measure
    (Measure.restrict_mono (prod_mono hSI (Subset.refl D)) le_rfl)
  refine ⟨hint, hpair.trans ?_⟩
  have heq : (fun z => f z * ((S ×ˢ univ).indicator φ) z) =
      (S ×ˢ univ).indicator (fun z => f z * φ z) := by
    funext z
    by_cases ht : z.1 ∈ S <;> simp [Set.indicator, ht]
  have hset : (I ×ˢ D) ∩ (S ×ˢ univ) = S ×ˢ D := by
    ext z
    simp only [mem_inter_iff, mem_prod, mem_univ, and_true]
    constructor
    · rintro ⟨⟨_, hx⟩, ht⟩
      exact ⟨ht, hx⟩
    · rintro ⟨ht, hx⟩
      exact ⟨⟨hSI ht, hx⟩, ht⟩
  rw [heq, setIntegral_indicator (hS.prod MeasurableSet.univ), hset]

end MathLeanDirichletHeatKernelBounds.Internal.Variational
