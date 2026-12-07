/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.Representatives

/-! Reusable mathematical consequences and concrete adapters. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Representatives

open Set MeasureTheory

variable {d : ℕ}

/-- The inside representative and zero exterior give one ambient representative;
its value at an interior space-time point agrees with any other inside version. -/
theorem zero_exterior_reference
    {I : Set ℝ} {Ω : Set (Space d)} (hI : IsOpen I) (hΩ : IsOpen Ω)
    {u v w : SpaceTime d → ℝ}
    (hw : IsContinuousRepresentativeOn (I ×ˢ Ω) u w)
    (hv : ContinuousOn v (I ×ˢ closure Ω))
    (htrace : ∀ t ∈ I, ∀ x ∈ frontier Ω, v (t, x) = 0)
    (hinside : u =ᵐ[volume.restrict (I ×ˢ Ω)] v)
    (houtside : u =ᵐ[volume.restrict (I ×ˢ Ωᶜ)] (fun _ => (0 : ℝ)))
    (t : ℝ) (x : Space d) (ht : t ∈ I) (hx : x ∈ Ω) :
    ∃ ambient : SpaceTime d → ℝ,
      IsContinuousRepresentativeOn (I ×ˢ (univ : Set (Space d))) u ambient ∧
      ambient (t, x) = w (t, x) ∧
      (∀ y ∉ Ω, ambient (t, y) = 0) := by
  classical
  let ambient : SpaceTime d → ℝ := fun z => if z ∈ I ×ˢ Ω then v z else 0
  have ha : IsContinuousRepresentativeOn (I ×ˢ (univ : Set (Space d))) u ambient :=
    continuousRepresentative_zeroExterior hI hΩ hv htrace hinside houtside
  have hsubset : (I ×ˢ Ω : Set (SpaceTime d)) ⊆ I ×ˢ (univ : Set (Space d)) := by
    intro z hz
    exact ⟨hz.1, mem_univ _⟩
  have hpoint : ambient (t, x) = w (t, x) :=
    continuousRepresentative_unique (hI.prod hΩ)
      (continuousRepresentative_restrict hsubset ha) hw
      (show (t, x) ∈ I ×ˢ Ω from ⟨ht, hx⟩)
  refine ⟨ambient, ha, hpoint, ?_⟩
  intro y hy
  simp [ambient, hy]

end MathLeanDirichletHeatKernelBounds.Internal.Representatives
