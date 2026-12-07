/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.Exterior
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.EnergyCompactness

/-! Restriction of an actual harmonic interaction lift to a smaller domain. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open MeasureTheory Set Variational

private theorem harmonic_restriction_inclusion_coe
    {d : ℕ} {s : ℝ} {D E : Set (Space d)}
    (hDE : D ⊆ E) (p : HsZero d s D) :
    (HsZero.mono s hDE p : Hs d s) = (p : Hs d s) := by
  unfold HsZero.mono
  exact Submodule.coe_inclusion _ p

/-- Restricting the equation region preserves its actual harmonic equation.
The function and exterior tail are unchanged, and each smaller-domain test
is included in the original zero-exterior space. -/
theorem exists_harmonic_interactionLift_restrict
    {d : ℕ} {s : ℝ} (K : Kernel d) (t : ℝ)
    {D E : Set (Space d)} (hDE : D ⊆ E)
    (u : InteractionLift d s E)
    (hform : ∀ p : HsZero d s E,
      energyForm K t u (Hs.toL2 s (p : Hs d s)) = 0) :
    ∃ v : InteractionLift d s D,
      (∀ x, v x = u x) ∧
      ∀ p : HsZero d s D,
        energyForm K t v (Hs.toL2 s (p : Hs d s)) = 0 := by
  let v : InteractionLift d s D :=
    ⟨u.toFun, u.localEnergy.mono hDE Set.Subset.rfl, u.tail⟩
  have hvfun : (v : Space d → ℝ) = (u : Space d → ℝ) := rfl
  refine ⟨v, fun _ => rfl, ?_⟩
  intro p
  rw [hvfun]
  have heq := congrArg
    (fun q : Hs d s => energyForm K t (u : Space d → ℝ) (Hs.toL2 s q))
    (harmonic_restriction_inclusion_coe hDE p)
  exact heq.symm.trans (hform (HsZero.mono s hDE p))

end MathLeanDirichletHeatKernelBounds.Internal
