/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.Exterior
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.OrderedEllipticComparison

/-! The weak maximum principle on the actual interaction-energy carrier. -/

@[expose] public section
noncomputable section
namespace MathLeanDirichletHeatKernelBounds.Internal
open MeasureTheory Set
open Variational
open scoped ENNReal

/-- Nonnegative exterior values and the actual homogeneous elliptic equation
force nonnegativity of the interaction lift throughout space. -/
theorem interactionLift_nonnegative_of_harmonic
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ} (hs : 0 < s)
    {K : Kernel d} (hK : IsEllipticKernel s lower upper K)
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (t : ℝ) (D : Set (Space d)) (hD : IsOpen D) (hbD : Bornology.IsBounded D)
    (u : InteractionLift d s D)
    (hexterior : ∀ᵐ x ∂(volume : Measure (Space d)).restrict Dᶜ, 0 ≤ u x)
    (hform : ∀ p : HsZero d s D,
      energyForm K t u (Hs.toL2 s (p : Hs d s)) = 0) :
    ∀ᵐ x ∂(volume : Measure (Space d)), 0 ≤ u x := by
  have hzero : MemLocalEnergy s D univ (0 : Space d → ℝ) := by
    refine ⟨aemeasurable_const, MemLp.zero, ?_⟩
    simp only [fractionalEnergy, Pi.zero_apply,
      sub_self, zero_pow (by decide : 2 ≠ 0), zero_div, ENNReal.ofReal_zero,
      lintegral_zero, ENNReal.zero_lt_top]
  have h := orderedElliptic_comparison hd hs D hD hbD hK hlower hupper t
    (0 : Space d → ℝ) (u : Space d → ℝ) hzero u.localEnergy hexterior
    (0 : HsZero d s D →L[ℝ] ℝ) 0
    (by intro p _hp; rfl)
    (by
      intro p _hp
      simp only [energyForm, Pi.zero_apply, sub_self, zero_mul,
        integral_zero, mul_zero, _root_.zero_apply]
      exact le_rfl)
    (by
      intro p _hp
      have heq : energyForm K t u (energyTestRep p) = 0 :=
        (energyForm_congr_ae K t Filter.EventuallyEq.rfl
          (energyTestRep_spec hD.measurableSet p).1).trans (hform p)
      simpa only [_root_.zero_apply] using heq.ge)
  exact h

end MathLeanDirichletHeatKernelBounds.Internal
