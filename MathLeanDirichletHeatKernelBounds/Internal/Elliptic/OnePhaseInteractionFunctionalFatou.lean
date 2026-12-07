/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.EnergyForm
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.OnePhaseFunctionalFatou
public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.OnePhaseInteractionActiveEnergy
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.Lebesgue.Map

/-! Fatou lower semicontinuity for the literal active interaction functional
on genuine, possibly non-global-L² interaction lifts. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open MeasureTheory Filter Set
open MathLeanDirichletHeatKernelBounds.Internal.Variational
open scoped ENNReal Topology

variable {d : ℕ}

/-- A bounded sequence of genuine interaction lifts satisfies lower
semicontinuity of the actual active kernel energy plus the strict positivity
phase cost. The kernel integral is restricted to precisely the pairs touching
`D`; no global `L²` or global self-energy assumption is imposed. -/
theorem onePhase_interactionLift_functional_le_of_ae_and_bound
    (hd : 0 < d) {s lower upper : ℝ} {K : Kernel d}
    (hK : IsEllipticKernel s lower upper K) (hlower : 0 < lower)
    (hupper : lower ≤ upper) (t : ℝ) (D : Set (Space d))
    (hD : MeasurableSet D)
    (hDfin : (volume : Measure (Space d)) D < ⊤)
    (M C : ℝ) (hM : 0 ≤ M)
    (u : ℕ → Variational.InteractionLift d s D)
    (v : Variational.InteractionLift d s D)
    (hae : ∀ᵐ x ∂(volume : Measure (Space d)),
      Tendsto (fun n => u n x) atTop (𝓝 (v x)))
    (hbudget : ∀ n,
      (∫ z in (Dᶜ ×ˢ Dᶜ)ᶜ,
        energyIntegrand K t (u n) (u n) z) +
        M * ((volume : Measure (Space d)) (D ∩ {x | 0 < u n x})).toReal ≤ C) :
    (∫ z in (Dᶜ ×ˢ Dᶜ)ᶜ,
        energyIntegrand K t v v z) +
      M * ((volume : Measure (Space d)) (D ∩ {x | 0 < v x})).toReal ≤ C := by
  let A : Set (Space d × Space d) := (Dᶜ ×ˢ Dᶜ)ᶜ
  let U : ℕ → Space d → ℝ := fun n => u n
  let V : Space d → ℝ := v
  have hEnergy (w : Variational.InteractionLift d s D) :
      (∫⁻ z in A, ENNReal.ofReal ((w z.1 - w z.2) ^ 2) * K t z.1 z.2) =
        ENNReal.ofReal (∫ z in A, energyIntegrand K t w w z) := by
    obtain ⟨hFin, hEq⟩ := interactionLift_activeKernelEnergy_eq_integral
      hd hK hlower hupper t D hD w
    rw [← hEq, ENNReal.ofReal_toReal hFin.ne]
  have hEn0 (w : Variational.InteractionLift d s D) : 0 ≤ ∫ z in A, energyIntegrand K t w w z := by
    apply integral_nonneg
    intro z
    change 0 ≤ (w z.1 - w z.2) * (w z.1 - w z.2) * (K t z.1 z.2).toReal
    rw [← pow_two]
    exact mul_nonneg (sq_nonneg _) ENNReal.toReal_nonneg
  have hPhase (f : Space d → ℝ) : 0 ≤ M * (volume (D ∩ {x | 0 < f x})).toReal :=
    mul_nonneg hM ENNReal.toReal_nonneg
  have hC := (add_nonneg (hEn0 (u 0)) (hPhase (U 0))).trans (hbudget 0)
  have hBudget (n : ℕ) : (∫⁻ z in A, ENNReal.ofReal ((U n z.1 - U n z.2) ^ 2) * K t z.1 z.2) +
      ENNReal.ofReal M * volume (D ∩ {x | 0 < U n x}) ≤ ENNReal.ofReal C := by
    rw [show (∫⁻ z in A, ENNReal.ofReal ((U n z.1 - U n z.2) ^ 2) * K t z.1 z.2) =
      ENNReal.ofReal (∫ z in A, energyIntegrand K t (u n) (u n) z) from hEnergy (u n),
      onePhase_phase_mul_ofReal hDfin (U n) hM, ← ENNReal.ofReal_add (hEn0 (u n)) (hPhase (U n))]
    exact ENNReal.ofReal_le_ofReal (hbudget n)
  have h := onePhase_kernel_phase_bound hd hK t hD U V
    (fun n => by simpa only [Measure.restrict_univ] using (u n).localEnergy.1)
    (by simpa only [Measure.restrict_univ] using v.localEnergy.1) hae M hBudget
  rw [show (∫⁻ z in A, ENNReal.ofReal ((V z.1 - V z.2) ^ 2) * K t z.1 z.2) =
    ENNReal.ofReal (∫ z in A, energyIntegrand K t v v z) from hEnergy v,
    onePhase_phase_mul_ofReal hDfin V hM, ← ENNReal.ofReal_add (hEn0 v) (hPhase V)] at h
  simpa only [ENNReal.toReal_ofReal (add_nonneg (hEn0 v) (hPhase V)), ENNReal.toReal_ofReal hC]
    using ENNReal.toReal_mono ENNReal.ofReal_ne_top h

end MathLeanDirichletHeatKernelBounds.Internal

end
