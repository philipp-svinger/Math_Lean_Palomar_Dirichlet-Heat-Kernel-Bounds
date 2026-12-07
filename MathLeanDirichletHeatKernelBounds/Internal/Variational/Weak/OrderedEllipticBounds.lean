/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.OrderedEllipticComparison

/-! Constant comparison bounds for actual elliptic variational inequalities. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ENNReal

private theorem orderedElliptic_constant_memLocalEnergy {d : ℕ} {s : ℝ}
    (D : Set (Space d)) (hDbounded : Bornology.IsBounded D) (c : ℝ) :
    MemLocalEnergy s D univ (fun _ : Space d => c) := by
  have hDfinite : (volume : Measure (Space d)) D < ∞ := hDbounded.measure_lt_top
  let : IsFiniteMeasure ((volume : Measure (Space d)).restrict D) :=
    isFiniteMeasure_restrict.mpr hDfinite.ne
  have hEnergy : fractionalEnergy s D univ (fun _ : Space d => c) = 0 := by
    simp [fractionalEnergy]
  refine ⟨aemeasurable_const, ?_, ?_⟩
  · exact MemLp.of_bound (by fun_prop) |c| (by
      filter_upwards [] with x
      simp)
  · rw [hEnergy]
    exact ENNReal.zero_lt_top

private theorem orderedElliptic_energyForm_const_left_eq_zero {d : ℕ}
    (K : Kernel d) (t c : ℝ) (w : Space d → ℝ) :
    energyForm K t (fun _ : Space d => c) w = 0 := by
  simp [energyForm]

/-- An elliptic subsolution bounded above by a constant on the exterior and
with nonpositive dual data on every nonnegative energy test is bounded above
by that constant throughout the whole space. -/
theorem orderedElliptic_le_const {d : ℕ} (hd : 0 < d)
    {s lambda Lambda : ℝ} {K : Kernel d} (hs : 0 < s)
    (D : Set (Space d)) (hD : IsOpen D) (hDbounded : Bornology.IsBounded D)
    (hK : IsEllipticKernel s lambda Lambda K)
    (hlambda : 0 < lambda) (hlambdaLambda : lambda ≤ Lambda) (t c : ℝ)
    (u : Space d → ℝ) (hu : MemLocalEnergy s D univ u)
    (hExterior : ∀ᵐ x ∂(volume : Measure (Space d)).restrict Dᶜ, u x ≤ c)
    (G : HsZero d s D →L[ℝ] ℝ)
    (hG : ∀ w : HsZero d s D,
      (0 : Space d → ℝ) ≤ᵐ[volume]
        (Hs.toL2 s (w : Hs d s) : Space d → ℝ) → G w ≤ 0)
    (hForm : ∀ w : HsZero d s D,
      (0 : Space d → ℝ) ≤ᵐ[volume]
        (Hs.toL2 s (w : Hs d s) : Space d → ℝ) →
        energyForm K t u (energyTestRep w) ≤ G w) :
    u ≤ᵐ[volume] (fun _ : Space d => c) := by
  exact orderedElliptic_comparison hd hs D hD hDbounded hK hlambda
    hlambdaLambda t u (fun _ => c) hu
    (orderedElliptic_constant_memLocalEnergy D hDbounded c) hExterior G 0
    (by
      intro w hw
      exact hG w hw)
    (by
      intro w hw
      exact hForm w hw)
    (by
      intro w hw
      change (0 : ℝ) ≤ energyForm K t (fun _ : Space d => c) (energyTestRep w)
      rw [orderedElliptic_energyForm_const_left_eq_zero])

/-- An elliptic supersolution bounded below by a constant on the exterior and
with nonnegative dual data on every nonnegative energy test is bounded below
by that constant throughout the whole space. -/
theorem orderedElliptic_const_le {d : ℕ} (hd : 0 < d)
    {s lambda Lambda : ℝ} {K : Kernel d} (hs : 0 < s)
    (D : Set (Space d)) (hD : IsOpen D) (hDbounded : Bornology.IsBounded D)
    (hK : IsEllipticKernel s lambda Lambda K)
    (hlambda : 0 < lambda) (hlambdaLambda : lambda ≤ Lambda) (t c : ℝ)
    (u : Space d → ℝ) (hu : MemLocalEnergy s D univ u)
    (hExterior : ∀ᵐ x ∂(volume : Measure (Space d)).restrict Dᶜ, c ≤ u x)
    (G : HsZero d s D →L[ℝ] ℝ)
    (hG : ∀ w : HsZero d s D,
      (0 : Space d → ℝ) ≤ᵐ[volume]
        (Hs.toL2 s (w : Hs d s) : Space d → ℝ) → 0 ≤ G w)
    (hForm : ∀ w : HsZero d s D,
      (0 : Space d → ℝ) ≤ᵐ[volume]
        (Hs.toL2 s (w : Hs d s) : Space d → ℝ) →
        G w ≤ energyForm K t u (energyTestRep w)) :
    (fun _ : Space d => c) ≤ᵐ[volume] u := by
  exact orderedElliptic_comparison hd hs D hD hDbounded hK hlambda
    hlambdaLambda t (fun _ => c) u
    (orderedElliptic_constant_memLocalEnergy D hDbounded c) hu hExterior 0 G
    (by
      intro w hw
      exact hG w hw)
    (by
      intro w hw
      change energyForm K t (fun _ : Space d => c) (energyTestRep w) ≤ 0
      rw [orderedElliptic_energyForm_const_left_eq_zero])
    (by
      intro w hw
      exact hForm w hw)

end MathLeanDirichletHeatKernelBounds.Internal.Variational
