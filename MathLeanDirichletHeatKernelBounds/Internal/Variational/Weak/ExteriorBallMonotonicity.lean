/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.ExteriorBallEvolution
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.PublicHomogeneousComparison

/-! Monotone dependence on the amplitude of actual separated exterior-ball
parabolic solutions, obtained by constructing both solutions and comparing
them in the full interaction-energy class. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ENNReal

/-- Construct two actual homogeneous solutions for ordered measurable-time
exterior-ball amplitudes and ordered initial traces. Their literal exterior
data, continuous interior traces, every-time L² sections, initial values, and
full interaction energies are retained. Comparison is proved for these
constructed solutions, with no critical dimension restriction. The additional
right initial-trace convergence remains available from the existence theorem. -/
theorem exteriorBall_parabolic_amplitude_monotone
    {d : ℕ} (hd : 0 < d) {s lambda Lambda a b : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hab : a < b)
    (D B : Set (Space d)) (hD : IsOpen D) (hB : MeasurableSet B)
    (hbD : Bornology.IsBounded D) (hbB : Bornology.IsBounded B)
    (δ : ℝ) (hδ : 0 < δ)
    (hsep : ∀ x ∈ D, ∀ y ∈ B, δ ≤ ‖x - y‖)
    (K : Kernel d) (hElliptic : IsEllipticKernel s lambda Lambda K)
    (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda)
    (c₁ c₂ : ℝ → ℝ)
    (hc₁ : MemLp c₁ 2 (volume.restrict (Ioo a b)))
    (hc₂ : MemLp c₂ 2 (volume.restrict (Ioo a b)))
    (hAmplitude : ∀ t ∈ Ioo a b, c₁ t ≤ c₂ t)
    (h₀₁ h₀₂ : Lp ℝ 2 (volume.restrict D))
    (hInitial : (h₀₁ : Space d → ℝ) ≤ᵐ[volume.restrict D]
      (h₀₂ : Space d → ℝ)) :
    ∃ (u v : SpaceTime d → ℝ)
      (hᵤ hᵥ : ℝ → Lp ℝ 2 (volume.restrict D)),
      IsWeakSolution s K (Ioo a b) D u (fun _ => 0) ∧
      IsWeakSolution s K (Ioo a b) D v (fun _ => 0) ∧
      (∀ t x, x ∉ D →
        u (t, x) = c₁ t * B.indicator (fun _ => (1 : ℝ)) x) ∧
      (∀ t x, x ∉ D →
        v (t, x) = c₂ t * B.indicator (fun _ => (1 : ℝ)) x) ∧
      ContinuousOn hᵤ (Icc a b) ∧ ContinuousOn hᵥ (Icc a b) ∧
      hᵤ a = h₀₁ ∧ hᵥ a = h₀₂ ∧
      (∀ t, ∃ hm : MemLp (fun x => u (t, x)) 2 (volume.restrict D),
        hm.toLp (fun x => u (t, x)) = hᵤ t) ∧
      (∀ t, ∃ hm : MemLp (fun x => v (t, x)) 2 (volume.restrict D),
        hm.toLp (fun x => v (t, x)) = hᵥ t) ∧
      (∫⁻ t in Ioo a b,
        fractionalEnergy s D univ (fun x => u (t, x))) < (∞ : ℝ≥0∞) ∧
      (∫⁻ t in Ioo a b,
        fractionalEnergy s D univ (fun x => v (t, x))) < (∞ : ℝ≥0∞) ∧
      (∀ t ∈ Icc a b,
        (hᵤ t : Space d → ℝ) ≤ᵐ[volume.restrict D]
          (hᵥ t : Space d → ℝ)) ∧
      u ≤ᵐ[(volume : Measure (SpaceTime d)).restrict
        (Ioo a b ×ˢ D)] v := by
  obtain ⟨u, hᵤ, hu, houtᵤ, hᵤcont, hᵤinitial, hᵤsections, hᵤEnergy, _⟩ :=
    exteriorBall_parabolic_solution_exists hd hs0 hs1 hab D B hD hB hbD hbB
      δ hδ hsep K hElliptic hlambda hLambda c₁ hc₁ h₀₁
  obtain ⟨v, hᵥ, hv, houtᵥ, hᵥcont, hᵥinitial, hᵥsections, hᵥEnergy, _⟩ :=
    exteriorBall_parabolic_solution_exists hd hs0 hs1 hab D B hD hB hbD hbB
      δ hδ hsep K hElliptic hlambda hLambda c₂ hc₂ h₀₂
  have hᵤtrace : ∀ᵐ t ∂(volume.restrict (Ioo a b)),
      (hᵤ t : Space d → ℝ) =ᵐ[volume.restrict D]
        (fun x => u (t, x)) := by
    exact Filter.Eventually.of_forall fun t => by
      obtain ⟨hm, heq⟩ := hᵤsections t
      rw [← heq]
      exact hm.coeFn_toLp
  have hᵥtrace : ∀ᵐ t ∂(volume.restrict (Ioo a b)),
      (hᵥ t : Space d → ℝ) =ᵐ[volume.restrict D]
        (fun x => v (t, x)) := by
    exact Filter.Eventually.of_forall fun t => by
      obtain ⟨hm, heq⟩ := hᵥsections t
      rw [← heq]
      exact hm.coeFn_toLp
  have hExterior : u ≤ᵐ[(volume : Measure (SpaceTime d)).restrict
      (Ioo a b ×ˢ Dᶜ)] v := by
    filter_upwards [ae_restrict_mem
      (measurableSet_Ioo.prod hD.measurableSet.compl)] with z hz
    have hᵤout := houtᵤ z.1 z.2 hz.2
    have hᵥout := houtᵥ z.1 z.2 hz.2
    calc
      u z = c₁ z.1 * B.indicator (fun _ => (1 : ℝ)) z.2 := hᵤout
      _ ≤ c₂ z.1 * B.indicator (fun _ => (1 : ℝ)) z.2 := by
        by_cases hzB : z.2 ∈ B
        · simpa only [Set.indicator_of_mem hzB, mul_one] using
            hAmplitude z.1 hz.1
        · simp only [Set.indicator_of_notMem hzB, mul_zero, le_rfl]
      _ = v z := hᵥout.symm
  have hInitialTrace : (hᵤ a : Space d → ℝ) ≤ᵐ[volume.restrict D]
      (hᵥ a : Space d → ℝ) := by
    rw [hᵤinitial, hᵥinitial]
    exact hInitial
  have hKupper : ∀ t x y, x ≠ y →
      K t x y ≤ ENNReal.ofReal
        (Lambda / ‖x - y‖ ^ ((d : ℝ) + 2 * s)) := by
    intro t x y hxy
    exact (hElliptic.2.2 t x y hxy).2
  have hOrder := weakSolution_zero_comparison_of_fullInteraction
    hd s a b hs0 hs1 hab D u v hu hv hᵤEnergy hᵥEnergy hExterior
    hᵤ hᵥ hInitialTrace hᵤcont hᵥcont hᵤtrace hᵥtrace (hlambda.le.trans hLambda)
    hElliptic.1 hKupper
  exact ⟨u, v, hᵤ, hᵥ, hu, hv, houtᵤ, houtᵥ, hᵤcont, hᵥcont,
    hᵤinitial, hᵥinitial, hᵤsections, hᵥsections, hᵤEnergy, hᵥEnergy,
    hOrder.1, hOrder.2⟩

end MathLeanDirichletHeatKernelBounds.Internal.Variational
