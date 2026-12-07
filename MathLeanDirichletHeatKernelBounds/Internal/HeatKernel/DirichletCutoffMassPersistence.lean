/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.DirichletInitialCutoff
public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.DirichletEvolutionPositivity
public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.DirichletEvolutionOperator
import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.EvolutionInitialMassPersistence

/-! Quantitative initial mass retention for the genuine Dirichlet evolution. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

open MeasureTheory Metric Set Variational
open scoped ENNReal InnerProductSpace

private theorem nonnegative_form_of_zero_shift
    {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : HilbertTriple V H) (A : MeasurableEnergyForm T) (hω : A.ω = 0) :
    ∀ t v, 0 ≤ A.form t v v := by
  intro t v
  exact (mul_nonneg A.α_pos.le (sq_nonneg ‖v‖)).trans
    (by simpa only [hω, zero_mul, sub_zero] using A.garding t v)

/-- A fixed cutoff moment and a scaled L² bound at the initial time give a
uniform short interval of local mass retention in the original evolution. -/
theorem dirichlet_cutoff_mass_persistence_exists
    {d : ℕ} (hd : 0 < d) {s lower upper m M : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hlower : 0 < lower) (hupper : lower ≤ upper)
    (hm : 0 < m) (hM : 0 ≤ M) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧
      ∀ (Ω : Set (Space d)) (hΩ : IsOpen Ω) (hBounded : Bornology.IsBounded Ω)
      (K : Kernel d) (hK : IsEllipticKernel s lower upper K)
      (z : Space d) (R : ℝ) (hR : 0 < R) (hBall : ball z (2 * R) ⊆ Ω)
      (a b : ℝ) (hab : a < b), b - a ≤ δ * R ^ (2 * s) →
      ∀ (f : Lp ℝ 2 (volume.restrict Ω)), 0 ≤ᵐ[volume.restrict Ω] (f : Space d → ℝ) →
      ‖f‖ ^ 2 ≤ M * R ^ d →
      m * R ^ d ≤ ⟪f, (energyTriple hd s hs hs₁ Ω hΩ).inclusion
        (dirichletBallCutoffTest hd s hs hs₁ Ω hΩ z R hR hBall)⟫_ℝ →
      (m / 2) * R ^ d ≤ ∫ x in ball z (2 * R),
        dirichlet_evolution_operator hd hs hs₁ Ω hΩ hBounded hK hlower hupper a b hab.le f x := by
  let B := dirichletBallCutoffEnergyConstant (d := d) s upper
  have hB : 0 ≤ B := mul_nonneg (by linarith only [hlower, hupper])
    (mul_nonneg (Real.rpow_nonneg (by norm_num) _) ENNReal.toReal_nonneg)
  obtain ⟨δ, hδ, hδ1, hPersistence⟩ :=
    homogeneous_evolution_scaled_initial_moment_ge d s hm hM hB
  refine ⟨δ, hδ, hδ1, ?_⟩
  intro Ω hΩ hBounded K hK z R hR hBall a b hab hTime f hf hfNorm hfMoment
  let T := energyTriple hd s hs hs₁ Ω hΩ
  let A := kernelEnergyForm hd hs hs₁ Ω hΩ hBounded hK hlower hupper
  let v := dirichletBallCutoffTest hd s hs hs₁ Ω hΩ z R hR hBall
  have hA : ∀ t w, 0 ≤ A.form t w w := nonnegative_form_of_zero_shift T A rfl
  have hSymm : ∀ t w v', A.form t w v' = A.form t v' w :=
    kernelEnergyForm_symmetric hd hs hs₁ Ω hΩ hBounded hK hlower hupper
  have hDiag : ∀ t ∈ Ioo a b, A.form t v v ≤ B * R ^ ((d : ℝ) - 2 * s) := by
    intro t _
    exact dirichletBallCutoffTest_energy_bound hd hs hs₁ hlower hupper hK Ω hΩ hBounded z R hR
      hBall t
  have hMoment := hPersistence T A hSymm hA hab hR hTime v f hDiag hfNorm hfMoment
  let g := evolution T A a b hab.le f
  have hg : 0 ≤ᵐ[volume.restrict Ω] (g : Space d → ℝ) := by
    filter_upwards [dirichlet_evolution_nonnegative hd hs hs₁ hab Ω hΩ hBounded hK hlower
      hupper f hf b ⟨hab.le, le_rfl⟩] with x h
    exact h
  have hPair := dirichletBallCutoffTest_pairing_le_ballIntegral
    hd s hs hs₁ Ω hΩ hBounded z R hR hBall g hg
  exact hMoment.trans hPair

end MathLeanDirichletHeatKernelBounds.Internal.HeatKernel
