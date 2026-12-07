/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.DirichletInitialMassHarnack
public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.DirichletEvaluationWeakSolution
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.RadialIntegrals

/-! A quantitative one-step lower bound for the actual Dirichlet operators. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

open Filter MeasureTheory Metric Set Variational
open scoped ENNReal InnerProductSpace

/-- The exact Dirichlet operator at one fitted step is bounded from below on
the interior ball whenever the initial cutoff moment is large enough. -/
theorem dirichlet_cutoff_survival_step_exists
    {d : ℕ} (hd : 0 < d) {s lower upper m M : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hlower : 0 < lower) (hupper : lower ≤ upper)
    (hm : 0 < m) (hM : 0 ≤ M) :
    ∃ c : ℝ, 0 < c ∧
      ∀ (a R : ℝ) (hR : 0 < R),
      let b := a + (3 / 2) * R ^ (2 * s)
      let r := R / 8
      ∀ (Ω : Set (Space d)) (hΩ : IsOpen Ω) (hBounded : Bornology.IsBounded Ω)
      (x : Space d) (hFit : ball x (16 * R / 7) ⊆ Ω),
      ∀ (hSmall : ball x (2 * r) ⊆ Ω) (K : Kernel d) (hK : IsEllipticKernel s lower upper K),
      let μ := (volume : Measure (Space d)).restrict Ω
      let H := Lp ℝ 2 μ
      let S := Ioc a b ×ˢ Ω
      ∀ (ev : S → H →L[ℝ] ℝ), Continuous ev →
        (∀ (t : ℝ) (ht : t ∈ Ioc a b) (g : H), ∀ᵐ y ∂μ, ∀ hy : y ∈ Ω,
          ev ⟨(t, y), ⟨ht, hy⟩⟩ g =
            dirichlet_evolution_operator hd hs hs₁ Ω hΩ hBounded hK hlower hupper
              a t ht.1.le g y) →
        ∀ (f : H), 0 ≤ᵐ[μ] (f : Space d → ℝ) →
          ‖f‖ ^ 2 ≤ M * r ^ d →
          m * r ^ d ≤ ⟪f, (energyTriple hd s hs hs₁ Ω hΩ).inclusion
            (dirichletBallCutoffTest hd s hs hs₁ Ω hΩ x r (by positivity) hSmall)⟫_ℝ →
          ∀ y, ∀ hy : y ∈ ball x (3 * R / 8),
            c ≤ ev ⟨(b, y), ⟨⟨lt_add_of_pos_right a
              (mul_pos (by norm_num) (Real.rpow_pos_of_pos hR _)), le_rfl⟩,
              ((ball_subset_ball (by linarith only [hR] : 3 * R / 8 ≤ 16 * R / 7)).trans hFit)
                hy⟩⟩ f := by
  obtain ⟨c, hc, hMass⟩ := dirichlet_initial_cutoff_mass_to_pointwise_exists
    hd hs hs₁ hlower hupper hm hM
  refine ⟨c, hc, ?_⟩
  intro a R hR b r Ω hΩ hBounded x hFit hSmall K hK μ H S ev he hSec f hf hNorm hMom y hy
  have hp : 0 < R ^ (2 * s) := Real.rpow_pos_of_pos hR _
  have hab : a < b := by dsimp only [b]; linarith only [hp]
  obtain ⟨w, hw, hZero, hEval⟩ := dirichlet_continuous_evaluation_weak_solution_exists
    hd hs hs₁ hab Ω hΩ hBounded hK hlower hupper ev he hSec f
  have hCont : ContinuousOn w S := continuousOn_iff_continuous_domRestrict.mpr
    ((he.clm_apply continuous_const).congr (fun z => (hEval z).symm))
  have hwSec (t : ℝ) (ht : t ∈ Ioo a b) : (fun y => w (t, y)) =ᵐ[μ]
      (dirichlet_evolution_operator hd hs hs₁ Ω hΩ hBounded hK hlower hupper
        a t ht.1.le f : Space d → ℝ) := by
    have ht' : t ∈ Ioc a b := Ioo_subset_Ioc_self ht
    filter_upwards [hSec t ht' f, ae_restrict_mem hΩ.measurableSet] with z hz hzΩ
    exact (hEval ⟨(t, z), ⟨ht', hzΩ⟩⟩).trans (hz hzΩ)
  have hLower := hMass a R hR Ω hΩ hBounded x hFit hSmall K hK w f hw hCont
    (fun z hz => hZero z (fun hz' => hz hz'.2)) hwSec hf hNorm hMom y hy
  have hyΩ : y ∈ Ω :=
    hFit (ball_subset_ball (by linarith only [hR] : 3 * R / 8 ≤ 16 * R / 7) hy)
  exact hLower.trans_eq (hEval ⟨(b, y), ⟨⟨hab, le_rfl⟩, hyΩ⟩⟩)

end MathLeanDirichletHeatKernelBounds.Internal.HeatKernel
