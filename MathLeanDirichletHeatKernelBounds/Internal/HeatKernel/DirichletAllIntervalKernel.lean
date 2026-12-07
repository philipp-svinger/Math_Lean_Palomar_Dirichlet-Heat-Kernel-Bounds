/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.DirichletIntervalAdjointRepresentation
public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.DirichletIntervalDuality
public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.DirichletIntervalDensityContinuity

/-! The arbitrary-time kernel and dual representation in Proposition 9.1. -/

@[expose] public section
noncomputable section
namespace MathLeanDirichletHeatKernelBounds.Internal.HeatKernel
open Filter MeasureTheory Set
open scoped Topology

/-- Proposition 9.1 for bounded open sets. A single ambient density represents
both Cauchy problems on every finite interval and composes pointwise.
The independently constructed kernel of the reflected coefficients is its transpose. -/
theorem bounded_open_dirichlet_interval_kernel_exists
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (Ω : Set (Space d)) (hΩ : IsOpen Ω) (hBounded : Bornology.IsBounded Ω)
    (K : Kernel d) (hK : IsEllipticKernel s lower upper K) :
    ∃ p : ℝ → ℝ → Space d → Space d → ℝ,
      (∀ (a b : ℝ), a < b →
        ContinuousOn (fun z : ℝ × Space d × Space d => p a z.1 z.2.1 z.2.2)
          (Ioo a b ×ˢ (Ω ×ˢ Ω))) ∧
      (∀ (a b : ℝ), a < b → ∀ x y, 0 ≤ p a b x y) ∧
      (∀ (a b : ℝ), a < b → ∀ x y, x ∉ Ω ∨ y ∉ Ω → p a b x y = 0) ∧
      (∀ (a b : ℝ), a < b → ∀ x, (∫ y in Ω, p a b x y) ≤ 1) ∧
      (∀ (a m b : ℝ), a < m → m < b → ∀ x y,
        Integrable (fun z => p m b x z * p a m z y) (volume.restrict Ω) ∧
          p a b x y = ∫ z in Ω, p m b x z * p a m z y) ∧
      (∀ (a b : ℝ), a < b → ∀ f : Lp ℝ 2 (volume.restrict Ω),
        dirichlet_evolution_solution s K Ω a b f (fun z => ∫ y in Ω, p a z.1 z.2 y * f y)) ∧
      (∀ (a b : ℝ), a < b → ∀ f : Lp ℝ 2 (volume.restrict Ω),
        ∃ u : SpaceTime d → ℝ,
          (∀ τ ∈ Ioo (0 : ℝ) (b-a), ∀ y, u (τ,y) = ∫ x in Ω, p (b-τ) b x y * f x) ∧
          dirichlet_evolution_solution s (reverseKernel 0 b K) Ω 0 (b-a) f u ∧
          Tendsto (fun t => eLpNorm (fun y => u (b-t,y) - f y) 2 (volume.restrict Ω))
            (𝓝[<] b) (𝓝 0)) ∧
      ∀ (a b : ℝ) (hab : a < b),
        let hRev := IsEllipticKernel.reverse hK a b
        ∀ kRev : ContinuousEndpointKernel Ω
            (dirichlet_evolution_operator hd hs hs₁ Ω hΩ hBounded hRev hlower hupper a b hab.le)
            (dirichlet_adjoint_evolution_operator hd hs hs₁ Ω hΩ hBounded hRev hlower hupper a b
              hab.le),
          ∀ x y, p a b x y = kRev.ambientDensity y x := by
  classical
  obtain ⟨k,hCK⟩ := dirichlet_transition_kernels_on_all_intervals_exist hd hs hs₁ hds
    hlower hupper Ω hΩ hBounded K hK
  let p (a b : ℝ) (x y : Space d) :=
    if hab : a < b then (k ⟨(a,b),hab⟩).ambientDensity x y else 0
  have hVal (a b : ℝ) (hab : a < b) (x y : Space d) :
      p a b x y = (k ⟨(a,b),hab⟩).ambientDensity x y := dite_eq_left hab
  have hZero (a b : ℝ) (hab : a < b) (x y : Space d) (h : x ∉ Ω ∨ y ∉ Ω) :
      p a b x y = 0 := (hVal a b hab x y).trans ((k _).ambientDensity_eq_zero h)
  refine ⟨p, ?_, ?_, hZero, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b hab
    exact dirichlet_interval_density_continuous hd hs hs₁ hds hlower hupper Ω hΩ hBounded K hK k a
      b hab
  · intro a b hab x y
    exact (hVal a b hab x y).symm ▸ (k _).ambientDensity_nonneg x y
  · intro a b hab x
    simpa only [hVal a b hab] using (k ⟨(a,b),hab⟩).ambientDensity_row_mass_le_one x
  · intro a m b ham hmb x y
    by_cases hx : x ∈ Ω
    · by_cases hy : y ∈ Ω
      · simpa only [hVal a b (ham.trans hmb), hVal m b hmb, hVal a m ham,
          ContinuousEndpointKernel.ambientDensity_of_mem _ hx hy,
          ContinuousEndpointKernel.ambientDensity_row _ hx,
          fun z => (k ⟨(a,m),ham⟩).ambientDensity_column z hy] using
          hCK a m b ham hmb ⟨x,hx⟩ ⟨y,hy⟩
      · simp only [fun z => hZero a m ham z y (Or.inr hy),
          hZero a b (ham.trans hmb) x y (Or.inr hy), mul_zero, integral_zero]
        exact ⟨integrable_zero _ _ _, trivial⟩
    · simp only [fun z => hZero m b hmb x z (Or.inl hx),
        hZero a b (ham.trans hmb) x y (Or.inl hx), zero_mul, integral_zero]
      exact ⟨integrable_zero _ _ _, trivial⟩
  · intro a b hab f
    have h := dirichlet_interval_row_integral_solution hd hs hs₁ hds
      hlower hupper Ω hΩ hBounded K hK k a b hab f
    convert h using 1
    funext z
    by_cases ht : a < z.1
    · simp only [hVal a z.1 ht, dite_eq_left ht]
      by_cases hx : z.2 ∈ Ω
      · simp only [ContinuousEndpointKernel.ambientDensity_row _ hx, kernelSectionZero_of_mem _ hx]
      · simp only [fun y => (k ⟨(a,z.1),ht⟩).ambientDensity_eq_zero (x := z.2) (y := y) (Or.inl hx),
          zero_mul, integral_zero, kernelSectionZero, dite_eq_right hx]
    · simp only [p, dite_eq_right ht, zero_mul, integral_zero]
  · intro a b hab f
    obtain ⟨u, hInt, hSol, hTerm⟩ := dirichlet_interval_adjoint_representation
      hd hs hs₁ hds hlower hupper Ω hΩ hBounded K hK k a b hab f
    refine ⟨u, ?_, hSol, hTerm⟩
    intro τ hτ y
    rw [hInt τ hτ y]
    have ht := sub_lt_self b hτ.1
    by_cases hy : y ∈ Ω
    · simp only [dite_eq_left hy, hVal (b-τ) b ht,
        fun z => (k ⟨(b-τ,b),ht⟩).ambientDensity_column z hy]
    · simp only [dite_eq_right hy, fun x => hZero (b-τ) b ht x y (Or.inr hy), zero_mul,
        integral_zero]
  · intro a b hab hRev kRev x y
    exact (hVal a b hab x y).trans (dirichlet_interval_kernel_transpose_zero_extended
      hd hs hs₁ hab hlower hupper Ω hΩ hBounded hK (k ⟨(a,b),hab⟩) kRev x y)

end MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

end
