/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.GlobalPointwiseComparison
public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.WholeSpaceEndpointDensity
public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.WholeSpaceSharpUpper

/-! The pointwise Dirichlet–Cauchy comparison in Proposition 9.2. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

open Filter MeasureTheory Metric Set Variational
open scoped InnerProductSpace

/-- Positivity of the full evolution on ball indicators forces every continuous
representing density to be nonnegative at each spatial pair. -/
theorem wholeSpace_endpoint_density_nonnegative
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hlower : 0 < lower) (hupper : lower ≤ upper)
    {K : Kernel d} (hK : IsEllipticKernel s lower upper K) {a b : ℝ} (hab : a < b)
    {p : Space d × Space d → ℝ} (hp : Continuous p)
    (hrep : ∀ f : WholeSpaceL2 d, ∀ᵐ z ∂volume,
      wholeSpaceEndpointEvolution hd hs hs₁ hK hlower hupper a b hab.le f z =
        ∫ w, p (z, w) * f w) (x y : Space d) : 0 ≤ p (x, y) := by
  have h := wholeSpace_density_le_of_ball_integrals hp.neg x y (c := 0) zero_lt_one
  apply neg_nonpos.mp
  apply h
  intro r hr _
  simp only [Pi.neg_apply, integral_neg, zero_mul, neg_nonpos]
  rw [wholeSpace_density_ball_pairing hrep x y r r, wholeSpace_inner_ballIndicator_eq_integral]
  obtain ⟨hi, hn, _, _⟩ := wholeSpaceBallIndicator_data y r
  have hPos := (wholeSpace_full_evolution_l1_contraction hd hs hs₁ hK hlower hupper hab.le
    (wholeSpaceBallIndicator y r) hi hn).1
  exact integral_nonneg_of_ae (ae_restrict_of_ae hPos)

/-- The same whole-space density controls the zero-extended Dirichlet density
on every bounded open domain for the same coefficients and ordered times. The
structural constant precedes the kernel, time interval and domain. -/
theorem dirichlet_cauchy_pointwise_comparison_exists
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hlower : 0 < lower) (hupper : lower ≤ upper) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (K : Kernel d) (hK : IsEllipticKernel s lower upper K) (a b : ℝ) (hab : a < b),
      ∃ ρ : ContinuousL2OperatorDensity
          (wholeSpaceEndpointEvolution hd hs hs₁ hK hlower hupper a b hab.le),
        (∀ y, MemLp (fun x => ρ.density (x, y)) 2 volume) ∧
        (∀ f : WholeSpaceL2 d, Continuous (fun x => ∫ y, ρ.density (x, y) * f y)) ∧
        (∀ x y, ρ.density (x, y) ≤ C * wholeSpaceHeatKernelProfile s (b - a) x y) ∧
        ∀ (Ω : Set (Space d)) (hΩ : IsOpen Ω) (hBounded : Bornology.IsBounded Ω)
          {Q : Lp ℝ 2 (volume.restrict Ω) →L[ℝ] Lp ℝ 2 (volume.restrict Ω)}
          (k : ContinuousEndpointKernel Ω
            (dirichlet_evolution_operator hd hs hs₁ Ω hΩ hBounded hK hlower hupper a b hab.le) Q)
          (x y : Space d), k.ambientDensity x y ≤ ρ.density (x, y) := by
  obtain ⟨C, hC, hUpper⟩ := wholeSpace_endpoint_stable_upper_exists hd hs hs₁ hlower hupper
  refine ⟨C, hC, ?_⟩
  intro K hK a b hab
  obtain ⟨p, hp, hrow, hcol, _, hsol⟩ :=
    wholeSpace_endpoint_density_exists hd hs hs₁ hlower hupper hK hab
  let ρ : ContinuousL2OperatorDensity
      (wholeSpaceEndpointEvolution hd hs hs₁ hK hlower hupper a b hab.le) :=
    ⟨p, hp, wholeSpace_endpoint_density_nonnegative hd hs hs₁ hlower hupper hK hab hp
      (fun f => (hsol f).2), hrow, fun f => (hsol f).2⟩
  refine ⟨ρ, hcol, fun f => (hsol f).1, ?_, ?_⟩
  · apply hUpper K hK a b hab p hp
    intro x y r _
    exact wholeSpace_density_ball_pairing (fun f => (hsol f).2) x y r r
  · intro Ω hΩ hBounded Q k x y
    exact dirichlet_ambientDensity_le_wholeSpace_evolution_density hd hs hs₁ hab
      Ω hΩ hBounded hK hlower hupper k ρ x y

/-- The upper estimate on every ordered real time interval follows by passing
through the actual whole-space density. No regularity of the domain boundary
enters the comparison. -/
theorem dirichlet_endpoint_rough_upper_all_times_exists
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hlower : 0 < lower) (hupper : lower ≤ upper) :
    ∃ C : ℝ, 0 < C ∧ ∀ {a b : ℝ} (hab : a < b)
      (Ω : Set (Space d)) (hΩ : IsOpen Ω) (hBounded : Bornology.IsBounded Ω)
      (K : Kernel d) (hK : IsEllipticKernel s lower upper K)
      {Q : Lp ℝ 2 (volume.restrict Ω) →L[ℝ] Lp ℝ 2 (volume.restrict Ω)}
      (k : ContinuousEndpointKernel Ω
        (dirichlet_evolution_operator hd hs hs₁ Ω hΩ hBounded hK hlower hupper a b hab.le) Q)
      (x y : Ω), k.density (x, y) ≤ C * wholeSpaceHeatKernelProfile s (b - a) x.val y.val := by
  obtain ⟨C, hC, hcompare⟩ :=
    dirichlet_cauchy_pointwise_comparison_exists hd hs hs₁ hlower hupper
  refine ⟨C, hC, ?_⟩
  intro a b hab Ω hΩ hBounded K hK Q k x y
  obtain ⟨ρ, _, _, hupperρ, hdom⟩ := hcompare K hK a b hab
  have hpoint : k.ambientDensity x.val y.val ≤ C * wholeSpaceHeatKernelProfile s (b - a) x.val
    y.val :=
    (hdom Ω hΩ hBounded k x.val y.val).trans (hupperρ x.val y.val)
  rw [k.ambientDensity_of_mem x.property y.property] at hpoint
  exact hpoint

end MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

end
