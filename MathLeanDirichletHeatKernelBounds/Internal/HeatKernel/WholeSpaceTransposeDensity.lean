/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.WholeSpaceRowMass
import Mathlib.MeasureTheory.Integral.Prod

/-! The spatial transpose of the Cauchy density and its column mass. -/

public section
noncomputable section
namespace MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

open Filter MeasureTheory Metric Set Variational
open scoped InnerProductSpace

private theorem integrable_density_on_balls {d : ℕ} {p : Space d × Space d → ℝ}
    (hp : Continuous p) (x y : Space d) (r : ℝ) :
    Integrable p (((volume : Measure (Space d)).restrict (ball x r)).prod
      ((volume : Measure (Space d)).restrict (ball y r))) := by
  rw [Measure.prod_restrict]
  exact (hp.continuousOn.integrableOn_compact
    ((isCompact_closedBall x r).prod (isCompact_closedBall y r))).mono_set
      (Set.prod_mono ball_subset_closedBall ball_subset_closedBall)

private theorem le_of_ball_pair_integrals_eq {d : ℕ} {p q : Space d × Space d → ℝ}
    (hp : Continuous p) (hq : Continuous q)
    (he : ∀ x y : Space d, ∀ r : ℝ, (∫ z in ball x r, ∫ w in ball y r, p (z, w)) =
      ∫ z in ball x r, ∫ w in ball y r, q (z, w)) (x y : Space d) :
    p (x, y) ≤ q (x, y) := by
  apply sub_nonpos.mp
  apply wholeSpace_density_le_of_ball_integrals (hp.sub hq) x y zero_lt_one
  intro r _ _
  have hRow {k : Space d × Space d → ℝ} (hk : Continuous k) (z : Space d) :
      IntegrableOn (fun w => k (z, w)) (ball y r) volume :=
    ((hk.comp (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_compact
      (isCompact_closedBall y r)).mono_set ball_subset_closedBall
  simp only [Pi.sub_apply]
  simp_rw [integral_sub (hRow hp _) (hRow hq _)]
  rw [integral_sub (integrable_density_on_balls hp x y r).integral_prod_left
    (integrable_density_on_balls hq x y r).integral_prod_left, he, sub_self, zero_mul, zero_mul]

/-- For the original time-dependent coefficients and their physical reversal,
every pair of continuous representing kernels is exactly transposed. -/
theorem wholeSpace_endpoint_density_transpose
    {d : ℕ} (hd : 0 < d) {s lower upper a b : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hlower : 0 < lower) (hupper : lower ≤ upper)
    {K : Kernel d} (hK : IsEllipticKernel s lower upper K) (hab : a < b)
    (p : ContinuousL2OperatorDensity
      (wholeSpaceEndpointEvolution hd hs hs₁ hK hlower hupper a b hab.le))
    (q : ContinuousL2OperatorDensity
      (wholeSpaceEndpointEvolution hd hs hs₁ (IsEllipticKernel.reverse hK a b)
        hlower hupper a b hab.le)) (x y : Space d) : p.density (x, y) = q.density (y, x) := by
  let q' := fun z : Space d × Space d => q.density (z.2, z.1)
  have hq' : Continuous q' := q.continuous_density.comp (continuous_snd.prodMk continuous_fst)
  have he (x y : Space d) (r : ℝ) :
      (∫ z in ball x r, ∫ w in ball y r, p.density (z, w)) =
      ∫ z in ball x r, ∫ w in ball y r, q' (z, w) := by
    rw [wholeSpace_density_ball_pairing p.represents]
    calc
      _ = ⟪wholeSpaceBallIndicator y r,
          wholeSpaceEndpointEvolution hd hs hs₁ (IsEllipticKernel.reverse hK a b)
            hlower hupper a b hab.le (wholeSpaceBallIndicator x r)⟫_ℝ :=
        wholeSpace_evolution_reflected_adjoint hd hs hs₁ hK hlower hupper hab _ _
      _ = _ := (real_inner_comm _ _).trans
        ((wholeSpace_density_ball_pairing q.represents y x r r).symm.trans
          (integral_integral_swap (integrable_density_on_balls q.continuous_density y x r)))
  exact le_antisymm (le_of_ball_pair_integrals_eq p.continuous_density hq' he x y)
    (le_of_ball_pair_integrals_eq hq' p.continuous_density (fun u v r => (he u v r).symm) x y)

/-- Each column of every continuous Cauchy density is integrable and has mass
at most one, since it is a row for the reflected coefficients. -/
theorem wholeSpace_endpoint_density_pointwise_subunit_column_mass
    {d : ℕ} (hd : 0 < d) {s lower upper a b : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hlower : 0 < lower) (hupper : lower ≤ upper)
    {K : Kernel d} (hK : IsEllipticKernel s lower upper K) (hab : a < b)
    (p : ContinuousL2OperatorDensity
      (wholeSpaceEndpointEvolution hd hs hs₁ hK hlower hupper a b hab.le)) (y : Space d) :
    Integrable (fun x => p.density (x, y)) volume ∧ (∫ x, p.density (x, y)) ≤ 1 := by
  obtain ⟨_, _, hExist⟩ := dirichlet_cauchy_pointwise_comparison_exists hd hs hs₁ hlower hupper
  let hKᵣ := IsEllipticKernel.reverse hK a b
  obtain ⟨q, _⟩ := hExist _ hKᵣ a b hab
  have heq : (fun x => p.density (x, y)) = fun x => q.density (y, x) :=
    funext fun x => wholeSpace_endpoint_density_transpose hd hs hs₁ hlower hupper hK hab p q x y
  rw [heq]
  exact wholeSpace_endpoint_density_pointwise_subunit_row_mass hd hs hs₁ hlower hupper hKᵣ hab q y

end MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

end
