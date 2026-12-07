/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.DirichletCauchyDensityComparison
public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.PhysicalShiftDensity
public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.WidderCoefficientNormalization

/-! The physical and elapsed-time Cauchy densities in the proof of Proposition 9.2. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

open Filter MeasureTheory Metric Set Variational
open scoped InnerProductSpace

private theorem density_le_of_same_wholeSpace_operator
    {d : ℕ} {U : WholeSpaceL2 d → WholeSpaceL2 d} (p q : ContinuousL2OperatorDensity U)
    (x y : Space d) : p.density (x, y) ≤ q.density (x, y) := by
  let delta := fun z : Space d × Space d => p.density z - q.density z
  have hc : Continuous delta := p.continuous_density.sub q.continuous_density
  have hzero (f : WholeSpaceL2 d) :
      ∀ᵐ z ∂volume, (0 : WholeSpaceL2 d) z = ∫ w, delta (z, w) * f w := by
    filter_upwards [p.represents f, q.represents f, Lp.coeFn_zero ℝ 2 volume] with z hp hq hz
    have hIp : Integrable (fun w => p.density (z, w) * f w) volume :=
      (p.row_memLp z).integrable_mul (Lp.memLp f)
    have hIq : Integrable (fun w => q.density (z, w) * f w) volume :=
      (q.row_memLp z).integrable_mul (Lp.memLp f)
    simp only [delta, sub_mul, integral_sub hIp hIq, ← hp, ← hq, sub_self]
    exact hz
  have hpoint : delta (x, y) ≤ 0 := by
    apply wholeSpace_density_le_of_ball_integrals hc x y zero_lt_one
    intro r _ _
    have hpair := wholeSpace_density_ball_pairing (U := fun _ => (0 : WholeSpaceL2 d)) hzero x y r r
    simp only [hpair, inner_zero_left, zero_mul, le_refl]
  exact sub_nonpos.mp hpoint

/-- Any two continuous L² densities of the same whole-space operator agree
pointwise at every pair of spatial points. -/
theorem wholeSpace_density_eq_of_same_operator
    {d : ℕ} {U : WholeSpaceL2 d → WholeSpaceL2 d} (p q : ContinuousL2OperatorDensity U)
    (x y : Space d) : p.density (x, y) = q.density (x, y) :=
  le_antisymm (density_le_of_same_wholeSpace_operator p q x y)
    (density_le_of_same_wholeSpace_operator q p x y)

/-- Both physical endpoints can be shifted while keeping the actual full
evolution, provided the coefficient clock is shifted with them. -/
theorem wholeSpace_evolution_time_translate
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hlower : 0 < lower) (hupper : lower ≤ upper)
    {K : Kernel d} (hK : IsEllipticKernel s lower upper K)
    (a b c : ℝ) (hab : a < b) :
    wholeSpaceEndpointEvolution hd hs hs₁ hK hlower hupper
        (a + c) (b + c) (by linarith) =
      wholeSpaceEndpointEvolution hd hs hs₁ (IsEllipticKernel.timeTranslate hK c)
        hlower hupper a b hab.le := by
  let T := wholeSpaceEnergyTriple hd s hs hs₁
  let A := wholeSpaceKernelForm hd hs hs₁ (IsEllipticKernel.timeTranslate hK c) hlower hupper
  let B := wholeSpaceKernelForm hd hs hs₁ hK hlower hupper
  have hform (t : ℝ) (v w : Hs d s) : B.form (t + c) v w = A.form t v w := by
    change hsKernelBilin hd hK hlower hupper (t + c) v w =
      hsKernelBilin hd (IsEllipticKernel.timeTranslate hK c) hlower hupper t v w
    rw [hsKernelBilin_apply, hsKernelBilin_apply]
    change energyForm K (t + c) _ _ = energyForm (timeTranslateKernel K c) t _ _
    rw [add_comm t c]
    rfl
  have hn (t : ℝ) (v : Hs d s) : 0 ≤ B.form t v v := by
    change 0 ≤ hsEnergyForm K t v v
    exact (mul_nonneg (div_nonneg hlower.le zero_le_two) ENNReal.toReal_nonneg).trans
      (hsEnergyForm_lower_bound hd hK hlower hupper t v)
  funext f
  exact evolution_time_translate T A B hab c hform hn f

/-- The physical Cauchy density at `(η,t)` is the start-zero Cauchy density
of the coefficient `r ↦ K (η+r)`. In Liao–Weidner's unhalved weak form its
coefficient is `widderShiftedKernel η K`. -/
theorem wholeSpace_density_start_zero_shift
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hlower : 0 < lower) (hupper : lower ≤ upper)
    {K : Kernel d} (hK : IsEllipticKernel s lower upper K) (η t : ℝ) (hηt : η < t)
    (p : ContinuousL2OperatorDensity
      (wholeSpaceEndpointEvolution hd hs hs₁ hK hlower hupper η t hηt.le))
    (q : ContinuousL2OperatorDensity
      (wholeSpaceEndpointEvolution hd hs hs₁ (IsEllipticKernel.timeTranslate hK η)
        hlower hupper 0 (t - η) (by linarith))) (x y : Space d) :
    p.density (x, y) = q.density (x, y) := by
  have he : wholeSpaceEndpointEvolution hd hs hs₁ hK hlower hupper η t hηt.le =
      wholeSpaceEndpointEvolution hd hs hs₁ (IsEllipticKernel.timeTranslate hK η)
        hlower hupper 0 (t - η) (sub_pos.mpr hηt).le := by
    convert! wholeSpace_evolution_time_translate hd hs hs₁ hlower hupper hK 0 (t - η) η
      (sub_pos.mpr hηt) using 2 <;> ring
  let q' : ContinuousL2OperatorDensity
      (wholeSpaceEndpointEvolution hd hs hs₁ hK hlower hupper η t hηt.le) :=
    ⟨q.density, q.continuous_density, q.nonnegative, q.row_memLp, fun f => by
      rw [he]
      exact q.represents f⟩
  exact wholeSpace_density_eq_of_same_operator p q' x y

end MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

end
