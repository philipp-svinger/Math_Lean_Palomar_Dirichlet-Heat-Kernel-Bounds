/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.DirichletEvolutionOperator
public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.DirichletEvolutionAdjoint

/-! Composition for the canonical adjoint evolutions. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

open MeasureTheory Set Variational
open scoped InnerProductSpace

/-- The actual reversed evolution on the interval `[a,b]`. -/
noncomputable def dirichlet_adjoint_evolution_operator
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ} (hs : 0 < s) (hs₁ : s < 1)
    (Ω : Set (Space d)) (hΩ : IsOpen Ω) (hBounded : Bornology.IsBounded Ω)
    {K : Kernel d} (hK : IsEllipticKernel s lower upper K)
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (a b : ℝ) (hab : a ≤ b) :
    Lp ℝ 2 (volume.restrict Ω) →L[ℝ] Lp ℝ 2 (volume.restrict Ω) :=
  dirichlet_evolution_operator hd hs hs₁ Ω hΩ hBounded
    (IsEllipticKernel.reverse hK a b) hlower hupper a b hab

/-- The two canonical operators are adjoint in the domain L² space. -/
theorem dirichlet_evolution_operator_adjoint
    {d : ℕ} (hd : 0 < d) {s lower upper a b : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hab : a < b)
    (Ω : Set (Space d)) (hΩ : IsOpen Ω) (hBounded : Bornology.IsBounded Ω)
    {K : Kernel d} (hK : IsEllipticKernel s lower upper K)
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (f g : Lp ℝ 2 (volume.restrict Ω)) :
    ⟪dirichlet_evolution_operator hd hs hs₁ Ω hΩ hBounded hK hlower hupper
        a b hab.le f, g⟫_ℝ =
      ⟪f, dirichlet_adjoint_evolution_operator hd hs hs₁ Ω hΩ hBounded hK hlower hupper
        a b hab.le g⟫_ℝ :=
  dirichlet_evolution_adjoint hd hs hs₁ hab Ω hΩ hBounded hK hlower hupper f g

/-- The reversed evolution composes in reverse chronological order.
This identity uses adjointness on the actual subintervals. -/
theorem dirichlet_adjoint_evolution_compose
    {d : ℕ} (hd : 0 < d) {s lower upper a c b : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hac : a < c) (hcb : c < b)
    (Ω : Set (Space d)) (hΩ : IsOpen Ω) (hBounded : Bornology.IsBounded Ω)
    {K : Kernel d} (hK : IsEllipticKernel s lower upper K)
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (g : Lp ℝ 2 (volume.restrict Ω)) :
    let Q := dirichlet_adjoint_evolution_operator hd hs hs₁ Ω hΩ hBounded hK hlower hupper
    Q a c hac.le (Q c b hcb.le g) = Q a b (hac.le.trans hcb.le) g := by
  intro Q
  let H := Lp ℝ 2 (volume.restrict Ω)
  let P := dirichlet_evolution_operator hd hs hs₁ Ω hΩ hBounded hK hlower hupper
  let T := energyTriple hd s hs hs₁ Ω hΩ
  let A := kernelEnergyForm hd hs hs₁ Ω hΩ hBounded hK hlower hupper
  have hA {u v : ℝ} (huv : u < v) (f k : H) :
      ⟪P u v huv.le f, k⟫_ℝ = ⟪f, Q u v huv.le k⟫_ℝ :=
    dirichlet_evolution_operator_adjoint hd hs hs₁ huv Ω hΩ hBounded hK hlower hupper f k
  apply (InnerProductSpace.toDual ℝ H).injective
  apply ContinuousLinearMap.ext
  intro f
  change ⟪Q a c hac.le (Q c b hcb.le g), f⟫_ℝ =
    ⟪Q a b (hac.le.trans hcb.le) g, f⟫_ℝ
  calc
    _ = ⟪f, Q a c hac.le (Q c b hcb.le g)⟫_ℝ := real_inner_comm _ _
    _ = ⟪P a c hac.le f, Q c b hcb.le g⟫_ℝ := (hA hac f _).symm
    _ = ⟪P c b hcb.le (P a c hac.le f), g⟫_ℝ := (hA hcb _ g).symm
    _ = ⟪P a b (hac.le.trans hcb.le) f, g⟫_ℝ := by
      have h : P c b hcb.le (P a c hac.le f) = P a b (hac.le.trans hcb.le) f :=
        evolution_compose T A a c b hac.le hcb.le f
      rw [h]
    _ = ⟪f, Q a b (hac.le.trans hcb.le) g⟫_ℝ := hA (hac.trans hcb) f g
    _ = _ := real_inner_comm _ _

end MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

end
