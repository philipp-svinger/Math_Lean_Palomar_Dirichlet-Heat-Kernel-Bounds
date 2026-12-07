/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.WholeSpaceEvolutionL1
import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.DirichletEvolutionAdjoint

/-! The Hilbert adjoint of the full whole-space evolution. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

open Filter MeasureTheory Metric Set Variational
open scoped ENNReal InnerProductSpace

/-- Reflected coefficients implement the adjoint of the actual homogeneous
whole-space evolution on its original interval. -/
theorem wholeSpace_evolution_reflected_adjoint
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) {K : Kernel d} (hK : IsEllipticKernel s lower upper K)
    (hlower : 0 < lower) (hupper : lower ≤ upper) {a b : ℝ} (hab : a < b)
    (f g : Lp ℝ 2 (volume : Measure (Space d))) :
    let T := wholeSpaceEnergyTriple hd s hs hs₁
    let A := wholeSpaceKernelForm hd hs hs₁ hK hlower hupper
    let Aᵣ := wholeSpaceKernelForm hd hs hs₁ (IsEllipticKernel.reverse hK a b) hlower hupper
    ⟪evolution T A a b hab.le f, g⟫_ℝ = ⟪f, evolution T Aᵣ a b hab.le g⟫_ℝ := by
  intro T A Aᵣ
  apply homogeneous_evolution_reflected_adjoint T A Aᵣ hab _ f g
  intro t v w
  change hsKernelBilin hd (IsEllipticKernel.reverse hK a b) hlower hupper
      (a + b - t) v w = hsKernelBilin hd hK hlower hupper t w v
  rw [hsKernelBilin_apply hd (IsEllipticKernel.reverse hK a b) hlower hupper,
    hsKernelBilin_apply hd hK hlower hupper]
  have hReverse : reverseKernel a b K (a + b - t) = K t := by
    funext x y
    change K (a + b - (a + b - t)) x y = K t x y
    rw [show a + b - (a + b - t) = t by ring]
  unfold hsEnergyForm energyForm
  rw [hReverse]
  exact energyForm_symm K t _ _

end MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

end
