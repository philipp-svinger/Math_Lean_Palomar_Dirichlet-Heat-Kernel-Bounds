/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Evolution.Solver

/-! The canonical Dirichlet evolution as an L² contraction operator. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

open MeasureTheory
open Variational

/-- The canonical zero-source energy evolution of a nonnegative form is a
continuous linear operator of norm at most one. Its action is the original
evolution at the same ordered times. -/
def homogeneous_evolution_operator
    {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : HilbertTriple V H) (A : MeasurableEnergyForm T)
    (hA : ∀ t v, 0 ≤ A.form t v v) (a b : ℝ) (hab : a ≤ b) : H →L[ℝ] H :=
  let E : H →ₗ[ℝ] H := {
    toFun := evolution T A a b hab
    map_add' := fun f g => by
      simpa only [one_smul] using evolution_linear T A a b hab f g 1 1
    map_smul' := fun c g => by
      simpa only [RingHom.id_apply, zero_smul, add_zero] using
        evolution_linear T A a b hab g 0 c 0
  }
  E.mkContinuous 1 (fun f => by
    have h := evolution_contraction T A hA a b hab f 0
    simpa only [E, LinearMap.coe_mk, AddHom.coe_mk, evolution_zero, sub_zero, one_mul] using h)

/-- This is the original, unshifted kernel form at every ordered pair of
times. The vanishing Gårding shift makes it nonnegative. -/
def dirichlet_evolution_operator
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1)
    (Ω : Set (Space d)) (hΩ : IsOpen Ω) (hBounded : Bornology.IsBounded Ω)
    {K : Kernel d} (hK : IsEllipticKernel s lower upper K)
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (a b : ℝ) (hab : a ≤ b) : Lp ℝ 2 (volume.restrict Ω) →L[ℝ] Lp ℝ 2 (volume.restrict Ω) :=
  let T := energyTriple hd s hs hs₁ Ω hΩ
  let A := kernelEnergyForm hd hs hs₁ Ω hΩ hBounded hK hlower hupper
  homogeneous_evolution_operator T A
    (fun t v => by
      have hV : 0 ≤ A.α * ‖v‖ ^ 2 := mul_nonneg A.α_pos.le (sq_nonneg _)
      have hω : A.ω = 0 := rfl
      exact hV.trans (by simpa only [hω, zero_mul, sub_zero] using A.garding t v))
    a b hab

/-- Dirichlet operator application agrees definitionally with the ordered
energy evolution used in the variational proof. -/
theorem dirichlet_evolution_operator_apply
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1)
    (Ω : Set (Space d)) (hΩ : IsOpen Ω) (hBounded : Bornology.IsBounded Ω)
    {K : Kernel d} (hK : IsEllipticKernel s lower upper K)
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (a b : ℝ) (hab : a ≤ b) (g : Lp ℝ 2 (volume.restrict Ω)) :
    dirichlet_evolution_operator hd hs hs₁ Ω hΩ hBounded hK hlower hupper a b hab g =
      evolution (energyTriple hd s hs hs₁ Ω hΩ)
        (kernelEnergyForm hd hs hs₁ Ω hΩ hBounded hK hlower hupper) a b hab g := rfl

end MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

end
