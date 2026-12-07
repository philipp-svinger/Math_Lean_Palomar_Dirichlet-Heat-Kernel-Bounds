/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.EllipticLift

/-! Spatial action of affine combinations of interaction lifts. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ENNReal

/-- Full interaction pairing is linear in two admissible exterior lifts.
The absolute full-pair integrals justify the addition under the energy form. -/
theorem interactionLift_affine_energyForm {d : ℕ} {s «λ» Λ : ℝ} {K : Kernel d}
    (hd : 0 < d) (hK : IsEllipticKernel s «λ» Λ K)
    (hlambda : 0 < «λ») (hΛ : «λ» ≤ Λ) (t c e : ℝ)
    {D : Set (Space d)} (ψ g : InteractionLift d s D) (v : HsZero d s D) :
    energyForm K t (fun x => c * ψ x + e * g x) (Hs.toL2 s (v : Hs d s)) =
      c * energyForm K t ψ (Hs.toL2 s (v : Hs d s)) +
      e * energyForm K t g (Hs.toL2 s (v : Hs d s)) := by
  let w : Space d → ℝ := Hs.toL2 s (v : Hs d s)
  have hψ := interactionLift_pair_integrable hd hK hlambda hΛ t ψ v
  have hg := interactionLift_pair_integrable hd hK hlambda hΛ t g v
  have hsum : energyIntegrand K t (fun x => c * ψ x + e * g x) w =
      fun z => c * energyIntegrand K t ψ w z + e * energyIntegrand K t g w z := by
    funext z
    simp only [energyIntegrand]
    ring
  have hi : Integrable (energyIntegrand K t (fun x => c * ψ x + e * g x) w) volume := by
    rw [hsum]
    exact (hψ.const_mul c).add (hg.const_mul e)
  have he (u : Space d → ℝ) (hu : Integrable (energyIntegrand K t u w) volume) :
      energyForm K t u w = (1 / 2 : ℝ) * ∫ z, energyIntegrand K t u w z := by
    unfold energyForm
    rw [integral_space_pair_eq_iterated _ hu]
    rfl
  change energyForm K t (fun x => c * ψ x + e * g x) w =
    c * energyForm K t ψ w + e * energyForm K t g w
  rw [he _ hi, he _ hψ, he _ hg, hsum,
    integral_add (hψ.const_mul c) (hg.const_mul e), integral_const_mul, integral_const_mul]
  ring

/-- The actual elliptic solution supplies the first operator term in an affine residual. -/
theorem elliptic_exterior_affine_energyForm {d : ℕ} {s «λ» Λ : ℝ} {K : Kernel d}
    (hd : 0 < d) (hs : 0 < s) (hs1 : s < 1)
    (D : Set (Space d)) (hD : IsOpen D) (hbD : Bornology.IsBounded D)
    (hK : IsEllipticKernel s «λ» Λ K) (hlambda : 0 < «λ») (hΛ : «λ» ≤ Λ)
    (t c e : ℝ) (F : HsZero d s D →L[ℝ] ℝ)
    (g₀ g : InteractionLift d s D) (v : HsZero d s D) :
    energyForm K t
      (fun x => c * elliptic_exterior_solution hd hs hs1 D hD hbD hK hlambda hΛ t F g₀ x +
        e * g x) (Hs.toL2 s (v : Hs d s)) =
      c * F v + e * interactionLiftFunctional hd hK hlambda hΛ t g v := by
  have h := interactionLift_affine_energyForm hd hK hlambda hΛ t c e
    (elliptic_exterior_solution_lift hd hs hs1 D hD hbD hK hlambda hΛ t F g₀) g v
  change energyForm K t
      (fun x => c * elliptic_exterior_solution hd hs hs1 D hD hbD hK hlambda hΛ t F g₀ x +
        e * g x) (Hs.toL2 s (v : Hs d s)) = _ at h
  rw [elliptic_exterior_solution_lift_toFun,
    elliptic_exterior_solution_equation hd hs hs1 D hD hbD hK hlambda hΛ t F g₀ v] at h
  exact h

end MathLeanDirichletHeatKernelBounds.Internal.Variational
