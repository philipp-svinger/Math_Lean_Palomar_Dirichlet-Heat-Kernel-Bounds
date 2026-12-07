/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.BoundedOpenEvaluations

public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.DirichletAdjointComposition
import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.DirichletClosedEvolutionFamily
import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.DirichletFittedKernelCharts

/-! The spatial point evaluations at both ends of any transition. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

open Filter MeasureTheory Set

/-- Forward and adjoint terminal evaluations on a bounded open domain. -/
theorem dirichlet_endpoint_evaluations_on_interval_exist
    {d : ℕ} (hd : 0 < d) {s lower upper a b : ℝ}
    (hab : a < b)
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (Ω : Set (Space d)) (hΩ : IsOpen Ω) (hBounded : Bornology.IsBounded Ω)
    (K : Kernel d) (hK : IsEllipticKernel s lower upper K) :
    let μ := (volume : Measure (Space d)).restrict Ω
    let H := Lp ℝ 2 μ
    let P := dirichlet_evolution_operator hd hs hs₁ Ω hΩ hBounded hK hlower hupper a b hab.le
    let Q :=
      dirichlet_adjoint_evolution_operator hd hs hs₁ Ω hΩ hBounded hK hlower hupper a b hab.le
    ∃ F D : Ω → H →L[ℝ] ℝ, Continuous F ∧ Continuous D ∧
      (∀ g : H, ∀ᵐ x ∂μ, ∀ hx : x ∈ Ω, F ⟨x, hx⟩ g = (P g) x) ∧
      (∀ g : H, ∀ᵐ y ∂μ, ∀ hy : y ∈ Ω, D ⟨y, hy⟩ g = (Q g) y) := by
  intro μ H P Q
  let S := Ioc a b ×ˢ Ω
  let θ (x : Ω) : S := ⟨(b, x.val), ⟨⟨hab, le_rfl⟩, x.property⟩⟩
  have hθ : Continuous θ := (continuous_const.prodMk continuous_subtypeVal).subtype_mk _
  have ev := bounded_open_dirichlet_evaluations_exist hd hs hs₁ hds hlower hupper Ω hΩ hBounded
  obtain ⟨F, hF, hFSec⟩ := ev a b hab K hK
  obtain ⟨D, hD, hDSec⟩ := ev a b hab (reverseKernel a b K) (IsEllipticKernel.reverse hK a b)
  exact ⟨F ∘ θ, D ∘ θ, hF.comp hθ, hD.comp hθ,
    hFSec b ⟨hab, le_rfl⟩, hDSec b ⟨hab, le_rfl⟩⟩

/-- The forward and adjoint canonical operators have spatial evaluations
continuous in operator norm at the two genuine ends of the transition. -/
theorem dirichlet_endpoint_evaluations_exist
    {d : ℕ} (hd : 0 < d) {s α σ lower upper a b : ℝ}
    (_ha : 0 ≤ a) (_hb : b ≤ 1) (hab : a < b)
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (_hα : 0 < α) (_hαs : α < s) (_hσ : 0 < σ) (_hσs : σ < s)
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (Ω Ω' : Set (Space d)) (hΩ : IsC1AlphaDomain α Ω) (hBounded : Bornology.IsBounded Ω)
    (_hΩ' : IsOpen Ω') (_hSub : Ω ⊆ Ω')
    (K : Kernel d) (hK : IsEllipticKernel s lower upper K)
    (_hKH : IsHolderKernelOn s σ upper (Ioo (0 : ℝ) 1 ×ˢ Ω') K) :
    let μ := (volume : Measure (Space d)).restrict Ω
    let H := Lp ℝ 2 μ
    let P := dirichlet_evolution_operator hd hs hs₁ Ω hΩ.1 hBounded hK hlower hupper a b hab.le
    let Q :=
      dirichlet_adjoint_evolution_operator hd hs hs₁ Ω hΩ.1 hBounded hK hlower hupper a b hab.le
    ∃ F D : Ω → H →L[ℝ] ℝ, Continuous F ∧ Continuous D ∧
      (∀ g : H, ∀ᵐ x ∂μ, ∀ hx : x ∈ Ω, F ⟨x, hx⟩ g = (P g) x) ∧
      (∀ g : H, ∀ᵐ y ∂μ, ∀ hy : y ∈ Ω, D ⟨y, hy⟩ g = (Q g) y) := by
  exact dirichlet_endpoint_evaluations_on_interval_exist hd hab hs hs₁ hds hlower hupper Ω hΩ.1
    hBounded K hK

end MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

end
