/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.BoundedOpenKernelProperties
public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.DirichletEndpointPublicKernel

/-! Interior estimates for the zero-start public heat kernel on bounded open sets. -/

public section
namespace MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

open MeasureTheory Set

/-- A single public kernel represents the unique weak solution for each initial
load and satisfies the estimates of Proposition 9.2 for every interior depth. -/
theorem bounded_open_public_heat_kernel_estimates
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hlower : 0 < lower) (hupper : lower ≤ upper) :
    ∃ C : ℝ, 0 < C ∧ ∃ c : Ioi (0 : ℝ) → ℝ, (∀ r, 0 < c r) ∧
      ∀ (Ω : Set (Space d)), IsOpen Ω → Bornology.IsBounded Ω →
      ∀ (K : Kernel d), IsEllipticKernel s lower upper K →
      ∃ p : ℝ → Space d → Space d → ℝ, IsDirichletHeatKernel s K Ω p ∧
        ContinuousOn (fun z : ℝ × Space d × Space d => p z.1 z.2.1 z.2.2)
          (Ioo 0 1 ×ˢ (Ω ×ˢ Ω)) ∧
        (∀ t ∈ Ioo (0 : ℝ) 1, ∀ x ∈ Ω, ∀ y ∈ Ω,
          p t x y ≤ C * wholeSpaceHeatKernelProfile s t x y) ∧
        ∀ (r : Ioi (0 : ℝ)) (t : ℝ), t ∈ Ioo (0 : ℝ) 1 →
          ∀ x ∈ Ω, ∀ y ∈ Ω,
            r.val * t ^ (1 / (2 * s)) ≤ min (boundaryDistance Ω x) (boundaryDistance Ω y) →
              c r * wholeSpaceHeatKernelProfile s t x y ≤ p t x y := by
  obtain ⟨C, hC, c, hc, h⟩ := bounded_open_dirichlet_heat_kernel_properties
    hd hs hs₁ hds hlower hupper
  refine ⟨C,hC,c,hc,?_⟩
  intro Ω hΩ hB K hK
  obtain ⟨k, _, _, _, hUpper, hLower⟩ := h Ω hΩ hB K hK
  obtain ⟨p, hp, hcont, heq, _, _⟩ := dirichlet_endpoint_family_has_bounded_open_public_kernel
    hd hs hs₁ hds hlower hupper Ω hΩ hB K hK k
  refine ⟨p,hp,hcont,?_,?_⟩
  · intro t ht x hx y hy
    rw [heq t ht ⟨x,hx⟩ ⟨y,hy⟩]
    simpa only [sub_zero] using hUpper 0 t le_rfl ht.1 ht.2 ⟨x,hx⟩ ⟨y,hy⟩
  · intro r t ht x hx y hy hDepth
    rw [heq t ht ⟨x,hx⟩ ⟨y,hy⟩]
    simpa only [sub_zero] using hLower r 0 t le_rfl ht.1 ht.2 ⟨x,hx⟩ ⟨y,hy⟩
      (by simpa only [sub_zero] using hDepth)

end MathLeanDirichletHeatKernelBounds.Internal.HeatKernel
