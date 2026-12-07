/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.Theorem1_3Proof
public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.PublicKernelPointwiseUniqueness
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.KernelTimeShiftEndpoint

/-! The two-sided profile for any continuous representative of the Dirichlet heat kernel. -/

public section
namespace MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

open Set

/-- Theorem 1.3 using the introductory open-cylinder convention for time shifts.
A continuous kernel exists, and every continuous public kernel has the same
two-sided bound with a constant fixed before the coefficients. -/
theorem theorem_1_3_for_every_continuous_kernel {d : ℕ}
    (s α σ «λ» Λ : ℝ) (Ω Ω' : Set (Space d))
    (hs : 0 < s ∧ s < 1) (hd : 2 * s < (d : ℝ))
    (hα : 0 < α ∧ α < s) (hσ : 0 < σ ∧ σ < s) (hellipticity : 0 < «λ» ∧ «λ» ≤ Λ)
    (hΩ : IsC1AlphaDomain α Ω) (hbounded : Bornology.IsBounded Ω)
    (hΩ' : IsOpen Ω') (hcompact : closure Ω ⊆ Ω') :
    ∃ C : ℝ, 0 < C ∧ ∀ K : Kernel d,
      IsEllipticKernel s «λ» Λ K →
      (∀ t x y, (t, x) ∈ Ioo (0 : ℝ) 1 ×ˢ Ω' → (t, y) ∈ Ioo (0 : ℝ) 1 ×ˢ Ω' → x ≠ y →
        ∀ τ ∈ Ioo (-1 : ℝ) 0, ∀ h ∈ Metric.ball (0 : Space d) 1,
          |(K (t + τ) (x + h) (y + h)).toReal - (K t x y).toReal| ≤
            Λ * (‖h‖ ^ σ + |τ| ^ (σ / (2 * s))) / ‖x - y‖ ^ ((d : ℝ) + 2 * s)) →
      (∃ p : ℝ → Space d → Space d → ℝ, IsDirichletHeatKernel s K Ω p ∧
        ContinuousOn
          (fun z : ℝ × Space d × Space d ↦ p z.1 z.2.1 z.2.2)
          (Ioo (0 : ℝ) 1 ×ˢ (Ω ×ˢ Ω))) ∧
      ∀ p : ℝ → Space d → Space d → ℝ, IsDirichletHeatKernel s K Ω p →
        ContinuousOn (fun z : ℝ × Space d × Space d ↦ p z.1 z.2.1 z.2.2)
          (Ioo (0 : ℝ) 1 ×ˢ (Ω ×ˢ Ω)) →
        ∀ t ∈ Ioo (0 : ℝ) 1, ∀ x ∈ Ω, ∀ y ∈ Ω,
          heatKernelProfile s Ω t x y / C ≤ p t x y ∧
          p t x y ≤ C * heatKernelProfile s Ω t x y := by
  obtain ⟨C, hC, hBounds⟩ :=
    theorem_1_3_proof s α σ «λ» Λ Ω Ω' hs hd hα hσ hellipticity hΩ hbounded hΩ' hcompact
  refine ⟨C, hC, ?_⟩
  intro K hK hShift
  have hHolder := (isHolderKernelOn_iff_negative_time_shifts hs.1 hσ.1
    (isOpen_Ioo.prod hΩ') K).2 hShift
  obtain ⟨q, hq, hqCont, hqBounds⟩ := hBounds K hK hHolder
  refine ⟨⟨q, hq, hqCont⟩, ?_⟩
  intro p hp hpCont t ht x hx y hy
  rw [public_dirichlet_heat_kernel_pointwise_unique hΩ.1 hp hq hpCont hqCont t ht x y]
  exact hqBounds t ht x hx y hy

end MathLeanDirichletHeatKernelBounds.Internal.HeatKernel
