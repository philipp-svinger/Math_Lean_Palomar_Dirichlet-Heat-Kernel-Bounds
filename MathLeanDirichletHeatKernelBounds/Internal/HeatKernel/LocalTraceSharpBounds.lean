/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.SharpAllIntervalRepresentation
import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.DirichletAllIntervalKernel
import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.CompactTraceDensityIdentification

/-! The sharp all-time Dirichlet profile from compact-local Cauchy source data. -/

public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

open Filter MeasureTheory Set
open scoped Topology

/-- The all-time two-sided profile follows when a candidate density has the
original compact-local Cauchy source path on each normalized slab `(a, 1)`.
No uniqueness, continuity of the integrated path, or full-domain initial trace
is required of the candidate. -/
theorem dirichlet_all_interval_forward_density_bounds_of_compact_local_source
    {d : ℕ} (s α σ «λ» Λ : ℝ) (Ω Ω' : Set (Space d))
    (hs : 0 < s ∧ s < 1) (hd : 2 * s < (d : ℝ))
    (hα : 0 < α ∧ α < s) (hσ : 0 < σ ∧ σ < s)
    (hellipticity : 0 < «λ» ∧ «λ» ≤ Λ)
    (hΩ : IsC1AlphaDomain α Ω) (hbounded : Bornology.IsBounded Ω)
    (hΩ' : IsOpen Ω') (hcompact : closure Ω ⊆ Ω') :
    ∃ C : ℝ, 0 < C ∧ ∀ K : Kernel d,
      IsEllipticKernel s «λ» Λ K → IsHolderKernelOn s σ Λ (Ioo (0 : ℝ) 1 ×ˢ Ω') K →
      ∀ p : ℝ → ℝ → Space d → Space d → ℝ,
        (∀ (a : ℝ), 0 ≤ a → a < 1 →
          ContinuousOn (fun z : ℝ × Space d × Space d => p a z.1 z.2.1 z.2.2)
            (Ioo a 1 ×ˢ (Ω ×ˢ Ω))) →
        (∀ (a : ℝ), 0 ≤ a → a < 1 →
          ∀ f : Lp ℝ 2 (volume.restrict Ω),
            let u := fun z : SpaceTime d => ∫ y in Ω, p a z.1 z.2 y * f y
            IsWeakSolution s K (Ioo a 1) Ω u 0 ∧
              u =ᵐ[volume.restrict (Ioo a 1 ×ˢ Ωᶜ)] 0 ∧
              ∀ D : Set (Space d), IsCompact D → D ⊆ Ω →
                Tendsto
                  (fun t => eLpNorm (fun y => u (t, y) - f y) 2
                    (volume.restrict D))
                  (𝓝[>] a) (𝓝 0)) →
        ∀ (a b : ℝ), 0 ≤ a → a < b → b < 1 →
          ∀ x ∈ Ω, ∀ y ∈ Ω,
            heatKernelProfile s Ω (b - a) x y / C ≤ p a b x y ∧
              p a b x y ≤ C * heatKernelProfile s Ω (b - a) x y := by
  obtain ⟨C, hC, hBounds⟩ :=
    dirichlet_all_interval_forward_density_bounds
      s α σ «λ» Λ Ω Ω' hs hd hα hσ hellipticity hΩ hbounded hΩ' hcompact
  refine ⟨C, hC, ?_⟩
  intro K hK hKH p hpCont hpSource
  have hd₀ : 0 < d := Nat.cast_pos.mp ((mul_pos zero_lt_two hs.1).trans hd)
  obtain ⟨q, hqCont, _, _, _, _, hqForward, _, _⟩ :=
    bounded_open_dirichlet_interval_kernel_exists
      hd₀ hs.1 hs.2 hd hellipticity.1 hellipticity.2
      Ω hΩ.1 hbounded K hK
  have hBoundsQ := hBounds K hK hKH q hqCont hqForward
  have hEq (a : ℝ) (ha : 0 ≤ a) (ha1 : a < 1) :
      ∀ t ∈ Ioo a (1 : ℝ), ∀ x ∈ Ω, ∀ y ∈ Ω,
        p a t x y = q a t x y := by
    exact dirichlet_density_eq_on_slab_of_compact_trace
      (hΩ := hΩ.1)
      (a := a) (b := (1 : ℝ))
      (p := fun t x y => p a t x y)
      (q := fun t x y => q a t x y)
      (hpCont := hpCont a ha ha1)
      (hqCont := hqCont a 1 ha1)
      (hp := hpSource a ha ha1)
      (hq := hqForward a 1 ha1)
  intro a b ha hab hb x hx y hy
  have ha1 : a < 1 := lt_trans hab hb
  have hEqValue := hEq a ha ha1 b ⟨hab, hb⟩ x hx y hy
  simpa only [hEqValue] using hBoundsQ a b ha hab hb x hx y hy

end MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

end
