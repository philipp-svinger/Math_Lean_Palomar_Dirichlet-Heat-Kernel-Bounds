/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.DirichletEvolutionOperator
import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.DirichletEnergyEvolution
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.PublicHomogeneousBounds
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.ZeroExteriorEnergy

/-! The closed-time upper maximum principle for the canonical Dirichlet evolution. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

open Filter MeasureTheory Set
open Variational
open scoped ENNReal Topology

/-- If an `L²` datum is bounded above by a nonnegative constant, then the
actual canonical bounded-domain Dirichlet evolution stays below that constant
at every time of the closed evolution interval, almost everywhere in space.
The comparison is applied to the physical weak solution and its continuous
energy trace. -/
theorem dirichlet_evolution_operator_le_const
    {d : ℕ} (hd : 0 < d) {s lower upper a b : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hab : a < b)
    (Ω : Set (Space d)) (hΩ : IsOpen Ω) (hBounded : Bornology.IsBounded Ω)
    {K : Kernel d} (hK : IsEllipticKernel s lower upper K)
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (g : Lp ℝ 2 (volume.restrict Ω)) (c : ℝ) (hc : 0 ≤ c)
    (hg : ∀ᵐ x ∂(volume.restrict Ω), g x ≤ c) :
    ∀ t, ∀ ht : t ∈ Icc a b,
      (dirichlet_evolution_operator hd hs hs₁ Ω hΩ hBounded hK hlower hupper
        a t ht.1 g : Space d → ℝ) ≤ᵐ[volume.restrict Ω] (fun _ => c) := by
  have hgLp : MemLp (g : Space d → ℝ) 2 (volume.restrict Ω) := Lp.memLp g
  obtain ⟨u, h, hu, hZero, hCont, hInit, hSections, hEvolution, _, _⟩ :=
    dirichlet_energy_evolution_exists hd hs hs₁ hab Ω hΩ hBounded hK hlower hupper
      (g : Space d → ℝ) hgLp
  have hCanonical : hgLp.toLp (g : Space d → ℝ) = g :=
    Lp.toLp_coeFn g hgLp
  rw [hCanonical] at hInit hEvolution
  have hZeroAE : u =ᵐ[(volume : Measure (SpaceTime d)).restrict
      (Ioo a b ×ˢ Ωᶜ)] 0 := by
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod hΩ.measurableSet.compl)]
      with z hz
    exact hZero z.1 z.2 hz.2
  obtain ⟨_, hGlobalEnergy⟩ := publicZeroExterior_fullEnergy hd hs hu hZeroAE
  have hLocalEnergy : (∫⁻ τ in Ioo a b,
      fractionalEnergy s Ω univ (fun x => u (τ, x))) < (∞ : ℝ≥0∞) := by
    apply lt_of_le_of_lt _ hGlobalEnergy
    apply lintegral_mono
    intro τ
    exact fractionalEnergy_mono s (fun x => u (τ, x))
      (subset_univ Ω) (subset_univ (univ : Set (Space d)))
  have hExterior : u ≤ᵐ[(volume : Measure (SpaceTime d)).restrict
      (Ioo a b ×ˢ Ωᶜ)] (fun _ => c) := by
    filter_upwards [hZeroAE] with z hz
    rw [hz]
    exact hc
  have hTrace : ∀ᵐ τ ∂(volume.restrict (Ioo a b)),
      (h τ : Space d → ℝ) =ᵐ[volume.restrict Ω]
        (fun x => u (τ, x)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
    obtain ⟨hm, heq⟩ := hSections τ (Ioo_subset_Icc_self hτ)
    have heq' : (hm.toLp (fun x => u (τ, x)) : Space d → ℝ) =
        (h τ : Space d → ℝ) := congrArg
          (fun q : Lp ℝ 2 (volume.restrict Ω) => (q : Space d → ℝ)) heq
    exact (EventuallyEq.of_eq heq'.symm).trans hm.coeFn_toLp
  have hInitial : (h a : Space d → ℝ) ≤ᵐ[volume.restrict Ω] (fun _ => c) := by
    rw [hInit]
    exact hg
  have hLambda : 0 ≤ upper := le_trans hlower.le hupper
  have hKernelUpper : ∀ t x y, x ≠ y →
      K t x y ≤ ENNReal.ofReal
        (upper / ‖x - y‖ ^ ((d : ℝ) + 2 * s)) := by
    intro t x y hxy
    exact (hK.2.2 t x y hxy).2
  have hMaximum := weakSolution_zero_le_const_of_fullInteraction
    hd s a b hs hs₁ hab Ω c u hu hLocalEnergy hExterior h hCont hTrace hInitial
    (Lambda := upper) hLambda hK.1 hKernelUpper
  intro t ht
  have hOperatorEq : h t =
      dirichlet_evolution_operator hd hs hs₁ Ω hΩ hBounded hK hlower hupper a t ht.1 g :=
    hEvolution t ht
  rw [← hOperatorEq]
  exact hMaximum.1 t ht

end MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

end
