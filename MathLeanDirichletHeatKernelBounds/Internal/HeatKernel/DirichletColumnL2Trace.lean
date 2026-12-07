/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.DirichletEvolutionOperator
import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.DirichletEnergyEvolution

/-! Identification of the actual column trace with its canonical evolution. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

open Filter MeasureTheory Set

/-- The sections of a column identified with a homogeneous evolution on
an open strip have the corresponding continuous canonical L² path
on the closed strip. -/
theorem dirichlet_column_l2_trace_exists
    {d : ℕ} (hd : 0 < d) {s lower upper a b : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hab : a < b)
    (Ω : Set (Space d)) (hΩ : IsOpen Ω) (hBounded : Bornology.IsBounded Ω)
    {K : Kernel d} (hK : IsEllipticKernel s lower upper K)
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (u : SpaceTime d → ℝ) (g : Lp ℝ 2 (volume.restrict Ω))
    (hSections : ∀ t, ∀ ht : t ∈ Ioo a b,
      (fun x => u (t, x)) =ᵐ[volume.restrict Ω]
        (dirichlet_evolution_operator hd hs hs₁ Ω hΩ hBounded hK hlower hupper
          a t ht.1.le g : Space d → ℝ)) :
    ∃ H : ℝ → Lp ℝ 2 (volume.restrict Ω), ContinuousOn H (Icc a b) ∧ H a = g ∧
      ∀ᵐ t ∂volume.restrict (Ioo a b),
        (H t : Space d → ℝ) =ᵐ[volume.restrict Ω] fun x => u (t, x) := by
  obtain ⟨_, H, _, _, hCont, hStart, _, hEvolution, _, _⟩ :=
    dirichlet_energy_evolution_exists hd hs hs₁ hab Ω hΩ hBounded hK hlower hupper
      (g : Space d → ℝ) (Lp.memLp g)
  refine ⟨H, hCont, hStart.trans (Lp.toLp_coeFn g (Lp.memLp g)), ?_⟩
  filter_upwards [ae_restrict_mem (measurableSet_Ioo (a := a) (b := b))] with t ht
  have hId := hEvolution t (Ioo_subset_Icc_self ht)
  rw [Lp.toLp_coeFn] at hId
  rw [hId]
  exact (hSections t ht).symm

end MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

end
