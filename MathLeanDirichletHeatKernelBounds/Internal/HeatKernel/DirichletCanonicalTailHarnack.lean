/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.DirichletClosedTopTailHarnack
public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.DirichletEvolutionContinuation
import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.UniformSectionTail

/-! Harnack at the closed top for the actual Dirichlet energy evolution. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

open MeasureTheory Metric Set
open scoped ENNReal

/-- The canonical evolution can be continued to the right of the closed top
under the same globally elliptic kernel. The tail Harnack estimate at the
top uses only the original left trace and the original past tail. -/
theorem dirichlet_canonical_closed_top_tail_harnack_exists
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hlower : 0 < lower) (hupper : lower ≤ upper) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (a b R : ℝ), 0 < R → a ≤ b - (3 / 2) * R ^ (2 * s) →
      ∀ (Ω : Set (Space d)) (hΩ : IsOpen Ω) (hBounded : Bornology.IsBounded Ω),
      ∀ x : Space d, ball x (16 * R / 7) ⊆ Ω →
      ∀ (K : Kernel d) (hK : IsEllipticKernel s lower upper K),
      ∀ (w : SpaceTime d → ℝ) (f : Lp ℝ 2 (volume.restrict Ω)),
        (∀ᵐ y ∂volume.restrict Ω, 0 ≤ f y) →
        IsWeakSolution s K (Ioo a b) Ω w 0 →
        ContinuousOn w (Ioc a b ×ˢ Ω) →
        (∀ z, z.2 ∉ Ω → w z = 0) →
        (∀ t, ∀ ht : t ∈ Ioo a b, (fun y => w (t, y)) =ᵐ[volume.restrict Ω]
          (dirichlet_evolution_operator hd hs hs₁ Ω hΩ hBounded hK hlower hupper
            a t ht.1.le f : Space d → ℝ)) →
        let p := R ^ (2 * s)
        let J := Ioo (b - (19 / 16) * p) (b - (13 / 16) * p)
        tailTimeNorm 1 J s (R / 8) x w ≤ ENNReal.ofReal (C * p * w (b, x)) := by
  obtain ⟨C, hC, hHarnack⟩ := dirichlet_closed_top_tail_harnack_exists hd hs hs₁ hlower hupper
  refine ⟨C, hC, ?_⟩
  intro a b R hR ha Ω hΩ hBounded x hB K hK w f hf hw hWCont hZero hSec
  dsimp only
  let p := R ^ (2 * s)
  have hp : 0 < p := Real.rpow_pos_of_pos hR _
  let T := b + (1 / 2) * p
  have hbT : b ≤ T := by dsimp [T]; linarith only [hp]
  have hab : a < b := by linarith only [ha, hp]
  obtain ⟨v, hv, hVZero, hEq, hVSec, hVNorm⟩ := dirichlet_weak_evolution_continuation_exists
    hd hs hs₁ hab hbT Ω hΩ hBounded hK hlower hupper w f hw hZero hSec
  have hNonneg := dirichlet_canonical_sections_nonnegative hd hs hs₁ (hab.trans_le hbT)
    Ω hΩ hBounded hK hlower hupper f hf v hv hVZero hVSec
  refine hHarnack a b T R hR ha le_rfl Ω x hB K hK w v hv hNonneg hWCont hEq ?_
  intro p' I
  have hI : I ⊆ Ioo a T := Ioo_subset_Ioo ha le_rfl
  have hVMeas : AEStronglyMeasurable v (volume.restrict (I ×ˢ (univ : Set (Space d)))) :=
    hv.2.2.2.1.mono_measure (Measure.restrict_mono_set _ (Set.prod_mono hI Subset.rfl))
  exact tailTimeNorm_top_lt_top_of_uniform_sections hd hs I measurableSet_Ioo Ω hΩ.measurableSet
    (8 * R / 7) (by positivity) x v hVMeas hVZero ‖f‖ (norm_nonneg _)
    (fun t ht => hVNorm t (hI ht))

end MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

end
