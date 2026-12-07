/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.HopfNormalizedNearBoundary
public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.HopfBarrierTraceComparison
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.WeakSolutionTransport

/-! The normalized donor-to-boundary estimate with the actual cap trace. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

open Filter MeasureTheory Metric Set Elliptic
open scoped ENNReal

/-- The normalized Hopf comparison takes a nonnegative solution with a
genuine cap trace and lower values on each eligible donor ball. Its
boundary constant and radius are fixed before the kernel and target. -/
theorem normalized_kernel_hopf_step_exists
    {d : ℕ} (hd : 0 < d) {s α σ lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hα : 0 < α) (hαs : α < s) (hσ : 0 < σ) (hσs : σ < s)
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (Ω D : Set (Space d)) (hΩ : IsC1AlphaDomain α Ω) (hD : IsC1AlphaDomain α D)
    (h₀ : (0 : Space d) ∈ frontier Ω) (hIn : Ω ∩ ball 0 1 ⊆ D)
    (hOut : D ⊆ Ω ∩ ball 0 2) :
    ∃ C R₀ : ℝ, 0 < C ∧ 0 < R₀ ∧ R₀ ≤ 1 / 64 ∧
      ∀ (K : Kernel d), IsEllipticKernel s lower upper K →
      IsHolderKernelOn s σ upper (cylinder s univ 1) K →
      ∀ τ ∈ Ico (-(1 / 2 : ℝ)) 0,
      ∀ z ∈ frontier Ω ∩ ball (0 : Space d) (1 / 8),
      ∀ x ∈ Ω, ∀ {R m : ℝ}, 0 < R → R ≤ R₀ → 0 < m → m ≤ R / 4 →
      boundaryDistance Ω x = m → dist x z = m →
      let a := τ - R ^ (2 * s)
      let I := backwardInterval s τ R
      let E := Ω ∩ ball z R
      ∀ (u U : SpaceTime d → ℝ) (V : Set (SpaceTime d)) (c : ℝ), 0 < c →
        IsWeakSolution s K I E u 0 →
        (∀ᵐ w ∂volume.restrict (I ×ˢ (univ : Set (Space d))), 0 ≤ u w) →
        IsContinuousRepresentativeOn V u U → (τ, x) ∈ V → I ×ˢ E ⊆ V →
        (∀ y : Space d, dist y z = 4 * R →
          closedBall y (5 * R / 2) ⊆ Ω →
          (∀ w ∈ closedBall y R, 3 * R / 2 ≤ boundaryDistance Ω w) →
          ∀ᵐ w ∂volume.restrict (I ×ˢ ball y R), c ≤ u w) →
        ∀ (H : ℝ → Lp ℝ 2 (volume.restrict E)), ContinuousOn H (Icc a τ) →
          (∀ᵐ t ∂volume.restrict I, (H t : Space d → ℝ) =ᵐ[volume.restrict E]
            fun y => u (t, y)) →
          C * c * R ^ (-s) * m ^ s ≤ U (τ, x) := by
  obtain ⟨C, R₀, A, Cchart, hC, hR₀, hSmall, _, _, _, hHopf⟩ :=
    hopf_normalized_near_boundary_lower_exists hd hs hs₁ hds hα hαs hσ hσs hlower hupper
      Ω D hΩ hD h₀ hIn hOut
  refine ⟨C, R₀, hC, hR₀, hSmall, ?_⟩
  intro K hK hKH τ hτ z hz x hx R m hR hRR₀ hm hmR hMx hMz a I E
    u U V c hc hu hPos hU hTarget hV hDonor H hH hHRep
  obtain ⟨chart, _, hAt⟩ := hHopf K hK hKH τ hτ z hz
  obtain ⟨hDist, hBig, hDpth, hBoundary⟩ := hAt x hx hR hRR₀ hm hmR hMx hMz
  let y := z + (4 * R) • chart.normal
  have haτ : a < τ := sub_lt_self _ (Real.rpow_pos_of_pos hR _)
  have hDonor' : ∀ᵐ w ∂volume.restrict (I ×ˢ ball y R), c ≤ u w :=
    hDonor y hDist hBig hDpth
  refine hBoundary u U V c hc hU hTarget hV ?_
  intro φ Hφ hφ hExt _ _ hHφ hHφa hHφRep
  have hφPast : IsWeakSolution s K I E φ 0 :=
    IsWeakSolution.restrict_time s K (Ioo a (τ + R ^ (2 * s))) I E φ 0 hφ isOpen_Ioo
      (Ioo_subset_Ioo le_rfl (le_add_of_nonneg_right (Real.rpow_nonneg hR.le _)))
  have hHφRep' : ∀ᵐ t ∂volume.restrict I,
      (Hφ t : Space d → ℝ) =ᵐ[volume.restrict E] fun y => φ (t, y) := by
    filter_upwards [ae_restrict_mem (show MeasurableSet I from measurableSet_Ioo)] with t ht
    exact hHφRep t (Ioo_subset_Icc_self ht)
  exact hopf_variable_barrier_le_of_actual_trace hd hs hs₁ haτ hlower hupper
    measurableSet_ball K hK u 0 φ hc.le hu hPos
    (ae_of_all _ fun _ => le_rfl) hDonor' H hH hHRep hφPast hExt Hφ hHφ hHφa hHφRep'

end MathLeanDirichletHeatKernelBounds.Internal.HeatKernel
