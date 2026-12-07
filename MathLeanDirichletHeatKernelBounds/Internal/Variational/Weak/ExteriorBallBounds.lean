/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.ExteriorBallEvolution
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.PublicHomogeneousBounds

/-! Zero-one bounds for actual parabolic separated-indicator exterior solutions.
The original time coefficient is allowed to be merely L². -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set Filter
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ENNReal Topology

/-- Construct and bound the actual parabolic exterior-indicator solution. The
initial trace and coefficient lie in `[0,1]`; no critical Sobolev restriction is
used, so this includes dimension one for every `0 < s < 1`. -/
theorem exteriorBall_parabolic_zero_one_exists
    {d : ℕ} (hd : 0 < d) {s lambda Lambda a b : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hab : a < b)
    (D B : Set (Space d)) (hD : IsOpen D) (hB : MeasurableSet B)
    (hbD : Bornology.IsBounded D) (hbB : Bornology.IsBounded B)
    (δ : ℝ) (hδ : 0 < δ) (hsep : ∀ x ∈ D, ∀ y ∈ B, δ ≤ ‖x - y‖)
    (K : Kernel d) (hK : IsEllipticKernel s lambda Lambda K)
    (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda)
    (c : ℝ → ℝ) (hc : MemLp c 2 (volume.restrict (Ioo a b)))
    (hcBounds : ∀ t ∈ Ioo a b, 0 ≤ c t ∧ c t ≤ 1)
    (h₀ : Lp ℝ 2 (volume.restrict D))
    (h₀Lower : (fun _ => (0 : ℝ)) ≤ᵐ[volume.restrict D] (h₀ : Space d → ℝ))
    (h₀Upper : (h₀ : Space d → ℝ) ≤ᵐ[volume.restrict D] (fun _ => 1)) :
    ∃ (u : SpaceTime d → ℝ) (h : ℝ → Lp ℝ 2 (volume.restrict D)),
      IsWeakSolution s K (Ioo a b) D u (fun _ => 0) ∧
      (∀ t x, x ∉ D → u (t, x) = c t * B.indicator (fun _ => 1) x) ∧
      ContinuousOn h (Icc a b) ∧ h a = h₀ ∧
      (∀ t, ∃ hm : MemLp (fun x => u (t, x)) 2 (volume.restrict D),
        hm.toLp (fun x => u (t, x)) = h t) ∧
      (∫⁻ t in Ioo a b,
        fractionalEnergy s D univ (fun x => u (t, x))) < (∞ : ℝ≥0∞) ∧
      (∀ t ∈ Icc a b,
        ((0 : Space d → ℝ) ≤ᵐ[volume.restrict D] (h t : Space d → ℝ)) ∧
        ((h t : Space d → ℝ) ≤ᵐ[volume.restrict D] 1)) ∧
      (((0 : SpaceTime d → ℝ) ≤ᵐ[volume.restrict (Ioo a b ×ˢ D)] u) ∧
        u ≤ᵐ[volume.restrict (Ioo a b ×ˢ D)] (fun _ => 1)) ∧
      (∀ g₀ : Space d → ℝ, ∀ hg₀ : MemLp g₀ 2 (volume.restrict D),
        hg₀.toLp g₀ = h₀ → ∀ E : Set (Space d), E ⊆ D →
        Tendsto (fun t => eLpNorm (fun x => u (t, x) - g₀ x) 2 (volume.restrict E))
          (𝓝[>] a) (𝓝 0)) := by
  obtain ⟨u, h, hu, hout, hcont, hinit, hsections, huE, hinitial⟩ :=
    exteriorBall_parabolic_solution_exists hd hs0 hs1 hab D B hD hB hbD hbB
      δ hδ hsep K hK hlambda hLambda c hc h₀
  have htrace : ∀ᵐ t ∂volume.restrict (Ioo a b),
      (h t : Space d → ℝ) =ᵐ[volume.restrict D] (fun x => u (t, x)) := by
    exact Eventually.of_forall fun t => by
      obtain ⟨hm, heq⟩ := hsections t
      rw [← heq]
      exact hm.coeFn_toLp
  have houtLower : (fun _ => (0 : ℝ)) ≤ᵐ[
      volume.restrict (Ioo a b ×ˢ Dᶜ)] u := by
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod hD.measurableSet.compl)] with z hz
    rw [hout z.1 z.2 hz.2]
    exact (exteriorBall_timeLift_bounds B (Ioo a b) c hcBounds z.1 hz.1 z.2).1
  have houtUpper : u ≤ᵐ[volume.restrict (Ioo a b ×ˢ Dᶜ)] (fun _ => 1) := by
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod hD.measurableSet.compl)] with z hz
    rw [hout z.1 z.2 hz.2]
    exact (exteriorBall_timeLift_bounds B (Ioo a b) c hcBounds z.1 hz.1 z.2).2
  have hiLower : (fun _ => (0 : ℝ)) ≤ᵐ[volume.restrict D] (h a : Space d → ℝ) := by
    rwa [hinit]
  have hiUpper : (h a : Space d → ℝ) ≤ᵐ[volume.restrict D] (fun _ => 1) := by
    rwa [hinit]
  have hBounds := weakSolution_zero_one_bound_of_fullInteraction hd s a b hs0 hs1
    hab D u hu huE houtLower houtUpper h hcont htrace hiLower hiUpper
    (hlambda.le.trans hLambda) hK.1 (fun t x y hxy => (hK.2.2 t x y hxy).2)
  exact ⟨u, h, hu, hout, hcont, hinit, hsections, huE, hBounds.1, hBounds.2, hinitial⟩

end MathLeanDirichletHeatKernelBounds.Internal.Variational
