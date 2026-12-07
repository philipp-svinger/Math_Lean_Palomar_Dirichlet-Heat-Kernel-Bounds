/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.HopfCompactPositivity
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.BoundaryDistance

/-! The complementary part of the Hopf estimate on a compact interior patch. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open MeasureTheory Metric Set
open scoped ENNReal

/-- Once the strictly positive earlier value is given, the sharp distance
lower bound away from the boundary follows from the common compact
interior infimum of the original continuous solution. -/
theorem hopf_positive_depth_away_from_boundary_exists
    {d : ℕ} {s lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    {p q r : ℝ≥0∞} (hp : 2 ≤ p) (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hGap : (d : ℝ) * invExponent r + 2 * s * invExponent q < s)
    (Ω : Set (Space d)) (hΩ : IsOpen Ω) (hZero : (0 : Space d) ∈ frontier Ω)
    (K : Kernel d) (hK : IsEllipticKernel s lower upper K)
    (u f U : SpaceTime d → ℝ) {δ : ℝ} (hδ : 0 < δ) :
    let J := Ioo (-1 : ℝ) 0
    let B := ball (0 : Space d) 1
    let D := Ω ∩ B
    let a := -((3 / 4 : ℝ) ^ (2 * s))
    IsWeakSolution s K J D u f →
    u =ᵐ[volume.restrict (J ×ˢ (B \ Ω))] 0 →
    mixedLpNorm q r J D f < ∞ → tailTimeNorm p J s (1 / 2) 0 u < ∞ →
    (∀ᵐ z ∂volume.restrict (J ×ˢ D), 0 ≤ f z) →
    (∀ᵐ z ∂volume.restrict (J ×ˢ univ), 0 ≤ u z) →
    IsContinuousRepresentativeOn (cylinder s univ 1) u U →
    (∃ y ∈ Ω ∩ ball (0 : Space d) (1 / 2), 0 < U (a, y)) →
    ∃ c : ℝ, 0 < c ∧ ∀ z ∈ cylinder s Ω (1 / 2),
      δ ≤ boundaryDistance Ω z.2 → c * boundaryDistance Ω z.2 ^ s ≤ U z := by
  intro J B D a hu huZero hfNorm huTail hf₀ hu₀ hU hEarlier
  let b := -((1 / 2 : ℝ) ^ (2 * s))
  let E := closedBall (0 : Space d) (1 / 2) ∩ {x | δ ≤ boundaryDistance Ω x}
  have hab : a < b := neg_lt_neg
    (Real.rpow_lt_rpow (by norm_num) (by norm_num) (show 0 < 2 * s by positivity))
  have hb : b < 0 := neg_neg_of_pos (Real.rpow_pos_of_pos (by norm_num) _)
  have hE : IsCompact E := (isCompact_closedBall _ _).inter_right
    (isClosed_le continuous_const (continuous_infDist_pt Ωᶜ))
  have hED : E ⊆ D := by
    intro x hx
    refine ⟨?_, closedBall_subset_ball (by norm_num) hx.1⟩
    by_contra hxΩ
    exact hδ.not_ge ((boundaryDistance_zero_of_compl hxΩ) ▸ hx.2)
  obtain ⟨c, hc, hC⟩ := hopf_positive_infimum_on_compact_interior_exists
    hs hs₁ hds hlower hupper hp hq hr hGap Ω hΩ K hK u f U hu huZero hfNorm huTail hf₀ hu₀ hU
    hEarlier E hE hED b hab hb
  refine ⟨c, hc, ?_⟩
  intro z hz hDepth
  have hzE : z.2 ∈ E := ⟨ball_subset_closedBall hz.2.2, hDepth⟩
  have hDepthOne : boundaryDistance Ω z.2 ≤ 1 := by
    have h := boundaryDistance_le_add_dist Ω z.2 0
    rw [boundaryDistance_zero_of_frontier hZero, zero_add, dist_zero_right] at h
    exact h.trans ((mem_ball_zero_iff.mp hz.2.2).le.trans (by norm_num))
  calc
    c * boundaryDistance Ω z.2 ^ s ≤ c :=
      mul_le_of_le_one_right hc.le
        (Real.rpow_le_one (boundaryDistance_nonneg Ω z.2) hDepthOne hs.le)
    _ ≤ U z := hC z ⟨⟨hz.1.1.le, hz.1.2⟩, hzE⟩

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic

end
