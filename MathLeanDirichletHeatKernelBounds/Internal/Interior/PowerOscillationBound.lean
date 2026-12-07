/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Interior.BoundedOscillationDecay
public import MathLeanDirichletHeatKernelBounds.Internal.Interior.GeometricScaleInterpolation
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! A data-only power modulus for the actual AE ranges of bounded unforced
quadratic weak solutions, obtained by interpolating their PDE oscillation
decay across geometric scales. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open MeasureTheory Metric Set
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ENNReal

private theorem standard_cylinder_subset_of_radius_le
    {d : ℕ} {s t0 r R : ℝ} (hs : 0 < s) (x0 : Space d)
    (hr : 0 < r) (hrR : r ≤ R) :
    Ioo (t0 - r ^ (2 * s)) t0 ×ˢ ball x0 r ⊆
      Ioo (t0 - R ^ (2 * s)) t0 ×ˢ ball x0 R := by
  have htime : r ^ (2 * s) ≤ R ^ (2 * s) :=
    Real.rpow_le_rpow hr.le hrR (by linarith)
  intro z hz
  rcases z with ⟨t, x⟩
  rcases hz with ⟨ht, hx⟩
  exact ⟨⟨by linarith [ht.1, htime], ht.2⟩, ball_subset_ball hrR hx⟩

/-- Actual bounded weak solutions have a data-only power bound for their
essential range on every smaller standard cylinder centered at the same point.
The finite time-infinity tail is the original extended tail at half radius,
and no signed-tail or scale-by-scale hypotheses are supplied by the caller. -/
theorem publicWeak_bounded_oscillation_power_bound_exists
    {d : ℕ} (hd : 0 < d) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (lambda Lambda : ℝ) (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda) :
    ∃ beta C : ℝ,
      0 < beta ∧
      beta < min 1 (2 * s) ∧
      0 < C ∧
      ∀ t0 : ℝ, ∀ x0 : Space d, ∀ R : ℝ, 0 < R →
      ∀ K : Kernel d, IsEllipticKernel s lambda Lambda K →
      ∀ u : SpaceTime d → ℝ,
        IsWeakSolution s K (Ioo (t0 - R ^ (2 * s)) t0)
          (ball x0 R) u (fun _ => 0) →
        tailTimeNorm ∞ (Ioo (t0 - R ^ (2 * s)) t0) s (R / 2) x0 u < ∞ →
        ∀ A : ℝ, 0 ≤ A →
        (∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict
          (Ioo (t0 - R ^ (2 * s)) t0 ×ˢ ball x0 R), |u z| ≤ A) →
        ∀ r : ℝ, 0 < r → r ≤ R →
          ∃ ell : ℝ,
            ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict
              (Ioo (t0 - r ^ (2 * s)) t0 ×ˢ ball x0 r),
              ell ≤ u z ∧
                u z ≤ ell + C * (r / R) ^ beta *
                  (2 * A + (tailTimeNorm ∞
                    (Ioo (t0 - R ^ (2 * s)) t0) s R x0 u).toReal) := by
  obtain ⟨eta, theta, heta, heta1, htheta, htheta1, hDecay⟩ :=
    publicWeak_bounded_oscillation_decay_exists
      hd hs0 hs1 lambda Lambda hlambda hLambda
  let q : ℝ := 1 - eta / 4
  have hq0 : 0 < q := by
    dsimp [q]
    linarith
  have hq1 : q < 1 := by
    dsimp [q]
    linarith
  obtain ⟨beta, C, hbeta, hbetaCap, hC, _, _, hScales⟩ :=
    exists_geometric_scale_interpolation s theta q hs0 htheta htheta1 hq0 hq1
  refine ⟨beta, C, hbeta, hbetaCap, hC, ?_⟩
  intro t0 x0 R hR K hK u hWeak hTail A hA hLocal r hr hrR
  let I : Set ℝ := Ioo (t0 - R ^ (2 * s)) t0
  let tailSize : ℝ := (tailTimeNorm ∞ I s R x0 u).toReal
  let omega : ℝ := 2 * A + tailSize
  obtain ⟨levels, _, _, _, hLevelRange⟩ :=
    hDecay t0 x0 R hR K hK u hWeak hTail A hA hLocal
  obtain ⟨n, _, hrScale, hqPower⟩ := hScales R r hR hr hrR
  have hRangeN :
      ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict
        (Ioo (t0 - (theta ^ n * R) ^ (2 * s)) t0 ×ˢ
          ball x0 (theta ^ n * R)),
        levels n ≤ u z ∧ u z ≤ levels n + q ^ n * omega := by
    simpa only [q, omega, tailSize, I] using hLevelRange n
  have hRangeSmall :
      ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict
        (Ioo (t0 - r ^ (2 * s)) t0 ×ˢ ball x0 r),
        levels n ≤ u z ∧ u z ≤ levels n + q ^ n * omega :=
    hRangeN.filter_mono (ae_mono (Measure.restrict_mono
      (standard_cylinder_subset_of_radius_le hs0 x0 hr hrScale) le_rfl))
  have htailSize : 0 ≤ tailSize := by
    dsimp only [tailSize]
    exact ENNReal.toReal_nonneg
  have homega : 0 ≤ omega := by
    dsimp only [omega]
    exact add_nonneg (mul_nonneg (by norm_num) hA) htailSize
  have hwidth : q ^ n * omega ≤ C * (r / R) ^ beta * omega :=
    mul_le_mul_of_nonneg_right hqPower homega
  refine ⟨levels n, ?_⟩
  filter_upwards [hRangeSmall] with z hz
  refine ⟨hz.1, ?_⟩
  change u z ≤ levels n + C * (r / R) ^ beta * omega
  calc
    u z ≤ levels n + q ^ n * omega := hz.2
    _ ≤ levels n + C * (r / R) ^ beta * omega :=
      add_le_add le_rfl hwidth

end MathLeanDirichletHeatKernelBounds.Internal.Interior
