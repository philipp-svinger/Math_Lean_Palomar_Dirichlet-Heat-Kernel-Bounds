/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Estimates.NestedBallCutoffNearBounds
import MathLeanDirichletHeatKernelBounds.Internal.Interior.GivenCutoffEnergy

/-! A smooth nested-ball cutoff globalizes regional fractional energy with an
explicit reciprocal-gap power. This is the bounded spatial globalization step
for arbitrary two-radius estimates; it does not assert the full two-radius
inequality or its iteration. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory MeasureTheory.Measure Set
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ENNReal

variable {d : ℕ}

/-- For every nested pair of positive radii, an actual smooth cutoff equal to
one on the inner closed ball globalizes every regional finite-energy input.
The spatial Lipschitz constant is a universal multiple of the reciprocal
radius gap, and the full Gagliardo integral costs only twice the regional
energy plus an explicit gap-to-the-`-2s` local-mass term. -/
theorem exists_nested_ball_cutoff_regional_energy_bound
    (hd : 0 < d) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    ∃ Cchi : ℝ, 0 < Cchi ∧
      ∃ Cenergy : ℝ, 0 < Cenergy ∧
        ∀ (x₀ : Space d) (rho sigma : ℝ),
          0 ≤ rho → rho < sigma →
          ∃ eta : Space d → ℝ,
            ContDiff ℝ (↑(⊤ : ℕ∞)) eta ∧
            (∀ x, eta x ∈ Icc (0 : ℝ) 1) ∧
            (∀ x ∈ Metric.closedBall x₀ rho, eta x = 1) ∧
            HasCompactSupport eta ∧
            tsupport eta ⊆ Metric.ball x₀ ((rho + sigma) / 2) ∧
            LipschitzWith (Real.toNNReal (Cchi / (sigma - rho))) eta ∧
            ∀ u : Space d → ℝ,
              MemLocalEnergy s (Metric.ball x₀ sigma)
                (Metric.ball x₀ sigma) u →
              MemHs s (fun x => eta x * u x) ∧
                (∫ z : Space d × Space d,
                  (gagliardoDifference s (fun x => eta x * u x) z) ^ 2) ≤
                  2 * (∫ z : Space d × Space d in
                    Metric.ball x₀ sigma ×ˢ Metric.ball x₀ sigma,
                    (gagliardoDifference s u z) ^ 2) +
                    Cenergy * (sigma - rho) ^ (-2 * s) *
                      (∫ y : Space d in Metric.ball x₀ sigma, (u y) ^ 2) := by
  obtain ⟨C₀, hC₀, hcut⟩ := exists_nested_ball_cutoff (d := d)
  let Cchi : ℝ := 2 * C₀
  let A : ℝ := (d : ℝ) * (volume : Measure (Space d)).real
    (Metric.ball (0 : Space d) 1) * ((2 - 2 * s)⁻¹ + (2 * s)⁻¹)
  let Cenergy : ℝ := 4 * (Cchi ^ 2 + 1) * A
  have hA : 0 < A := by
    dsimp [A]
    exact mul_pos
      (mul_pos (Nat.cast_pos.mpr hd) (unit_ball_volume_real_pos hd))
      (add_pos (inv_pos.mpr (by linarith)) (inv_pos.mpr (by linarith)))
  have hCchi : 0 < Cchi := by
    dsimp [Cchi]
    positivity
  have hCenergy : 0 < Cenergy := by
    dsimp [Cenergy]
    exact mul_pos (mul_pos (by norm_num) (by positivity)) hA
  refine ⟨Cchi, hCchi, Cenergy, hCenergy, ?_⟩
  intro x₀ rho sigma hrho hrs
  let m : ℝ := (rho + sigma) / 2
  have hrm : rho < m := by dsimp [m]; linarith
  have hms : m < sigma := by dsimp [m]; linarith
  have hsigma : 0 < sigma := lt_of_le_of_lt hrho hrs
  have hdelta : 0 < sigma - rho := sub_pos.mpr hrs
  obtain ⟨eta, heta, hrange, hone, hcompact, houter, hlip₀⟩ :=
    hcut x₀ rho m hrho hrm
  have hmidgap : m - rho = (sigma - rho) / 2 := by
    dsimp [m]
    ring
  have hscale : C₀ / (m - rho) = Cchi / (sigma - rho) := by
    rw [hmidgap]
    dsimp [Cchi]
    field_simp [ne_of_gt hdelta]
  have hlip : LipschitzWith (Real.toNNReal (Cchi / (sigma - rho))) eta := by
    rw [← hscale]
    exact hlip₀
  refine ⟨eta, heta, hrange, hone, hcompact, houter, hlip, ?_⟩
  intro u hu
  simpa only [Cenergy, A] using
    (MathLeanDirichletHeatKernelBounds.Internal.Interior.givenCutoff_local_energy_bound
      hd hs0 hs1 x₀ hsigma hdelta hms (le_of_lt hCchi) eta heta hrange houter hlip u hu)

end MathLeanDirichletHeatKernelBounds.Internal.Variational
