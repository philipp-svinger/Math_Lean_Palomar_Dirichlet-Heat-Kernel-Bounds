/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.LocalEnergyPairing
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.ZeroExteriorSpace
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.WeakSolutionTransport
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.AncientStationaryProfile
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.StationaryPublicProjection

/-! Recover the spatial energy equation of a stationary ancient half-space limit. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open Filter MeasureTheory Metric Set
open scoped ENNReal InnerProductSpace

/-- A stationary limit with the ancient cap equations supplies the actual
elliptic half-space data at all radii for the same density kernel. -/
theorem stationary_ancient_caps_natural_halfspace_data
    {d : ℕ} {s : ℝ} (hs : 0 < s)
    (K₀ : Space d → Space d → ℝ≥0∞) (ν : Space d) (hν : ‖ν‖ = 1)
    (φ : Space d → ℝ) (hφ : Continuous φ)
    (hWeak : ∀ R : ℝ, 1 ≤ R → IsWeakSolution s (fun _ => K₀)
      (Ioo (-(R ^ (2 * s))) 0) ({x | 0 < inner ℝ x ν} ∩ ball (0 : Space d) R)
      (fun z => φ z.2) 0)
    (hZero : (fun z : SpaceTime d => φ z.2) =ᵐ[(volume : Measure (SpaceTime d)).restrict
      (Iio (0 : ℝ) ×ˢ {x | inner ℝ x ν ≤ 0})] 0) :
    (∀ x, inner ℝ x ν ≤ 0 → φ x = 0) ∧
    (∀ R : ℝ, 0 < R → MemLocalEnergy s (ball (0 : Space d) R) (ball 0 R) φ) ∧
    weightedTailNorm s φ < ⊤ ∧
    ∀ R : ℝ, 0 < R →
      ∀ p : HsZero d s ({x | 0 < inner ℝ x ν} ∩ ball (0 : Space d) R),
        energyForm (fun _ => K₀) 0 φ (Hs.toL2 s (p : Hs d s)) = 0 := by
  let J := Ioo (-1 : ℝ) 0
  let H : Set (Space d) := {x | 0 < inner ℝ x ν}
  let B (R : ℝ) := ball (0 : Space d) R
  let U : SpaceTime d → ℝ := fun z => φ z.2
  let K : Kernel d := fun _ => K₀
  have hφZero : ∀ x, inner ℝ x ν ≤ 0 → φ x = 0 :=
    stationary_spatial_zero_of_ancient_exterior ν hν U φ hφ EventuallyEq.rfl hZero
  have hFixed : ∀ R : ℝ, 0 < R → IsWeakSolution s K J (H ∩ B R) U 0 := by
    intro R _
    let S := max 1 R
    have hS : 1 ≤ S := le_max_left _ _
    have hPow : 1 ≤ S ^ (2 * s) := Real.one_le_rpow hS (mul_nonneg (by norm_num) hs.le)
    have hT : J ⊆ Ioo (-(S ^ (2 * s))) 0 := Ioo_subset_Ioo_left (neg_le_neg hPow)
    have hSpace : H ∩ B R ⊆ H ∩ B S :=
      inter_subset_inter_right H (ball_subset_ball (le_max_right _ _))
    have hOpen : IsOpen (H ∩ B R) :=
      (isOpen_lt continuous_const (continuous_id.inner continuous_const)).inter isOpen_ball
    have hTime := IsWeakSolution.restrict_time s K (Ioo (-(S ^ (2 * s))) 0)
      J (H ∩ B S) U 0 (hWeak S hS) isOpen_Ioo hT
    exact IsWeakSolution.restrict_space s K J (H ∩ B S) (H ∩ B R) U 0 hTime hOpen hSpace
  exact ⟨hφZero, stationary_halfspace_natural_data_of_isWeakSolution (by norm_num : (-1 : ℝ) < 0)
    hs K₀ ν φ hφ hφZero hFixed⟩

end MathLeanDirichletHeatKernelBounds.Internal.Variational
