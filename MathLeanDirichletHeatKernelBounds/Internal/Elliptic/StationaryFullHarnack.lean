/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.StationaryChildLocalEstimate
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.StationaryL1WeakHarnack
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.StationaryPositiveTailBound
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.StationaryRadiusIteration
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! An all-dimension stationary full Harnack consequence for an actual
elliptic InteractionLift, assembled from the stationary child estimate,
radius iteration, and the stationary mass and tail weak Harnack estimates. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open MeasureTheory Set Metric
open MathLeanDirichletHeatKernelBounds.Internal
open MathLeanDirichletHeatKernelBounds.Internal.Variational
open scoped ENNReal

private theorem continuous_le_of_ae_le_on_ball
    {d : ℕ} {r : ℝ} {f g : Space d → ℝ}
    (hf : ContinuousOn f (ball (0 : Space d) r))
    (hg : ContinuousOn g (ball (0 : Space d) r))
    (hfg : ∀ᵐ x ∂(volume : Measure (Space d)).restrict
      (ball (0 : Space d) r), f x ≤ g x) :
    ∀ x ∈ ball (0 : Space d) r, f x ≤ g x := by
  have heq : (fun x => max (f x) (g x)) =ᵐ[
      (volume : Measure (Space d)).restrict (ball (0 : Space d) r)]
      (fun x => g x) := by
    filter_upwards [hfg] with x hx
    exact max_eq_right hx
  have hevery := Measure.eqOn_open_of_ae_eq heq isOpen_ball (hf.sup hg) hg
  intro x hx
  exact max_eq_right_iff.mp (hevery hx)

/-- For every stationary elliptic kernel, a continuous nonnegative harmonic
InteractionLift on the stated parent ball satisfies the full Harnack comparison
between every pair of points in the inner ball. The positive constant is chosen
from dimension, order, and ellipticity data before the kernel and solution. -/
theorem elliptic_stationary_full_harnack_exists
    {d : ℕ} (hd : 0 < d) {s lambda Lambda : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1)
    (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (K0 : Space d → Space d → ℝ≥0∞),
      IsEllipticKernel s lambda Lambda (fun _ => K0) →
      ∀ (u : InteractionLift d s (ball (0 : Space d) (16 / 7))),
      (∀ p : HsZero d s (ball (0 : Space d) (16 / 7)),
        energyForm (fun _ => K0) 0 u (Hs.toL2 s (p : Hs d s)) = 0) →
      (∀ᵐ x ∂(volume : Measure (Space d)), 0 ≤ u x) →
      ContinuousOn (u : Space d → ℝ) (ball (0 : Space d) 1) →
      ∀ x ∈ ball (0 : Space d) (1 / 8 : ℝ),
        ∀ y ∈ ball (0 : Space d) (1 / 8 : ℝ),
          u x ≤ C * u y := by
  obtain ⟨Cchild, hCchild, hchildFactory⟩ :=
    elliptic_stationary_child_local_estimate_exists hd hs0 hs1 hlambda hLambda
  obtain ⟨Citer, hCiter, hiterationFactory⟩ :=
    continuous_ball_sup_radius_iteration_exists d hd Cchild hCchild
  obtain ⟨Cm, hCm, hmassFactory⟩ :=
    elliptic_stationary_l1_weak_harnack_exists hd hs0 hs1 hlambda hLambda
  obtain ⟨Ct, hCt, htailFactory⟩ :=
    elliptic_stationary_positive_tail_bound_exists hd hs0 hs1 hlambda hLambda
  refine ⟨Citer * (Cm + Ct), mul_pos hCiter (add_pos hCm hCt), ?_⟩
  intro K0 hK u hform hnonneg hcontinuous
  let mass : ℝ :=
    ∫ y in ball (0 : Space d) (9 / 20 : ℝ), (u : Space d → ℝ) y
  let tailValue : ℝ :=
    (tail s (1 / 8 : ℝ) (0 : Space d)
      (fun z : SpaceTime d => (u : Space d → ℝ) z.2) 0).toReal
  have hcontinuousInner :
      ContinuousOn (u : Space d → ℝ) (ball (0 : Space d) (1 / 8 : ℝ)) :=
    hcontinuous.mono (ball_subset_ball (by norm_num : (1 / 8 : ℝ) ≤ 1))
  have hnonnegOpen :
      ∀ x ∈ ball (0 : Space d) 1, 0 ≤ (u : Space d → ℝ) x :=
    continuous_le_of_ae_le_on_ball
      (r := 1) (f := fun _ : Space d => 0) (g := (u : Space d → ℝ))
      continuousOn_const hcontinuous (ae_restrict_of_ae hnonneg)
  have hquarterSubset :
      closedBall (0 : Space d) (1 / 4 : ℝ) ⊆ ball (0 : Space d) 1 := by
    intro x hx
    apply Metric.mem_ball.mpr
    exact lt_of_le_of_lt (Metric.mem_closedBall.mp hx) (by norm_num)
  have hcontinuousQuarter :
      ContinuousOn (u : Space d → ℝ)
        (closedBall (0 : Space d) (1 / 4 : ℝ)) :=
    hcontinuous.mono hquarterSubset
  have hnonnegQuarter :
      ∀ x ∈ closedBall (0 : Space d) (1 / 4 : ℝ),
        0 ≤ (u : Space d → ℝ) x := by
    intro x hx
    exact hnonnegOpen x (hquarterSubset hx)
  obtain ⟨_hMassIntegrable, hmassNonneg, hmassAe⟩ :=
    hmassFactory K0 hK u hform hnonneg
  have hmassPointwise :
      ∀ y ∈ ball (0 : Space d) (1 / 8 : ℝ),
        mass ≤ Cm * (u : Space d → ℝ) y :=
    continuous_le_of_ae_le_on_ball
      (r := 1 / 8) (f := fun _ : Space d => mass)
      (g := fun y => Cm * (u : Space d → ℝ) y)
      continuousOn_const (continuousOn_const.mul hcontinuousInner) hmassAe
  obtain ⟨_hTailFinite, htailAe⟩ :=
    htailFactory K0 hK u hform hnonneg
  have htailPointwise :
      ∀ y ∈ ball (0 : Space d) (1 / 8 : ℝ),
        tailValue ≤ Ct * (u : Space d → ℝ) y :=
    continuous_le_of_ae_le_on_ball
      (r := 1 / 8) (f := fun _ : Space d => tailValue)
      (g := fun y => Ct * (u : Space d → ℝ) y)
      continuousOn_const (continuousOn_const.mul hcontinuousInner) htailAe
  have htailValueNonneg : 0 ≤ tailValue := ENNReal.toReal_nonneg
  have hchild :
      ∀ rho sigma A : ℝ,
        (1 / 2 : ℝ) ≤ rho → rho < sigma → sigma ≤ 1 → 0 ≤ A →
        (∀ y ∈ ball (0 : Space d) (sigma / 4),
          (u : Space d → ℝ) y ≤ A) →
        ∀ x ∈ closedBall (0 : Space d) (rho / 4),
          (u : Space d → ℝ) x ≤ Cchild * (
            ((sigma - rho) / 8) ^ (-(d : ℝ) / 2) *
                Real.sqrt (A * mass) +
              ((sigma - rho) / 8) ^ (-(d : ℝ)) * mass + tailValue) := by
    intro rho sigma A hrho hrs hsigma hA hupper
    obtain ⟨_hIntegrable, _hMassNonneg, _hTailFinite', hpointwise⟩ :=
      hchildFactory K0 hK u hform hnonneg hcontinuous
        rho sigma hrho hrs hsigma A hA hupper
    simpa only [mass, tailValue] using hpointwise
  have hiteration := hiterationFactory
    (u : Space d → ℝ) mass tailValue
    hcontinuousQuarter hnonnegQuarter hmassNonneg htailValueNonneg hchild
  intro x hx y hy
  have hxclosed : x ∈ closedBall (0 : Space d) (1 / 8 : ℝ) :=
    Metric.mem_closedBall.mpr (Metric.mem_ball.mp hx).le
  have hupper := hiteration x hxclosed
  have hsum : mass + tailValue ≤ (Cm + Ct) * (u : Space d → ℝ) y := by
    calc
      mass + tailValue ≤ Cm * (u : Space d → ℝ) y +
          Ct * (u : Space d → ℝ) y :=
        add_le_add (hmassPointwise y hy) (htailPointwise y hy)
      _ = (Cm + Ct) * (u : Space d → ℝ) y := by ring
  calc
    (u : Space d → ℝ) x ≤ Citer * (mass + tailValue) := hupper
    _ ≤ Citer * ((Cm + Ct) * (u : Space d → ℝ) y) :=
      mul_le_mul_of_nonneg_left hsum hCiter.le
    _ = (Citer * (Cm + Ct)) * (u : Space d → ℝ) y := by ring

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic
