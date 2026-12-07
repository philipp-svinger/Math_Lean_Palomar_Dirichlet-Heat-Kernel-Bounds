/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Interval
public import Mathlib.Topology.ContinuousOn
public import MathLeanDirichletHeatKernelBounds.Internal.Interior.InteriorMixedLevelBalance

import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.SpatialTraceRestriction

/-! A continuous, unshifted spatial `L²` trace on an interior ball is obtained
from the actual public weak equation. The trace is selected before, and
independently of, any truncation level. -/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open MathLeanDirichletHeatKernelBounds.Internal
open MathLeanDirichletHeatKernelBounds.Internal.Variational
open scoped Topology ENNReal NNReal Interval InnerProductSpace

namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

/-- The original weak solution has a unique continuous spatial `L²` trace on
the closed time interval and the strictly inner ball. The representative
identity is asserted only for almost every interior time. -/
theorem publicWeak_interior_continuous_trace_exists_unique
    {d : ℕ} (hd : 0 < d) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hds : 2 * s < (d : ℝ))
    (q r : ℝ≥0∞) (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hgap : 2 * s * invExponent q + (d : ℝ) * invExponent r < 2 * s)
    (x₀ : Space d) (R rho : ℝ) (hR : 0 < R)
    (hRrho : R / 2 ≤ rho) (hrhoR : rho < R)
    (a b : ℝ) (hab : a < b)
    (lambda Lambda : ℝ) (K : Kernel d)
    (hK : IsEllipticKernel s lambda Lambda K)
    (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda)
    (u f : SpaceTime d → ℝ)
    (hweak : IsWeakSolution s K (Ioo a b) (Metric.ball x₀ R) u f)
    (hTail2 : MemLp (fun t => (tail s (R / 2) x₀ u t).toReal) 2
      (volume.restrict (Ioo a b)))
    (hForce : mixedLpNorm q r (Ioo a b) (Metric.ball x₀ R) f < ∞) :
    ∃ H : ℝ → Lp ℝ 2 (volume.restrict (Metric.ball x₀ rho)),
      ContinuousOn H (Icc a b) ∧
      (∀ᵐ t ∂volume.restrict (Ioo a b),
        (H t : Space d → ℝ) =ᵐ[volume.restrict (Metric.ball x₀ rho)]
          (fun x => u (t, x))) ∧
      ∀ H' : ℝ → Lp ℝ 2 (volume.restrict (Metric.ball x₀ rho)),
        ContinuousOn H' (Icc a b) →
        (∀ᵐ t ∂volume.restrict (Ioo a b),
          (H' t : Space d → ℝ) =ᵐ[volume.restrict (Metric.ball x₀ rho)]
            (fun x => u (t, x))) →
        ∀ t ∈ Icc a b, H' t = H t := by
  have hbase0 := publicWeak_interiorCutoff_arbitraryLevel_mixed_weighted_balance_exists
    hd hs0 hs1 hds q r hq hr hgap
  rcases hbase0 with ⟨_, _, _, _, _, hgeometry⟩
  let sigma : ℝ := (rho + R) / 2
  have hrhoSigma : rho < sigma := by
    dsimp [sigma]
    linarith
  have hSigmaR : sigma ≤ R := by
    dsimp [sigma]
    linarith
  have hgeometry' := hgeometry x₀ R rho sigma hR hRrho hrhoSigma hSigmaR
  rcases hgeometry' with
    ⟨eta, _, _, hEtaOne, _, _, _, _, hAfterEta⟩
  let theta : ℝ := (rho + 3 * sigma) / 4
  have hRhoTheta : rho < theta := by
    dsimp [theta, sigma]
    linarith
  have hlevelData := hAfterEta a b hab lambda Lambda K hK hlambda hLambda
    u f hweak hTail2 hForce 0
  rcases hlevelData with ⟨hlevel, _, hdata⟩
  have hlevelCont : ContinuousOn hlevel (Icc a b) := hdata.2.2.1
  let E : Set (Space d) := Metric.ball x₀ theta
  have hlevelRep : ∀ᵐ t ∂volume.restrict (Ioo a b),
      (hlevel t : Space d → ℝ) =ᵐ[volume.restrict E]
        (fun x => eta x * u (t, x)) := by
    simpa only [sub_zero] using hdata.2.2.2.1
  let D : Set (Space d) := Metric.ball x₀ rho
  have hD : MeasurableSet D := Metric.isOpen_ball.measurableSet
  have hDE : D ⊆ E := by
    intro x hx
    exact Metric.ball_subset_ball hRhoTheta.le hx
  have hEtaOneD : ∀ x ∈ D, eta x = 1 := by
    intro x hx
    exact hEtaOne x (Metric.ball_subset_closedBall hx)
  let H : ℝ → Lp ℝ 2 (volume.restrict D) := fun t =>
    domainL2RestrictCLM hDE (hlevel t)
  have htrace := continuousTrace_restrict_of_multiplier_one hD hDE
    (Ioo a b) (Icc a b) eta hEtaOneD u hlevel hlevelCont hlevelRep
  refine ⟨H, htrace.1, htrace.2, ?_⟩
  intro H' hH'cont hH'rep
  have hAE : H' =ᵐ[volume.restrict (Ioo a b)] H := by
    filter_upwards [hH'rep, htrace.2] with t hrep' hrep
    exact Lp.ext (hrep'.trans hrep.symm)
  have hEqOn : EqOn H' H (Icc a b) := by
    apply Measure.eqOn_Icc_of_ae_eq (volume : Measure ℝ) hab.ne
    · exact ae_restrict_of_ae_eq_of_ae_restrict Ioo_ae_eq_Icc hAE
    · exact hH'cont
    · exact htrace.1
  intro t ht
  exact hEqOn ht

end MathLeanDirichletHeatKernelBounds.Internal.Interior
