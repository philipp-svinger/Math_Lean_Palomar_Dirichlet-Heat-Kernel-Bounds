/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Interior.PhysicalWeakTailL2
public import MathLeanDirichletHeatKernelBounds.Internal.Interior.NegativeMeasureToPoint
import Mathlib.Tactic.Positivity

/-! The actual unit measure-to-point result under natural finite extended
time-Lp ordinary-tail data. The data-only constants are chosen before p. -/

@[expose] public section
noncomputable section
namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open MeasureTheory Set
open MathLeanDirichletHeatKernelBounds.Internal
open MathLeanDirichletHeatKernelBounds.Internal.Variational
open scoped ENNReal

/-- Small actual low-set measure forces positivity on the inner unit cylinder
from a finite extended time-Lp ordinary tail, for every p≥2 including infinity.
The threshold constants depend only on the equation data. -/
theorem publicWeak_finiteLp_tail_unit_measure_to_point_exists
    {d : ℕ} (hd : 0 < d) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (lambda Lambda : ℝ) (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda) :
    ∃ nu c : ℝ, 0 < nu ∧ nu < 1 ∧ 0 < c ∧ c < 1 ∧ 1 < 1 / nu ∧
      ∀ p : ℝ≥0∞, 2 ≤ p →
      ∀ delta : ℝ, 0 < delta → delta ≤ 1 →
      ∀ (K : Kernel d), IsEllipticKernel s lambda Lambda K →
      ∀ u : SpaceTime d → ℝ,
        IsWeakSolution s K (Ioo (-delta) 0) (Metric.ball (0 : Space d) 1)
          u (fun _ => 0) →
        tailTimeNorm p (Ioo (-delta) 0) s (1 / 2 : ℝ) (0 : Space d) u < ∞ →
        (∀ᵐ z ∂volume.restrict
          (Ioo (-delta) 0 ×ˢ Metric.ball (0 : Space d) 1), 0 ≤ u z) →
      ∀ M : ℝ, 0 < M →
        (∀ᵐ t ∂volume.restrict (Ioo (-delta) 0),
          tail s (1 / 2) (0 : Space d) (fun z => negativePart (u z)) t ≤
            ENNReal.ofReal M) →
        (((volume : Measure (SpaceTime d)).restrict
          (Ioo (-delta) 0 ×ˢ Metric.ball (0 : Space d) 1)) {z | u z < M}).toReal /
            delta ≤ c * delta ^ (1 / nu) →
        ∀ᵐ z ∂volume.restrict
          (Ioo (-delta * (1 / 2 : ℝ) ^ (2 * s)) 0 ×ˢ
            Metric.ball (0 : Space d) (1 / 2)), M / 2 ≤ u z := by
  obtain ⟨nu, c, hnu, hnu1, hc, hc1, hExponent, hUnit⟩ :=
    publicWeak_unit_negative_measure_to_point_exists hd hs0 hs1
      lambda Lambda hlambda hLambda
  refine ⟨nu, c, hnu, hnu1, hc, hc1, hExponent, ?_⟩
  intro p hp delta hdelta hdelta1 K hK u hu htail hnonneg M hM htailMinus hInitial
  have hrealTail : MemLp
      (fun t => (tail s (1 / 2 : ℝ) (0 : Space d) u t).toReal) 2
      (volume.restrict (Ioo (-delta) 0)) := by
    exact (publicWeak_physical_ordinaryTail_memLp_two hd hs0
      (-delta) 0 (0 : Space d) (1 : ℝ) (by positivity)
      K u (fun _ => 0) hu p hp htail
      (0 : Space d) (1 / 2 : ℝ) (by positivity)).2
  exact hUnit delta hdelta hdelta1 K hK u hu hrealTail hnonneg M hM
    htailMinus hInitial

end MathLeanDirichletHeatKernelBounds.Internal.Interior
