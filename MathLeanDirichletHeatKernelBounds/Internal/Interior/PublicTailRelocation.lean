/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Interior.PhysicalWeakTailL2

/-! Finiteness of the original extended time-tail norm at every center and
positive radius, derived from the actual public weak solution and one tail. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open MeasureTheory Set
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ENNReal

/-- One finite ordinary time-tail norm at half the weak domain radius supplies
the same finite extended exponent at every center and positive radius. -/
theorem publicWeak_physical_ordinaryTailTimeNorm_lt_top
    {d : ℕ} (hd : 0 < d) {s a b : ℝ} (hs : 0 < s)
    (x0 : Space d) (R : ℝ) (hR : 0 < R) (K : Kernel d)
    (u f : SpaceTime d → ℝ)
    (hsol : IsWeakSolution s K (Ioo a b) (Metric.ball x0 R) u f)
    (p : ℝ≥0∞) (hp : 1 ≤ p)
    (hTail : tailTimeNorm p (Ioo a b) s (R / 2) x0 u < ∞)
    (y0 : Space d) (r : ℝ) (hr : 0 < r) :
    tailTimeNorm p (Ioo a b) s r y0 u < ∞ := by
  have hum : AEStronglyMeasurable u
      (volume.restrict (Ioo a b ×ˢ (Set.univ : Set (Space d)))) := hsol.2.2.2.1
  have hweighted := eLpNorm_weightedTailNorm_lt_top_of_ball_mixed_top_two
    hd hs x0 R hR p hp (Ioo a b) measure_Ioo_lt_top u hum
      hsol.2.2.2.2.2.1 hTail
  exact tailTimeNorm_lt_top_of_weightedTailTimeLp hd hs hr y0 p (Ioo a b)
    u hum hweighted

end MathLeanDirichletHeatKernelBounds.Internal.Interior
