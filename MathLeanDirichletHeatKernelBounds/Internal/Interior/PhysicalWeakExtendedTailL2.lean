/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Interior.PhysicalWeakTailL2

/-! The original finite extended tail produces a finite extended time-L² tail
at every center and positive radius. This exposes the finiteness needed before
transporting the ordinary tail to smaller physical cylinders. -/

@[expose] public section
noncomputable section
namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open MeasureTheory Set
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ENNReal

/-- Recenter the actual extended time-L² tail using the natural weak class.
The almost everywhere extended finiteness is proved before identifying its
norm with the norm of its real representative. -/
theorem publicWeak_physical_tailTimeNorm_two_lt_top
    {d : ℕ} (hd : 0 < d) {s : ℝ} (hs0 : 0 < s)
    (a b : ℝ) (x₀ : Space d) (R₀ : ℝ) (hR₀ : 0 < R₀)
    (K : Kernel d) (u f : SpaceTime d → ℝ)
    (hu : IsWeakSolution s K (Ioo a b) (Metric.ball x₀ R₀) u f)
    (p : ℝ≥0∞) (hp : 2 ≤ p)
    (htail : tailTimeNorm p (Ioo a b) s (R₀ / 2) x₀ u < ∞) :
    ∀ (y₀ : Space d) (r : ℝ), 0 < r →
      tailTimeNorm 2 (Ioo a b) s r y₀ u < ∞ := by
  intro y₀ r hr
  obtain ⟨hfinite, hreal⟩ := publicWeak_physical_ordinaryTail_memLp_two
    hd hs0 a b x₀ R₀ hR₀ K u f hu p hp htail y₀ r hr
  rw [← tailTimeNorm_toReal_eq_of_ae_ne_top 2 (Ioo a b) s r y₀ u
    (hfinite.mono fun _ ht => ht.ne)]
  exact hreal.eLpNorm_lt_top

end MathLeanDirichletHeatKernelBounds.Internal.Interior
