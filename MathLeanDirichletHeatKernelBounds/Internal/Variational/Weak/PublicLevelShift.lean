/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.PublicConstant
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.PublicSourceSubtraction

/-! Constant shifts of the literal public weak-solution predicate. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open Set

/-- Subtracting any constant preserves the literal public weak-solution
predicate and leaves its physical source unchanged. -/
theorem publicWeak_sub_const {d : ℕ} (hd : 0 < d)
    {s a b : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hab : a < b)
    {D : Set (Space d)} {K : Kernel d} {u f : SpaceTime d → ℝ}
    (hu : IsWeakSolution s K (Ioo a b) D u f) (k : ℝ) :
    IsWeakSolution s K (Ioo a b) D (fun z => u z - k) f := by
  have hconstant := boundedConstant_isWeakSolution hd hs0 hs1 hab D
    hu.2.1 hu.2.2.1 k K
  have hsub := publicWeakSolution_sub_sources hu hconstant
  simpa only [sub_zero] using hsub

end MathLeanDirichletHeatKernelBounds.Internal.Variational
