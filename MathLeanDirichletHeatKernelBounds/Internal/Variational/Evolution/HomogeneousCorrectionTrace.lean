/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Evolution.HomogeneousCorrection

/-! A fixed homogeneous trace corrects an entire family of actual solutions. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Add a homogeneous path with a supplied continuous compatible trace.
This preserves one common trace when correcting an approximation family. The
weak homogeneous derivative remains a genuine input to this internal lemma. -/
theorem IsParabolicSolutionL1H.homogeneous_correction_with_trace
    {T : HilbertTriple V H} {A : MeasurableEnergyForm T} {a b : ℝ}
    {F : Lp (V →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b))}
    {k : ℝ → H} {h₀ : H}
    {w : Lp V 2 (volume.restrict (Ioo a b))}
    {g : Lp (V →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b))} {h : ℝ → H}
    (hab : a < b) (hs : IsParabolicSolutionL1H T A a b F k h₀ w g h)
    (z : Lp V 2 (volume.restrict (Ioo a b)))
    (hz : HasEnergyTimeDerivative T (Ioo a b) z
      (-A.timeAction (volume.restrict (Ioo a b)) z))
    (zH : ℝ → H) (hc : ContinuousOn zH (Icc a b))
    (hae : zH =ᵐ[volume.restrict (Ioo a b)] (fun t => T.inclusion (z t))) :
    IsParabolicSolutionL1H T A a b F k (h₀ + zH a) (w + z)
      (g - A.timeAction (volume.restrict (Ioo a b)) z)
      (fun t => h t + zH t) := by
  have hex := hs.exists_homogeneous_correction hab z hz
  have hcorrect := (Classical.choose_spec hex).2.2.1
  refine ⟨hs.1, hcorrect.2.1, hcorrect.2.2.1, hs.2.2.2.1.add hc, ?_, ?_⟩
  · filter_upwards [hs.2.2.2.2.1, hae, Lp.coeFn_add w z] with t ht hz htadd
    have hsum : (w + z) t = w t + z t := htadd
    exact (congrArg₂ (fun x y : H => x + y) ht hz).trans
      ((T.inclusion.map_add (w t) (z t)).symm.trans
        (congrArg T.inclusion hsum.symm))
  · exact congrArg (fun x : H => x + zH a) hs.2.2.2.2.2

end MathLeanDirichletHeatKernelBounds.Internal.Variational
