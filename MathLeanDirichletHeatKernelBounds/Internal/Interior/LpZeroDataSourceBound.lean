/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.ZeroDataSourceBound
public import MathLeanDirichletHeatKernelBounds.Internal.Interior.LpSourceEnvelope

/-! Quantitative zero-data bounds using the actual mixed source norm. -/

@[expose] public section
noncomputable section
namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open MeasureTheory Set Filter
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ENNReal

/-- An actual zero-data solution with its genuine continuous trace is bounded
by the temporal Lᵖ norm of the spatial essential supremum of its actual source.
The interval factor is explicit and the fractional-order range is unrestricted. -/
theorem publicWeak_zeroData_mixedLp_source_bound {d : ℕ} (hd : 0 < d)
    {s a b : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hab : a < b)
    (D : Set (Space d)) (hD : IsOpen D) (hbD : Bornology.IsBounded D)
    (lambda Lambda : ℝ) (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda)
    (K : Kernel d) (hK : IsEllipticKernel s lambda Lambda K)
    (u f : SpaceTime d → ℝ) (hu : IsWeakSolution s K (Ioo a b) D u f)
    (hzero : u =ᵐ[volume.restrict (Ioo a b ×ˢ Dᶜ)] 0)
    (h : ℝ → Lp ℝ 2 (volume.restrict D))
    (hcont : ContinuousOn h (Icc a b))
    (htrace : ∀ᵐ t ∂volume.restrict (Ioo a b),
      (h t : Space d → ℝ) =ᵐ[volume.restrict D] (fun x => u (t, x)))
    (hinitial : h a = 0)
    (p : ℝ≥0∞) (hp : 2 ≤ p)
    (hfNorm : mixedLpNorm p ∞ (Ioo a b) D f < ∞) :
    eLpNorm u ∞ (volume.restrict (Ioo a b ×ˢ (univ : Set (Space d)))) ≤
      ENNReal.ofReal ((b - a) ^ (1 - invExponent p) *
        (mixedLpNorm p ∞ (Ioo a b) D f).toReal) := by
  obtain ⟨g, _, hg0, _, hg2, hfg, hgint⟩ :=
    mixedLpNorm_source_envelope hab p hp D f hu.2.2.2.2.1 hfNorm
  have hbound := Variational.publicWeak_zeroData_source_bound hd hs0 hs1 hab
    D hD hbD lambda Lambda hlambda hLambda K hK u f hu hzero h hcont htrace
    hinitial g hg2 (Eventually.of_forall hg0) hfg
  exact hbound.2.2.trans (ENNReal.ofReal_le_ofReal hgint)

end MathLeanDirichletHeatKernelBounds.Internal.Interior
