/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.MixedNorms

/-! Mixed Hölder pairing with the actual indicator of the active set retained. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open MeasureTheory Set
open scoped ENNReal

/-- Triple mixed Hölder controls forcing on an active set by its indicator norm.
The exponent relations and finite norms are numerical and analytic input data;
no equation or local boundedness conclusion is assumed. -/
theorem mixed_holder_active_set {d : ℕ}
    (q r q' r' Q P U V : ℝ≥0∞)
    [ENNReal.HolderConjugate q q'] [ENNReal.HolderConjugate r r']
    [ENNReal.HolderTriple Q U q'] [ENNReal.HolderTriple P V r']
    (I : Set ℝ) (D : Set (Space d)) (S : Set (SpaceTime d))
    (hS : MeasurableSet S) (f v : SpaceTime d → ℝ)
    (hf : Measurable f) (hv : Measurable v)
    (hfN : mixedLpNorm q r I D f < ∞)
    (hvN : mixedLpNorm Q P I D v < ∞)
    (hSN : mixedLpNorm U V I D (S.indicator (fun _ => (1 : ℝ))) < ∞) :
    (∫⁻ z in I ×ˢ D, ‖f z * S.indicator v z‖ₑ) ≤
      mixedLpNorm q r I D f *
        (mixedLpNorm U V I D (S.indicator (fun _ => (1 : ℝ))) *
          mixedLpNorm Q P I D v) := by
  classical
  let χ : SpaceTime d → ℝ := S.indicator (fun _ => 1)
  have hχ : Measurable χ := measurable_const.indicator hS
  have hprod : (fun z => v z * χ z) = S.indicator v := by
    funext z
    by_cases hz : z ∈ S <;> simp [χ, hz]
  have hnorm := mixedLpNorm_mul_le Q U q' P V r'
    (ENNReal.HolderConjugate.one_le q' q)
    (ENNReal.HolderConjugate.one_le r' r)
    I D v χ hv hχ hvN hSN
  rw [hprod] at hnorm
  have hfinite : mixedLpNorm q' r' I D (S.indicator v) < ∞ :=
    hnorm.trans_lt (ENNReal.mul_lt_top hvN hSN)
  calc
    _ ≤ mixedLpNorm q r I D f * mixedLpNorm q' r' I D (S.indicator v) :=
      mixedLpNorm_holder q q' r r' I D f (S.indicator v)
        hf (hv.indicator hS) hfN hfinite
    _ ≤ mixedLpNorm q r I D f *
        (mixedLpNorm Q P I D v * mixedLpNorm U V I D χ) :=
      mul_le_mul_right hnorm _
    _ = _ := by rw [mul_comm (mixedLpNorm Q P I D v) (mixedLpNorm U V I D χ)]

end MathLeanDirichletHeatKernelBounds.Internal.Interior
