/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Interior.ActiveSetMeasure
import MathLeanDirichletHeatKernelBounds.Internal.Interior.ActiveSetHolder

/-! Active-set mixed Hölder with cylinder-local a.e. measurable data. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open MeasureTheory Set
open scoped ENNReal

/-- Mixed Hölder on a cylinder for a.e. strongly measurable data, with the
active-set indicator norm retained and its finiteness supplied by finite volume. -/
theorem mixed_holder_active_set_ae {d : ℕ}
    (q r q' r' Q P U V : ℝ≥0∞)
    [ENNReal.HolderConjugate q q'] [ENNReal.HolderConjugate r r']
    [ENNReal.HolderTriple Q U q'] [ENNReal.HolderTriple P V r']
    (I : Set ℝ) (D : Set (Space d))
    (hI : volume I < ∞) (hD : volume D < ∞)
    (hUtop : U ≠ ∞) (hVtop : V ≠ ∞)
    (S : Set (SpaceTime d)) (hS : MeasurableSet S)
    (f v : SpaceTime d → ℝ)
    (hf : AEStronglyMeasurable f
      ((volume : Measure (SpaceTime d)).restrict (I ×ˢ D)))
    (hv : AEStronglyMeasurable v
      ((volume : Measure (SpaceTime d)).restrict (I ×ˢ D)))
    (hfN : mixedLpNorm q r I D f < ∞)
    (hvN : mixedLpNorm Q P I D v < ∞) :
    (∫⁻ z in I ×ˢ D, ‖f z * S.indicator v z‖ₑ) ≤
      mixedLpNorm q r I D f *
        (mixedLpNorm U V I D (S.indicator (fun _ => (1 : ℝ))) *
          mixedLpNorm Q P I D v) := by
  classical
  let fm : SpaceTime d → ℝ := hf.mk f
  let vm : SpaceTime d → ℝ := hv.mk v
  have hfm : Measurable fm := by
    change Measurable (hf.mk f)
    exact hf.measurable_mk
  have hvm : Measurable vm := by
    change Measurable (hv.mk v)
    exact hv.measurable_mk
  have hfnorm : mixedLpNorm q r I D f = mixedLpNorm q r I D fm :=
    mixedLpNorm_congr_ae q r I D hf.ae_eq_mk
  have hvnorm : mixedLpNorm Q P I D v = mixedLpNorm Q P I D vm :=
    mixedLpNorm_congr_ae Q P I D hv.ae_eq_mk
  have hfmN : mixedLpNorm q r I D fm < ∞ := by
    rw [← hfnorm]
    exact hfN
  have hvmN : mixedLpNorm Q P I D vm < ∞ := by
    rw [← hvnorm]
    exact hvN
  have hq'one : 1 ≤ q' := ENNReal.HolderConjugate.one_le q' q
  have hr'one : 1 ≤ r' := ENNReal.HolderConjugate.one_le r' r
  have hUone : 1 ≤ U :=
    hq'one.trans (ENNReal.HolderTriple.le U Q q')
  have hVone : 1 ≤ V :=
    hr'one.trans (ENNReal.HolderTriple.le V P r')
  have hU0 : U ≠ 0 := ne_of_gt (zero_lt_one.trans_le hUone)
  have hV0 : V ≠ 0 := ne_of_gt (zero_lt_one.trans_le hVone)
  have hχN :
      mixedLpNorm U V I D (S.indicator (fun _ => (1 : ℝ))) < ∞ :=
    (mixedLpNorm_indicator_const_one_bound U V hU0 hUtop hV0 hVtop
      I D hI hD S hS).2
  have hbound := mixed_holder_active_set q r q' r' Q P U V
    I D S hS fm vm hfm hvm hfmN hvmN hχN
  have hInt :
      (fun z : SpaceTime d => ‖f z * S.indicator v z‖ₑ) =ᵐ[
        (volume : Measure (SpaceTime d)).restrict (I ×ˢ D)]
      (fun z => ‖fm z * S.indicator vm z‖ₑ) := by
    filter_upwards [hf.ae_eq_mk, hv.ae_eq_mk] with z hfz hvz
    by_cases hz : z ∈ S <;> simp [hz, hfz, hvz, fm, vm]
  calc
    (∫⁻ z in I ×ˢ D, ‖f z * S.indicator v z‖ₑ) =
        ∫⁻ z in I ×ˢ D, ‖fm z * S.indicator vm z‖ₑ :=
      lintegral_congr_ae hInt
    _ ≤ mixedLpNorm q r I D fm *
        (mixedLpNorm U V I D (S.indicator (fun _ => (1 : ℝ))) *
          mixedLpNorm Q P I D vm) := hbound
    _ = _ := by rw [← hfnorm, ← hvnorm]

end MathLeanDirichletHeatKernelBounds.Internal.Interior
