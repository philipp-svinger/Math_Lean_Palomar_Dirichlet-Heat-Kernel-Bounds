/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Evolution.ExtendedForcing
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.Trace

/-! Homogeneous energy paths correct actual mixed variational solutions. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set
open scoped ContDiff InnerProductSpace Interval

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Add a homogeneous energy-derivative path to an actual mixed derivative.
The negated path has zero Hilbert forcing, so the public subtraction rule
preserves the original integrability hypothesis. -/
private theorem homogeneousCorrection_mixed_add
    (T : HilbertTriple V H) (A : MeasurableEnergyForm T) (a b : ℝ)
    (w z : Lp V 2 (volume.restrict (Ioo a b)))
    (g : Lp (V →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b)))
    (k : ℝ → H) (hk : Integrable k (volume.restrict (Ioo a b)))
    (hw : HasMixedEnergyTimeDerivative T a b w g k)
    (hz : HasEnergyTimeDerivative T (Ioo a b) z
      (-A.timeAction (volume.restrict (Ioo a b)) z)) :
    HasMixedEnergyTimeDerivative T a b (w + z)
      (g - A.timeAction (volume.restrict (Ioo a b)) z) k := by
  let μ : Measure ℝ := volume.restrict (Ioo a b)
  have hneg : HasEnergyTimeDerivative T (Ioo a b) (-z) (A.timeAction μ z) := by
    simpa only [neg_one_smul, neg_neg] using
      (HasEnergyTimeDerivative.smul T (Ioo a b) hz (-1 : ℝ))
  have hnegMixed : HasMixedEnergyTimeDerivative T a b (-z)
      (A.timeAction μ z) (0 : ℝ → H) := by
    intro η hη hηc hηI v
    simpa only [Pi.zero_apply, ← T.pivotCLM_apply, map_zero, add_zero]
      using hneg η hη hηc hηI v
  simpa only [sub_neg_eq_add, sub_zero] using
    (HasMixedEnergyTimeDerivative.sub T a b w (-z) g (A.timeAction μ z)
      k (0 : ℝ → H) hk (integrable_zero _ _ _) hw hnegMixed)

/-- Correct an actual mixed solution by a homogeneous energy path. The trace
of the added path is constructed from its weak derivative; the corrected
initial datum, actual solution predicate, and endpoint identity on every
ordered closed subinterval are returned together. -/
theorem IsParabolicSolutionL1H.exists_homogeneous_correction
    {T : HilbertTriple V H} {A : MeasurableEnergyForm T} {a b : ℝ}
    {F : Lp (V →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b))}
    {k : ℝ → H} {h₀ : H}
    {w : Lp V 2 (volume.restrict (Ioo a b))}
    {g : Lp (V →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b))} {h : ℝ → H}
    (hab : a < b)
    (hs : IsParabolicSolutionL1H T A a b F k h₀ w g h)
    (z : Lp V 2 (volume.restrict (Ioo a b)))
    (hz : HasEnergyTimeDerivative T (Ioo a b) z
      (-A.timeAction (volume.restrict (Ioo a b)) z)) :
    ∃ zH : ℝ → H,
      ContinuousOn zH (Icc a b) ∧
      zH =ᵐ[volume.restrict (Ioo a b)] (fun t => T.inclusion (z t)) ∧
      IsParabolicSolutionL1H T A a b F k (h₀ + zH a) (w + z)
        (g - A.timeAction (volume.restrict (Ioo a b)) z)
        (fun t => h t + zH t) ∧
      ∀ r t : ℝ, r ∈ Icc a b → t ∈ Icc a b → r ≤ t →
        (∫ s in r..t,
          ((g - A.timeAction (volume.restrict (Ioo a b)) z) s ((w + z) s) +
            ⟪k s, h s + zH s⟫_ℝ)) =
          (1 / 2 : ℝ) * ‖h t + zH t‖ ^ 2 -
            (1 / 2 : ℝ) * ‖h r + zH r‖ ^ 2 := by
  let μ : Measure ℝ := volume.restrict (Ioo a b)
  obtain ⟨zH, hzHcont, hzHae⟩ :=
    energy_timeTrace_ae T a b hab z (-A.timeAction μ z) hz
  have hderiv := homogeneousCorrection_mixed_add T A a b w z g k
    hs.1 hs.2.1 hz
  have hcorrect : IsParabolicSolutionL1H T A a b F k (h₀ + zH a) (w + z)
      (g - A.timeAction μ z) (fun t => h t + zH t) := by
    refine ⟨hs.1, hderiv, ?_, hs.2.2.2.1.add hzHcont, ?_, ?_⟩
    · calc
        (g - A.timeAction μ z) + A.timeAction μ (w + z) =
            g + A.timeAction μ w := by
              rw [map_add]
              abel
        _ = F := hs.2.2.1
    · filter_upwards [hs.2.2.2.2.1, hzHae, Lp.coeFn_add w z]
        with t hcompat hzcompat hwz
      have hwz' : (w + z) t = w t + z t := by
        simpa only [Pi.add_apply] using hwz
      rw [hwz', map_add, hcompat, hzcompat]
    · exact congrArg (fun x : H => x + zH a) hs.2.2.2.2.2
  refine ⟨zH, hzHcont, hzHae, hcorrect, ?_⟩
  intro r t hr ht hrt
  exact hcorrect.energy_identity hab r t hr ht hrt

end MathLeanDirichletHeatKernelBounds.Internal.Variational
