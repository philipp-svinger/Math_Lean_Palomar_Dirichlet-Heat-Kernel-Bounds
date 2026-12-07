/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.LocalizedHomogeneousDerivative
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The original weak derivative on the radius used by the reciprocal test. -/

public section
noncomputable section
namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ENNReal InnerProductSpace

/-- Normalize the actual localized derivative to `B(x₀,2r)` without rewriting
its dependent Sobolev tuple. The outer original weak domain is `B(x₀,16r/7)`. -/
theorem publicWeak_reciprocal_localization
    {d : ℕ} (hd : 0 < d) {s lambda Lambda : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) {a b : ℝ} (hab : a < b)
    (x₀ : Space d) {r : ℝ} (hr : 0 < r) {K : Kernel d}
    (hK : IsEllipticKernel s lambda Lambda K)
    (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda)
    {u : SpaceTime d → ℝ}
    (hu : IsWeakSolution s K (Ioo a b) (Metric.ball x₀ (16 * r / 7)) u 0)
    (p : ℝ≥0∞) (hp : 2 ≤ p)
    (htail : tailTimeNorm p (Ioo a b) s (8 * r / 7) x₀ u < ∞) :
    let I : Set ℝ := Ioo a b
    let D : Set (Space d) := Metric.ball x₀ (2 * r)
    letI : NormedAddCommGroup (HsZero d s D) := inferInstance
    letI : InnerProductSpace ℝ (HsZero d s D) := inferInstance
    let T : HilbertTriple (HsZero d s D) (Lp ℝ 2 (volume.restrict D)) :=
      energyTriple hd s hs0 hs1 D Metric.isOpen_ball
    ∃ (W : Lp (HsZero d s D) 2 (volume.restrict I))
      (g : Lp (HsZero d s D →L[ℝ] ℝ) 2 (volume.restrict I)),
      (∀ᵐ t ∂volume.restrict I,
        (Hs.toL2 s ((W : ℝ → HsZero d s D) t : Hs d s) : Space d → ℝ)
          =ᵐ[volume] (fun x => ballCutoff x₀ (16 * r / 7) (by positivity) x * u (t, x))) ∧
      HasEnergyTimeDerivative T I W g ∧
      (∀ᵐ t ∂volume.restrict I, ∀ v : HsZero d s D,
        g t v + energyForm K t (fun x => u (t, x))
          (fun x => ballCutoff x₀ (16 * r / 7) (by positivity) x * energyTestRep v x) = 0) ∧
      (∀ᵐ t ∂volume.restrict I, ∀ v : HsZero d s D,
        Integrable (energyIntegrand K t (fun x => u (t, x))
          (fun x => ballCutoff x₀ (16 * r / 7) (by positivity) x * energyTestRep v x)) volume) := by
  let I : Set ℝ := Ioo a b
  have hR : 0 < 16 * r / 7 := by positivity
  have hhalf : (16 * r / 7) / 2 = 8 * r / 7 := by ring
  have hgeometry : 7 * (16 * r / 7) / 8 = 2 * r := by ring
  have htail' : tailTimeNorm p I s ((16 * r / 7) / 2) x₀ u < ∞ := by
    simpa only [hhalf, I] using htail
  let P (D : Set (Space d)) : Prop := ∀ hD : IsOpen D,
    letI : NormedAddCommGroup (HsZero d s D) := inferInstance
    letI : InnerProductSpace ℝ (HsZero d s D) := inferInstance
    let T : HilbertTriple (HsZero d s D) (Lp ℝ 2 (volume.restrict D)) :=
      energyTriple hd s hs0 hs1 D hD
    ∃ (W : Lp (HsZero d s D) 2 (volume.restrict I))
      (g : Lp (HsZero d s D →L[ℝ] ℝ) 2 (volume.restrict I)),
      (∀ᵐ t ∂volume.restrict I,
        (Hs.toL2 s ((W : ℝ → HsZero d s D) t : Hs d s) : Space d → ℝ)
          =ᵐ[volume] (fun x => ballCutoff x₀ (16 * r / 7) hR x * u (t, x))) ∧
      HasEnergyTimeDerivative T I W g ∧
      (∀ᵐ t ∂volume.restrict I, ∀ v : HsZero d s D,
        g t v + energyForm K t (fun x => u (t, x))
          (fun x => ballCutoff x₀ (16 * r / 7) hR x * energyTestRep v x) = 0) ∧
      (∀ᵐ t ∂volume.restrict I, ∀ v : HsZero d s D,
        Integrable (energyIntegrand K t (fun x => u (t, x))
          (fun x => ballCutoff x₀ (16 * r / 7) hR x * energyTestRep v x)) volume)
  have hdata := publicWeak_ballCutoff_homogeneous_energyTimeDerivative hd hs0 hs1
    hab x₀ hR hK hlambda hLambda hu p hp htail'
  have hsource : P (Metric.ball x₀ (7 * (16 * r / 7) / 8)) := by
    intro hD
    exact hdata
  have hball : P (Metric.ball x₀ (2 * r)) :=
    Eq.mp (congrArg P (congrArg (Metric.ball x₀) hgeometry)) hsource
  exact hball Metric.isOpen_ball

end MathLeanDirichletHeatKernelBounds.Internal.Variational
