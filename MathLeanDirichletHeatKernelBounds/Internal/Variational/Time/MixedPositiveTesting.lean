/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.MixedPotentialTesting
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.ConvexChainL2


/-! Positive-part testing for an arbitrary strict mixed-source tensor path.

The solved approximation family and represented source functionals are
constructed from the actual tensor equation. The positive-part test is
transported through the full parabolic energy intersection, then the
approximating potential identity is passed to the limit. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set Filter
open MathLeanDirichletHeatKernelBounds.Internal
open scoped Topology ENNReal InnerProductSpace Interval

/-- Test an arbitrary strict mixed-source tensor path by its actual positive
part on every ordered closed subinterval. The continuous trace and represented
energy lift are constructed from the equation; no L²-dual derivative of the
original path is assumed. -/
theorem mixed_positivePart_test_on_subinterval
    {d : ℕ} {s : ℝ} (hs : 0 < s ∧ s < 1) (hd : 2 * s < (d : ℝ))
    (q r : ℝ≥0∞) (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hgap : 2 * s * invExponent q + (d : ℝ) * invExponent r < 2 * s)
    (a b : ℝ) (hab : a < b) (D : Set (Space d))
    (hD : MeasurableSet D) (hbD : Bornology.IsBounded D) :
    letI : NormedAddCommGroup (HsZero d s D) := inferInstance
    letI : InnerProductSpace ℝ (HsZero d s D) := inferInstance
    ∀ (T : HilbertTriple (HsZero d s D) (Lp ℝ 2 (volume.restrict D)))
      (A : MeasurableEnergyForm T) (_hT : T.inclusion = HsZero.toL2DomainCLM s D)
      (f : SpaceTime d → ℝ)
      (_hf : AEStronglyMeasurable f (volume.restrict (Ioo a b ×ˢ D)))
      (_hN : mixedLpNorm q r (Ioo a b) D f < ∞)
      (F₀ : Lp (HsZero d s D →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b)))
      (k : ℝ → Lp ℝ 2 (volume.restrict D))
      (_hk : Integrable k (volume.restrict (Ioo a b)))
      (u : Lp (HsZero d s D) 2 (volume.restrict (Ioo a b))),
    (∀ (η : ℝ → ℝ) (_hη : ContDiff ℝ (↑(⊤ : ℕ∞)) η)
      (_hc : HasCompactSupport η), tsupport η ⊆ Ioo a b → ∀ v : HsZero d s D,
      -(∫ t in Ioo a b,
          deriv η t * T.pivot (T.inclusion ((u : ℝ → HsZero d s D) t)) v) +
        (∫ t in Ioo a b,
          η t * A.formOperator t ((u : ℝ → HsZero d s D) t) v) =
        (∫ t in Ioo a b, η t * F₀ t v) +
          (∫ t in Ioo a b, η t * T.pivot (k t) v) +
          (∫ t in Ioo a b, η t * ∫ x in D, f (t, x) * energyTestRep v x)) →
    ∃ (h : ℝ → Lp ℝ 2 (volume.restrict D))
      (U : ParabolicEnergy d s D (Ioo a b)) (φ : SpaceTime d → ℝ),
      U.val.1 = u ∧ ParabolicEnergy.Represents U φ ∧
      ContinuousOn h (Icc a b) ∧
      h =ᵐ[volume.restrict (Ioo a b)]
        (fun t => T.inclusion ((u : ℝ → HsZero d s D) t)) ∧
      Integrable (fun z => f z * positivePart (φ z))
        (volume.restrict (Ioo a b ×ˢ D)) ∧
      ∀ c e : ℝ, c ∈ Icc a b → e ∈ Icc a b → c ≤ e →
        IntegrableOn
          (fun t => F₀ t (HsZero.positivePart s D ((u : ℝ → HsZero d s D) t)))
          (Ioo c e) volume ∧
        IntegrableOn
          (fun t => A.formOperator t ((u : ℝ → HsZero d s D) t)
            (HsZero.positivePart s D ((u : ℝ → HsZero d s D) t)))
          (Ioo c e) volume ∧
        IntegrableOn (fun t => ⟪k t, positivePartL2 (h t)⟫_ℝ) (Ioo c e) volume ∧
        Integrable (fun z => f z * positivePart (φ z))
          (volume.restrict (Ioo c e ×ˢ D)) ∧
        (1 / 2 : ℝ) * ‖positivePartL2 (h e)‖ ^ 2 -
            (1 / 2 : ℝ) * ‖positivePartL2 (h c)‖ ^ 2 +
          (∫ t in c..e, A.formOperator t ((u : ℝ → HsZero d s D) t)
            (HsZero.positivePart s D ((u : ℝ → HsZero d s D) t))) =
          (∫ t in c..e,
            F₀ t (HsZero.positivePart s D ((u : ℝ → HsZero d s D) t))) +
            (∫ t in c..e, ⟪k t, positivePartL2 (h t)⟫_ℝ) +
            ∫ z in Ioo c e ×ˢ D, f z * positivePart (φ z) := by
  let : NormedAddCommGroup (HsZero d s D) := inferInstance
  let : InnerProductSpace ℝ (HsZero d s D) := inferInstance
  intro T A hT f hf hN F₀ k hk u hEq
  exact mixed_potential_test_on_subinterval hs hd q r hq hr hgap
    a b hab D hD hbD positivePart positivePart_lipschitz
    (by simp only [positivePart, max_self]) positivePartPotential
    contDiff_positivePartPotential.continuous hasFDerivAt_positivePartPotential
    T A hT f hf hN F₀ k hk u hEq

end MathLeanDirichletHeatKernelBounds.Internal.Variational

end
