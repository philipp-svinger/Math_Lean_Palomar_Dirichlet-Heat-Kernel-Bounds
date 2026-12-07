/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.PivotMollification
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.PositivePartPotential

/-! The actual positive-part potential of a regularized interior pivot path. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set Function
open scoped ContDiff InnerProductSpace

/-- Testing the regularized tensor equation by a vector representing the
positive part gives the derivative of the actual positive-part potential.
Only this positive part must lie in the energy space; the original path is
merely an interior Hilbert path. -/
theorem pivotTensor_positivePart_timeMollify_hasDerivAt
    {V E X : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace X]
    (μ : Measure X) (T : HilbertTriple V (Lp ℝ 2 μ)) (Q : V →L[ℝ] E)
    (I : Set ℝ) (hI : MeasurableSet I)
    (U : Lp (Lp ℝ 2 μ) 2 (volume.restrict I))
    (F : EnergyIntersection Q I →L[ℝ] ℝ)
    (heq : ∀ (η : ℝ → ℝ) (hη : ContDiff ℝ ∞ η)
      (hc : HasCompactSupport η), tsupport η ⊆ I → ∀ v : V,
      -(∫ τ in I, deriv η τ * T.pivot (U τ) v) =
        F (EnergyIntersection.smoothTensor Q I η hη.continuous hc v))
    (ε : ℝ) (hε : 0 < ε) (t : ℝ)
    (ht : ∀ z : ℝ, ‖z‖ ≤ ε → t - z ∈ I)
    (v : V)
    (hv : T.inclusion v = positivePartL2
      (timeMollify ε hε (I.indicator (U : ℝ → Lp ℝ 2 μ)) t)) :
    let η := fun τ : ℝ => timeMollifier ε hε (t - τ)
    ∃ (hη : ContDiff ℝ ∞ η) (hc : HasCompactSupport η),
      tsupport η ⊆ I ∧
      HasDerivAt (fun r => positivePartPotential
        (timeMollify ε hε (I.indicator (U : ℝ → Lp ℝ 2 μ)) r))
        (F (EnergyIntersection.smoothTensor Q I η hη.continuous hc v)) t := by
  obtain ⟨hη, hc, hsupp, hder, hpair⟩ :=
    pivotTensor_timeMollify_identity T Q I hI U F heq ε hε t ht
  refine ⟨hη, hc, hsupp, ?_⟩
  have hp := hasDerivAt_positivePartPotential hder
  have he := hpair v
  rw [HilbertTriple.pivot_apply, hv, real_inner_comm] at he
  exact he ▸ hp

end MathLeanDirichletHeatKernelBounds.Internal.Variational
