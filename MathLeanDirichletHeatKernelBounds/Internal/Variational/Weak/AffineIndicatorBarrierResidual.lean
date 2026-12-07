/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.AffineElliptic
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.OrderedEllipticApplications
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.ExteriorBallOperator

import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.VectorProductRule
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.ExteriorIndicatorSource

/-! The literal affine-in-time barrier built from the actual exterior-indicator
elliptic solution. Its physical residual is nonpositive under the geometric
kernel-mass bound. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ENNReal

private def affineIndicatorLinearPath (a b κ : ℝ) : FiniteIntervalC1ScalarPath a b :=
  { value := fun t => κ * (t - a)
    derivative := fun _ => κ
    derivative_hasDerivAt := by
      intro t ht
      have ht : HasDerivAt (fun y : ℝ => y - a) 1 t := by
        simpa only [id_eq] using (hasDerivAt_id t).sub_const a
      convert! ht.const_mul κ using 1; simp only [mul_one]
    derivative_continuousOn := continuousOn_const }

private def affineIndicatorHalfPath (a b : ℝ) : FiniteIntervalC1ScalarPath a b :=
  { value := fun _ => (1 / 2 : ℝ)
    derivative := fun _ => 0
    derivative_hasDerivAt := by
      intro t ht
      exact hasDerivAt_const t (1 / 2 : ℝ)
    derivative_continuousOn := continuousOn_const }

/-- The actual elliptic exterior-indicator solution and indicator lift with
the literal coefficients `κ (t-a)` and `1/2` form a weak solution. The source
is the constructed kernel residual, not an assumed equation for an arbitrary
spatial function. -/
theorem elliptic_exterior_indicator_affine_barrier_isWeakSolution
    {d : ℕ} (hd : 0 < d) {s «λ» Λ a b : ℝ}
    (hs : 0 < s) (hs1 : s < 1) (hab : a < b)
    (D B : Set (Space d)) (hD : IsOpen D) (hB : MeasurableSet B)
    (hbD : Bornology.IsBounded D) (hbB : Bornology.IsBounded B)
    (δ : ℝ) (hδ : 0 < δ)
    (hsep : ∀ x ∈ D, ∀ y ∈ B, δ ≤ ‖x - y‖)
    (K0 : Space d → Space d → ℝ≥0∞)
    (hK : IsEllipticKernel s «λ» Λ (fun _ => K0))
    (hlambda : 0 < «λ») (hΛ : «λ» ≤ Λ) (κ : ℝ) :
    let g := separatedIndicator_interactionLift hd ⟨hs, hs1⟩ D B
      hD.measurableSet hB hbD hbB δ hδ hsep
    let ψ := elliptic_exterior_solution hd hs hs1 D hD hbD hK hlambda hΛ 0
      (0 : HsZero d s D →L[ℝ] ℝ) g
    IsWeakSolution s (fun _ => K0) (Ioo a b) D
      (fun z => κ * (z.1 - a) * ψ z.2 +
        (1 / 2 : ℝ) * B.indicator (fun _ => (1 : ℝ)) z.2)
      (fun z => κ * ψ z.2 + (1 / 2 : ℝ) *
        (-(∫ y in B, (K0 z.2 y).toReal))) := by
  simpa only [affineIndicatorLinearPath, affineIndicatorHalfPath,
    zero_mul, add_zero] using
    (elliptic_exterior_indicator_affine_isWeakSolution hd hs hs1 hab D B hD hB
      hbD hbB δ hδ hsep K0 hK hlambda hΛ
      (affineIndicatorLinearPath a b κ) (affineIndicatorHalfPath a b))

/-- The actual barrier residual is nonpositive on the interior cylinder when
`κ` is nonnegative and at most half the geometry-derived exterior-indicator
mass. The mass uses the actual set `B`, and `ψ≤1` is obtained from the actual
elliptic exterior construction. -/
theorem elliptic_exterior_indicator_affine_barrier_residual_nonpos
    {d : ℕ} (hd : 0 < d) {s «λ» Λ a b δ R : ℝ}
    (hs : 0 < s) (hs1 : s < 1)
    (D B : Set (Space d)) (hD : IsOpen D) (hB : MeasurableSet B)
    (hbD : Bornology.IsBounded D) (hbB : Bornology.IsBounded B)
    (hBpos : 0 < volume B) (hδ : 0 < δ)
    (hsep : ∀ x ∈ D, ∀ y ∈ B, δ ≤ ‖x - y‖)
    (hR : 0 < R)
    (hupper : ∀ x ∈ D, ∀ y ∈ B, ‖x - y‖ ≤ R)
    (K0 : Space d → Space d → ℝ≥0∞)
    (hK : IsEllipticKernel s «λ» Λ (fun _ => K0))
    (hlambda : 0 < «λ») (hΛ : «λ» ≤ Λ) (κ : ℝ) (hκ : 0 ≤ κ)
    (hκmass : κ ≤ exteriorIndicatorMass s «λ» R B / 2) :
    let g := separatedIndicator_interactionLift hd ⟨hs, hs1⟩ D B
      hD.measurableSet hB hbD hbB δ hδ hsep
    let ψ := elliptic_exterior_solution hd hs hs1 D hD hbD hK hlambda hΛ 0
      (0 : HsZero d s D →L[ℝ] ℝ) g
    (fun z : SpaceTime d => κ * ψ z.2 + (1 / 2 : ℝ) *
      (-(∫ y in B, (K0 z.2 y).toReal))) ≤ᵐ[volume.restrict (Ioo a b ×ˢ D)] 0 := by
  let g := separatedIndicator_interactionLift hd ⟨hs, hs1⟩ D B
    hD.measurableSet hB hbD hbB δ hδ hsep
  let ψ := elliptic_exterior_solution hd hs hs1 D hD hbD hK hlambda hΛ 0
    (0 : HsZero d s D →L[ℝ] ℝ) g
  let source : Space d → ℝ := fun x => -(∫ y in B, (K0 x y).toReal)
  let residual : Space d → ℝ := fun x => κ * ψ x + (1 / 2 : ℝ) * source x
  have hψbounds := elliptic_exterior_indicator_zero_one_bound hd hs hs1 D B
    hD hB hbD hbB δ hδ hsep hK hlambda hΛ 0
  have hψle : ψ ≤ᵐ[volume] (fun _ : Space d => (1 : ℝ)) := by
    simpa only [ψ, g, Filter.EventuallyLE, Pi.one_apply] using hψbounds.2
  have hψleD : ψ ≤ᵐ[volume.restrict D] (fun _ : Space d => (1 : ℝ)) :=
    ae_restrict_of_ae hψle
  obtain ⟨m, _, hmass, hnegative⟩ :=
    exteriorIndicator_operator_negative hd ⟨hs, hs1⟩ hlambda D B hD.measurableSet
      hB hbD hbB hBpos δ hδ hsep R hR hupper
  have hsource_le_m : ∀ x ∈ D, source x ≤ -m := by
    intro x hx
    have hpoint := (hnegative Λ (fun _ => K0) hK hΛ 0).1 x hx
    change -(∫ y in B, (K0 x y).toReal) ≤ -m
    calc
      -(∫ y in B, (K0 x y).toReal) =
          ∫ y, (B.indicator (fun _ => (1 : ℝ)) x -
            B.indicator (fun _ => (1 : ℝ)) y) * (K0 x y).toReal := hpoint.2.1.symm
      _ ≤ -m := hpoint.2.2
  have hsource_le : ∀ x ∈ D,
      source x ≤ -exteriorIndicatorMass s «λ» R B := by
    intro x hx
    simpa only [hmass] using hsource_le_m x hx
  have hresidual_nonpos : residual ≤ᵐ[volume.restrict D] 0 := by
    filter_upwards [hψleD, ae_restrict_mem hD.measurableSet] with x hψ hx
    have hfirst : κ * ψ x ≤ κ := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hψ hκ
    have hsecond : (1 / 2 : ℝ) * source x ≤ -exteriorIndicatorMass s «λ» R B / 2 := by
      have h := mul_le_mul_of_nonneg_left (hsource_le x hx)
        (by norm_num : (0 : ℝ) ≤ (1 / 2 : ℝ))
      nlinarith
    dsimp [residual]
    linarith
  change (fun z : SpaceTime d => residual z.2) ≤ᵐ[
    volume.restrict (Ioo a b ×ˢ D)] 0
  rw [spacetime_restrict_eq_prod (Ioo a b) D]
  exact Measure.quasiMeasurePreserving_snd.ae hresidual_nonpos

end MathLeanDirichletHeatKernelBounds.Internal.Variational
