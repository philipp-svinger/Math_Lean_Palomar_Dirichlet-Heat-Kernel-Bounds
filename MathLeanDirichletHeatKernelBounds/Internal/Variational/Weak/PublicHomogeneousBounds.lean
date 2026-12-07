/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.OrderedConstantBounds
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.PublicOrder

import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.MixedL2Embedding

/-! Dimension independent constant bounds for actual homogeneous public weak
solutions, under an explicit full interaction-energy assumption. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ContDiff ENNReal InnerProductSpace

private theorem homogeneousZeroSources_eqzero {d : ℕ} (s : ℝ)
    (D : Set (Space d)) (a b : ℝ) (η : ℝ → ℝ)
    (w : HsZero d s D) :
    (∫ τ in Ioo a b, η τ *
      ((0 : Lp (HsZero d s D →L[ℝ] ℝ) 2
        (volume.restrict (Ioo a b))) τ) w) +
      (∫ τ in Ioo a b, η τ * inner ℝ
        (0 : Lp ℝ 2 (volume.restrict D))
        (HsZero.toL2Domain s D w)) = 0 := by
  have hGzero :
      ((0 : Lp (HsZero d s D →L[ℝ] ℝ) 2
        (volume.restrict (Ioo a b))) :
          ℝ → (HsZero d s D →L[ℝ] ℝ)) =ᵐ[
            volume.restrict (Ioo a b)] 0 := by
    exact Lp.coeFn_zero (E := HsZero d s D →L[ℝ] ℝ) (p := 2)
      (μ := volume.restrict (Ioo a b))
  have hGintegrand : (fun τ : ℝ => η τ *
      ((0 : Lp (HsZero d s D →L[ℝ] ℝ) 2
        (volume.restrict (Ioo a b))) τ) w) =ᵐ[
          volume.restrict (Ioo a b)] (fun _ => (0 : ℝ)) := by
    filter_upwards [hGzero] with τ hτ
    exact (congrArg (fun F : HsZero d s D →L[ℝ] ℝ => η τ * F w) hτ).trans
      (mul_zero _)
  have hG : (∫ τ in Ioo a b, η τ *
      ((0 : Lp (HsZero d s D →L[ℝ] ℝ) 2
        (volume.restrict (Ioo a b))) τ) w) = 0 := by
    calc
      _ = ∫ τ in Ioo a b, (0 : ℝ) := integral_congr_ae hGintegrand
      _ = 0 := integral_zero ℝ ℝ
  have hkintegrand : (fun τ : ℝ => η τ * inner ℝ
      (0 : Lp ℝ 2 (volume.restrict D))
      (HsZero.toL2Domain s D w)) =ᵐ[volume.restrict (Ioo a b)]
        (fun _ => (0 : ℝ)) := by
    filter_upwards [] with τ
    simp
  have hk : (∫ τ in Ioo a b, η τ * inner ℝ
      (0 : Lp ℝ 2 (volume.restrict D))
      (HsZero.toL2Domain s D w)) = 0 := by
    calc
      _ = ∫ τ in Ioo a b, (0 : ℝ) := integral_congr_ae hkintegrand
      _ = 0 := integral_zero ℝ ℝ
  rw [hG, hk]
  simp

/-- The all-spatial-test tensor equality of an actual homogeneous public weak
solution, expressed using its supplied continuous L² path. The public equation
adapter provides equality for arbitrary tests; the trace identity then replaces
the original spatial pairing by the actual pivot pairing. -/
theorem weakSolution_zero_tensor_pivot_equation {d : ℕ}
    (hd : 0 < d) (s a b : ℝ) (hs0 : 0 < s) (hs1 : s < 1)
    {D : Set (Space d)} {K : Kernel d} (u : SpaceTime d → ℝ)
    (hu : IsWeakSolution s K (Ioo a b) D u (fun _ => 0))
    (h : ℝ → Lp ℝ 2 (volume.restrict D))
    (htrace : ∀ᵐ τ ∂(volume.restrict (Ioo a b)),
      (h τ : Space d → ℝ) =ᵐ[volume.restrict D]
        (fun x => u (τ, x))) :
    ∀ (η : ℝ → ℝ), ContDiff ℝ ∞ η → HasCompactSupport η →
      tsupport η ⊆ Ioo a b → ∀ w : HsZero d s D,
        -(∫ τ in Ioo a b, deriv η τ *
          (energyTriple hd s hs0 hs1 D hu.2.1).pivot (h τ) w) +
          (∫ τ in Ioo a b, η τ * energyForm K τ
            (fun x => u (τ, x)) (energyTestRep w)) =
        (∫ τ in Ioo a b, η τ *
          ((0 : Lp (HsZero d s D →L[ℝ] ℝ) 2
            (volume.restrict (Ioo a b))) τ) w) +
          (∫ τ in Ioo a b, η τ * inner ℝ
            (0 : Lp ℝ 2 (volume.restrict D))
            (HsZero.toL2Domain s D w)) := by
  intro η hη hc hηI w
  have hPublic := publicWeak_tensor_identity hu w η hη hc hηI
  have hPublicZero :
      -(∫ τ in Ioo a b, deriv η τ *
          ∫ x in D, u (τ, x) * energyTestRep w x) +
        (∫ τ in Ioo a b, η τ * energyForm K τ
          (fun x => u (τ, x)) (energyTestRep w)) = 0 := by
    simpa using hPublic
  have hpivot :
      (∫ τ in Ioo a b, deriv η τ *
        (energyTriple hd s hs0 hs1 D hu.2.1).pivot (h τ) w) =
      ∫ τ in Ioo a b, deriv η τ *
        ∫ x in D, u (τ, x) * energyTestRep w x := by
    apply integral_congr_ae
    filter_upwards [htrace] with τ hτ
    exact congrArg (fun q : ℝ => deriv η τ * q)
      (energyTest_pivot_eq_integral_of_ae hd hs0 hs1 hu.2.1
        (h τ) (fun x => u (τ, x)) hτ w)
  have hzero := homogeneousZeroSources_eqzero s D a b η w
  calc
    _ = 0 := by rw [hpivot]; exact hPublicZero
    _ = _ := hzero.symm

/-- An actual homogeneous public weak solution below an arbitrary real
constant on the exterior, and whose actual initial L² trace is below that
constant, stays below it at every time of the supplied continuous trace and
almost everywhere in the interior cylinder. The integrated full interaction
energy is an explicit premise. -/
theorem weakSolution_zero_le_const_of_fullInteraction
    {d : ℕ} (hd : 0 < d) (s a b : ℝ) (hs0 : 0 < s) (hs1 : s < 1)
    (hab : a < b) (D : Set (Space d)) (c : ℝ)
    {K : Kernel d} (u : SpaceTime d → ℝ)
    (hu : IsWeakSolution s K (Ioo a b) D u (fun _ => 0))
    (hfullInteractionEnergy : (∫⁻ τ in Ioo a b,
      fractionalEnergy s D univ (fun x => u (τ, x))) < (∞ : ℝ≥0∞))
    (hExterior : u ≤ᵐ[(volume : Measure (SpaceTime d)).restrict
      (Ioo a b ×ˢ Dᶜ)] (fun _ => c))
    (h : ℝ → Lp ℝ 2 (volume.restrict D))
    (hcont : ContinuousOn h (Icc a b))
    (htrace : ∀ᵐ τ ∂(volume.restrict (Ioo a b)),
      (h τ : Space d → ℝ) =ᵐ[volume.restrict D]
        (fun x => u (τ, x)))
    (hInitial : (h a : Space d → ℝ) ≤ᵐ[volume.restrict D]
      (fun _ => c))
    {Lambda : ℝ} (hLambda : 0 ≤ Lambda)
    (hKm : Measurable (fun z : ℝ × Space d × Space d =>
      K z.1 z.2.1 z.2.2))
    (hK : ∀ t x y, x ≠ y →
      K t x y ≤ ENNReal.ofReal
        (Lambda / ‖x - y‖ ^ ((d : ℝ) + 2 * s))) :
    (∀ t ∈ Icc a b,
      (h t : Space d → ℝ) ≤ᵐ[volume.restrict D] (fun _ => c)) ∧
      u ≤ᵐ[(volume : Measure (SpaceTime d)).restrict
        (Ioo a b ×ˢ D)] (fun _ => c) := by
  have hD : IsOpen D := hu.2.1
  have hDbounded : Bornology.IsBounded D := hu.2.2.1
  have huMeas : AEStronglyMeasurable u
      ((volume : Measure (SpaceTime d)).restrict
        (Ioo a b ×ˢ (Set.univ : Set (Space d)))) := hu.2.2.2.1
  have hu22 : mixedLpNorm 2 2 (Ioo a b) D u < (∞ : ℝ≥0∞) :=
    hu.2.2.2.2.2.2.1
  have huTail : (∫⁻ τ in Ioo a b, weightedTailNorm s
      (fun x => u (τ, x))) < (∞ : ℝ≥0∞) :=
    hu.2.2.2.2.2.2.2.2.1
  have huMeasD : AEStronglyMeasurable u
      ((volume : Measure (SpaceTime d)).restrict (Ioo a b ×ˢ D)) :=
    huMeas.mono_measure
      (Measure.restrict_mono (prod_mono_right (subset_univ D)) le_rfl)
  have huL2 : MemLp u 2
      ((volume : Measure (SpaceTime d)).restrict (Ioo a b ×ˢ D)) :=
    memLp_two_of_finite_mixedLpNorm 2 2 le_rfl le_rfl (Ioo a b)
      measure_Ioo_lt_top D hDbounded.measure_lt_top u huMeasD hu22
  let Gzero : Lp (HsZero d s D →L[ℝ] ℝ) 2
      (volume.restrict (Ioo a b)) := 0
  let kzero : ℝ → Lp ℝ 2 (volume.restrict D) := fun _ => 0
  have hGzero : (Gzero : ℝ → (HsZero d s D →L[ℝ] ℝ)) =ᵐ[
      volume.restrict (Ioo a b)] 0 := by
    exact Lp.coeFn_zero (E := HsZero d s D →L[ℝ] ℝ) (p := 2)
      (μ := volume.restrict (Ioo a b))
  have hGnonpos : ∀ᵐ τ ∂volume.restrict (Ioo a b),
      ∀ w : HsZero d s D,
        (0 : Space d → ℝ) ≤ᵐ[volume]
          Hs.toL2 s (w : Hs d s) → Gzero τ w ≤ 0 := by
    filter_upwards [hGzero] with τ hτ
    intro w _
    have hz : Gzero τ w = 0 :=
      congrArg (fun F : HsZero d s D →L[ℝ] ℝ => F w) hτ
    exact le_of_eq hz
  have hzeroSpatial : ((0 : Lp ℝ 2 (volume.restrict D)) :
      Space d → ℝ) =ᵐ[volume.restrict D] (fun _ => 0) := by
    exact Lp.coeFn_zero (E := ℝ) (p := 2)
      (μ := volume.restrict D)
  have hk_nonpos : ∀ᵐ τ ∂volume.restrict (Ioo a b),
      (kzero τ : Space d → ℝ) ≤ᵐ[volume.restrict D] 0 := by
    filter_upwards [] with τ
    change ((0 : Lp ℝ 2 (volume.restrict D)) : Space d → ℝ) ≤ᵐ[volume.restrict D] 0
    filter_upwards [hzeroSpatial] with x hx
    rw [hx]
    exact le_rfl
  have hkzero : Integrable kzero (volume.restrict (Ioo a b)) := by
    exact integrable_zero ℝ (Lp ℝ 2 (volume.restrict D)) _
  have hweak := weakSolution_zero_tensor_pivot_equation
    hd s a b hs0 hs1 u hu h htrace
  exact orderedPhysical_dualL1_le_const hd s a b hs0 hs1 hab D hD
    hDbounded c u huMeas huL2 hfullInteractionEnergy huTail hExterior h hcont
    htrace hLambda hKm hK Gzero kzero hkzero hGnonpos hk_nonpos hInitial hweak

/-- An actual homogeneous public weak solution above an arbitrary real
constant on the exterior, and whose actual initial L² trace is above that
constant, stays above it at every time of the supplied continuous trace and
almost everywhere in the interior cylinder. The integrated full interaction
energy is an explicit premise. -/
theorem weakSolution_zero_const_le_of_fullInteraction
    {d : ℕ} (hd : 0 < d) (s a b : ℝ) (hs0 : 0 < s) (hs1 : s < 1)
    (hab : a < b) (D : Set (Space d)) (c : ℝ)
    {K : Kernel d} (u : SpaceTime d → ℝ)
    (hu : IsWeakSolution s K (Ioo a b) D u (fun _ => 0))
    (hfullInteractionEnergy : (∫⁻ τ in Ioo a b,
      fractionalEnergy s D univ (fun x => u (τ, x))) < (∞ : ℝ≥0∞))
    (hExterior : (fun _ => c) ≤ᵐ[(volume : Measure (SpaceTime d)).restrict
      (Ioo a b ×ˢ Dᶜ)] u)
    (h : ℝ → Lp ℝ 2 (volume.restrict D))
    (hcont : ContinuousOn h (Icc a b))
    (htrace : ∀ᵐ τ ∂(volume.restrict (Ioo a b)),
      (h τ : Space d → ℝ) =ᵐ[volume.restrict D]
        (fun x => u (τ, x)))
    (hInitial : (fun _ => c) ≤ᵐ[volume.restrict D]
      (h a : Space d → ℝ))
    {Lambda : ℝ} (hLambda : 0 ≤ Lambda)
    (hKm : Measurable (fun z : ℝ × Space d × Space d =>
      K z.1 z.2.1 z.2.2))
    (hK : ∀ t x y, x ≠ y →
      K t x y ≤ ENNReal.ofReal
        (Lambda / ‖x - y‖ ^ ((d : ℝ) + 2 * s))) :
    (∀ t ∈ Icc a b,
      (fun _ : Space d => c) ≤ᵐ[volume.restrict D]
        (h t : Space d → ℝ)) ∧
      (fun _ : SpaceTime d => c) ≤ᵐ[
        (volume : Measure (SpaceTime d)).restrict (Ioo a b ×ˢ D)] u := by
  have hD : IsOpen D := hu.2.1
  have hDbounded : Bornology.IsBounded D := hu.2.2.1
  have huMeas : AEStronglyMeasurable u
      ((volume : Measure (SpaceTime d)).restrict
        (Ioo a b ×ˢ (Set.univ : Set (Space d)))) := hu.2.2.2.1
  have hu22 : mixedLpNorm 2 2 (Ioo a b) D u < (∞ : ℝ≥0∞) :=
    hu.2.2.2.2.2.2.1
  have huTail : (∫⁻ τ in Ioo a b, weightedTailNorm s
      (fun x => u (τ, x))) < (∞ : ℝ≥0∞) :=
    hu.2.2.2.2.2.2.2.2.1
  have huMeasD : AEStronglyMeasurable u
      ((volume : Measure (SpaceTime d)).restrict (Ioo a b ×ˢ D)) :=
    huMeas.mono_measure
      (Measure.restrict_mono (prod_mono_right (subset_univ D)) le_rfl)
  have huL2 : MemLp u 2
      ((volume : Measure (SpaceTime d)).restrict (Ioo a b ×ˢ D)) :=
    memLp_two_of_finite_mixedLpNorm 2 2 le_rfl le_rfl (Ioo a b)
      measure_Ioo_lt_top D hDbounded.measure_lt_top u huMeasD hu22
  let Gzero : Lp (HsZero d s D →L[ℝ] ℝ) 2
      (volume.restrict (Ioo a b)) := 0
  let kzero : ℝ → Lp ℝ 2 (volume.restrict D) := fun _ => 0
  have hGzero : (Gzero : ℝ → (HsZero d s D →L[ℝ] ℝ)) =ᵐ[
      volume.restrict (Ioo a b)] 0 := by
    exact Lp.coeFn_zero (E := HsZero d s D →L[ℝ] ℝ) (p := 2)
      (μ := volume.restrict (Ioo a b))
  have hGnonneg : ∀ᵐ τ ∂volume.restrict (Ioo a b),
      ∀ w : HsZero d s D,
        (0 : Space d → ℝ) ≤ᵐ[volume]
          Hs.toL2 s (w : Hs d s) → 0 ≤ Gzero τ w := by
    filter_upwards [hGzero] with τ hτ
    intro w _
    have hz : Gzero τ w = 0 :=
      congrArg (fun F : HsZero d s D →L[ℝ] ℝ => F w) hτ
    exact le_of_eq hz.symm
  have hzeroSpatial : ((0 : Lp ℝ 2 (volume.restrict D)) :
      Space d → ℝ) =ᵐ[volume.restrict D] (fun _ => 0) := by
    exact Lp.coeFn_zero (E := ℝ) (p := 2)
      (μ := volume.restrict D)
  have hk_nonneg : ∀ᵐ τ ∂volume.restrict (Ioo a b),
      (0 : Space d → ℝ) ≤ᵐ[volume.restrict D]
        (kzero τ : Space d → ℝ) := by
    filter_upwards [] with τ
    change (0 : Space d → ℝ) ≤ᵐ[volume.restrict D]
      ((0 : Lp ℝ 2 (volume.restrict D)) : Space d → ℝ)
    filter_upwards [hzeroSpatial] with x hx
    rw [hx]
    exact le_rfl
  have hkzero : Integrable kzero (volume.restrict (Ioo a b)) := by
    exact integrable_zero ℝ (Lp ℝ 2 (volume.restrict D)) _
  have hweak := weakSolution_zero_tensor_pivot_equation
    hd s a b hs0 hs1 u hu h htrace
  exact orderedPhysical_dualL1_const_le hd s a b hs0 hs1 hab D hD
    hDbounded c u huMeas huL2 hfullInteractionEnergy huTail hExterior h hcont
    htrace hLambda hKm hK Gzero kzero hkzero hGnonneg hk_nonneg hInitial hweak

/-- Zero and one are simultaneous scalar barriers for an actual homogeneous
public weak solution with initial and exterior values in `[0,1]`. Both the
continuous L² trace at every closed-interval time and the interior spacetime
representative obey the bounds. Full interaction energy is explicit. -/
theorem weakSolution_zero_one_bound_of_fullInteraction
    {d : ℕ} (hd : 0 < d) (s a b : ℝ) (hs0 : 0 < s) (hs1 : s < 1)
    (hab : a < b) (D : Set (Space d)) {K : Kernel d}
    (u : SpaceTime d → ℝ)
    (hu : IsWeakSolution s K (Ioo a b) D u (fun _ => 0))
    (hfullInteractionEnergy : (∫⁻ τ in Ioo a b,
      fractionalEnergy s D univ (fun x => u (τ, x))) < (∞ : ℝ≥0∞))
    (hExteriorLower : (fun _ => (0 : ℝ)) ≤ᵐ[(volume : Measure (SpaceTime d)).restrict (Ioo a b ×ˢ
      Dᶜ)] u)
    (hExteriorUpper : u ≤ᵐ[(volume : Measure (SpaceTime d)).restrict
      (Ioo a b ×ˢ Dᶜ)] (fun _ => 1))
    (h : ℝ → Lp ℝ 2 (volume.restrict D))
    (hcont : ContinuousOn h (Icc a b))
    (htrace : ∀ᵐ τ ∂(volume.restrict (Ioo a b)),
      (h τ : Space d → ℝ) =ᵐ[volume.restrict D]
        (fun x => u (τ, x)))
    (hInitialLower : (fun _ => (0 : ℝ)) ≤ᵐ[volume.restrict D]
      (h a : Space d → ℝ))
    (hInitialUpper : (h a : Space d → ℝ) ≤ᵐ[volume.restrict D]
      (fun _ => 1))
    {Lambda : ℝ} (hLambda : 0 ≤ Lambda)
    (hKm : Measurable (fun z : ℝ × Space d × Space d =>
      K z.1 z.2.1 z.2.2))
    (hK : ∀ t x y, x ≠ y →
      K t x y ≤ ENNReal.ofReal
        (Lambda / ‖x - y‖ ^ ((d : ℝ) + 2 * s))) :
    (∀ t ∈ Icc a b,
      ((0 : Space d → ℝ) ≤ᵐ[volume.restrict D] (h t : Space d → ℝ)) ∧
      ((h t : Space d → ℝ) ≤ᵐ[volume.restrict D] 1)) ∧
    (((0 : SpaceTime d → ℝ) ≤ᵐ[
      (volume : Measure (SpaceTime d)).restrict (Ioo a b ×ˢ D)] u) ∧
      (u ≤ᵐ[(volume : Measure (SpaceTime d)).restrict
        (Ioo a b ×ˢ D)] (fun _ => 1))) := by
  have hlower := weakSolution_zero_const_le_of_fullInteraction
    hd s a b hs0 hs1 hab D 0 u hu hfullInteractionEnergy hExteriorLower h
    hcont htrace hInitialLower hLambda hKm hK
  have hupper := weakSolution_zero_le_const_of_fullInteraction
    hd s a b hs0 hs1 hab D 1 u hu hfullInteractionEnergy hExteriorUpper h
    hcont htrace hInitialUpper hLambda hKm hK
  refine ⟨?_, ?_⟩
  · intro t ht
    exact ⟨hlower.1 t ht, hupper.1 t ht⟩
  · exact ⟨hlower.2, hupper.2⟩

end MathLeanDirichletHeatKernelBounds.Internal.Variational
