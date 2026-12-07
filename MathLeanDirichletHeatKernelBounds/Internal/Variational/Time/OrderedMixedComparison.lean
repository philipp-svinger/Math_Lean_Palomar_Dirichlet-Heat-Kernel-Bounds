/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.OrderedDifferenceData
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.OrderedMixedNonpos
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.OrderedSourceDifferenceInequality

/-! Comparison from two physical sub/supersolution inequalities with separate
strict mixed sources, ordered dual and pivot sources, and full interaction
energy data. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ContDiff ENNReal Interval InnerProductSpace

/-- Ordered initial, exterior, dual, pivot, and independent strict mixed-source
data preserve order between a physical subsolution and supersolution. The two
original inequalities retain their kernel forms and literal physical sources;
the difference inequality and its positive-part admissibility are derived
internally. -/
theorem orderedPhysical_mixed_sub_sup_comparison
    {d : ℕ} (hd : 0 < d) (s a b : ℝ) (hs0 : 0 < s) (hs1 : s < 1)
    (hab : a < b) (D : Set (Space d)) (hD : IsOpen D)
    (u v : SpaceTime d → ℝ)
    (hu : AEStronglyMeasurable u
      ((volume : Measure (SpaceTime d)).restrict
        (Ioo a b ×ˢ (Set.univ : Set (Space d)))))
    (hv : AEStronglyMeasurable v
      ((volume : Measure (SpaceTime d)).restrict
        (Ioo a b ×ˢ (Set.univ : Set (Space d)))))
    (huL2 : MemLp u 2
      ((volume : Measure (SpaceTime d)).restrict (Ioo a b ×ˢ D)))
    (hvL2 : MemLp v 2
      ((volume : Measure (SpaceTime d)).restrict (Ioo a b ×ˢ D)))
    (huEnergy : (∫⁻ τ in Ioo a b,
      fractionalEnergy s D univ (fun x => u (τ, x))) < (∞ : ℝ≥0∞))
    (hvEnergy : (∫⁻ τ in Ioo a b,
      fractionalEnergy s D univ (fun x => v (τ, x))) < (∞ : ℝ≥0∞))
    (huTail : (∫⁻ τ in Ioo a b,
      weightedTailNorm s (fun x => u (τ, x))) < (∞ : ℝ≥0∞))
    (hvTail : (∫⁻ τ in Ioo a b,
      weightedTailNorm s (fun x => v (τ, x))) < (∞ : ℝ≥0∞))
    (hExterior : u ≤ᵐ[(volume : Measure (SpaceTime d)).restrict
      (Ioo a b ×ˢ Dᶜ)] v)
    (hᵤ hᵥ : ℝ → Lp ℝ 2 (volume.restrict D))
    (hᵤcont : ContinuousOn hᵤ (Icc a b))
    (hᵥcont : ContinuousOn hᵥ (Icc a b))
    (hᵤtrace : ∀ᵐ τ ∂(volume.restrict (Ioo a b)),
      (hᵤ τ : Space d → ℝ) =ᵐ[volume.restrict D] (fun x => u (τ, x)))
    (hᵥtrace : ∀ᵐ τ ∂(volume.restrict (Ioo a b)),
      (hᵥ τ : Space d → ℝ) =ᵐ[volume.restrict D] (fun x => v (τ, x)))
    (hmix : 2 * s < (d : ℝ))
    (q₁ r₁ q₂ r₂ : ℝ≥0∞)
    (hq₁ : 1 ≤ q₁) (hr₁ : 1 ≤ r₁)
    (hq₂ : 1 ≤ q₂) (hr₂ : 1 ≤ r₂)
    (hgap₁ : 2 * s * invExponent q₁ + (d : ℝ) * invExponent r₁ < 2 * s)
    (hgap₂ : 2 * s * invExponent q₂ + (d : ℝ) * invExponent r₂ < 2 * s)
    (R : ℝ) (hR : 0 < R) (t₀ : ℝ) (x₀ : Space d)
    (hDB : D ⊆ Metric.ball x₀ R)
    (hIR : Ioo a b ⊆ Ioo (t₀ - R ^ (2 * s)) t₀)
    (fᵤ fᵥ : SpaceTime d → ℝ)
    (hfᵤ : AEStronglyMeasurable fᵤ
      (volume.restrict (Ioo a b ×ˢ D)))
    (hNᵤ : mixedLpNorm q₁ r₁ (Ioo a b) D fᵤ < (∞ : ℝ≥0∞))
    (hfᵥ : AEStronglyMeasurable fᵥ
      (volume.restrict (Ioo a b ×ˢ D)))
    (hNᵥ : mixedLpNorm q₂ r₂ (Ioo a b) D fᵥ < (∞ : ℝ≥0∞))
    (hsourceOrder : fᵤ ≤ᵐ[(volume : Measure (SpaceTime d)).restrict
      (Ioo a b ×ˢ D)] fᵥ)
    {K : Kernel d} {Lambda : ℝ}
    (hLambda : 0 ≤ Lambda)
    (hKm : Measurable (fun z : ℝ × Space d × Space d =>
      K z.1 z.2.1 z.2.2))
    (hK : ∀ t x y, x ≠ y →
      K t x y ≤ ENNReal.ofReal
        (Lambda / ‖x - y‖ ^ ((d : ℝ) + 2 * s)))
    (Gᵤ Gᵥ : Lp (HsZero d s D →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b)))
    (kᵤ kᵥ : ℝ → Lp ℝ 2 (volume.restrict D))
    (hkᵤ : Integrable kᵤ (volume.restrict (Ioo a b)))
    (hkᵥ : Integrable kᵥ (volume.restrict (Ioo a b)))
    (hGorder : ∀ᵐ τ ∂volume.restrict (Ioo a b),
      ∀ w : HsZero d s D,
        (0 : Space d → ℝ) ≤ᵐ[volume]
          Hs.toL2 s (w : Hs d s) → Gᵤ τ w ≤ Gᵥ τ w)
    (hkorder : ∀ᵐ τ ∂volume.restrict (Ioo a b),
      (kᵤ τ : Space d → ℝ) ≤ᵐ[volume.restrict D]
        (kᵥ τ : Space d → ℝ))
    (hinitial : (hᵤ a : Space d → ℝ) ≤ᵐ[volume.restrict D]
      (hᵥ a : Space d → ℝ))
    (hweakᵤ : ∀ (η : ℝ → ℝ) (_hη : ContDiff ℝ ∞ η)
      (_hc : HasCompactSupport η), tsupport η ⊆ Ioo a b →
      (∀ x : ℝ, 0 ≤ η x) → ∀ w : HsZero d s D,
        (∀ᵐ x ∂volume.restrict D,
          0 ≤ ((energyTriple hd s hs0 hs1 D hD).inclusion w : Space d → ℝ) x) →
        -(∫ τ in Ioo a b, deriv η τ *
          (energyTriple hd s hs0 hs1 D hD).pivot (hᵤ τ) w) +
          (∫ τ in Ioo a b, η τ * energyForm K τ
            (fun x => u (τ, x)) (energyTestRep w)) ≤
        (∫ τ in Ioo a b, η τ * Gᵤ τ w) +
          (∫ τ in Ioo a b, η τ * inner ℝ (kᵤ τ)
            (HsZero.toL2Domain s D w)) +
          (∫ τ in Ioo a b, η τ *
            ∫ x in D, fᵤ (τ, x) * energyTestRep w x))
    (hweakᵥ : ∀ (η : ℝ → ℝ) (_hη : ContDiff ℝ ∞ η)
      (_hc : HasCompactSupport η), tsupport η ⊆ Ioo a b →
      (∀ x : ℝ, 0 ≤ η x) → ∀ w : HsZero d s D,
        (∀ᵐ x ∂volume.restrict D,
          0 ≤ ((energyTriple hd s hs0 hs1 D hD).inclusion w : Space d → ℝ) x) →
        -(∫ τ in Ioo a b, deriv η τ *
          (energyTriple hd s hs0 hs1 D hD).pivot (hᵥ τ) w) +
          (∫ τ in Ioo a b, η τ * energyForm K τ
            (fun x => v (τ, x)) (energyTestRep w)) ≥
        (∫ τ in Ioo a b, η τ * Gᵥ τ w) +
          (∫ τ in Ioo a b, η τ * inner ℝ (kᵥ τ)
            (HsZero.toL2Domain s D w)) +
          (∫ τ in Ioo a b, η τ *
            ∫ x in D, fᵥ (τ, x) * energyTestRep w x)) :
    (∀ t ∈ Icc a b,
      (hᵤ t : Space d → ℝ) ≤ᵐ[volume.restrict D]
        (hᵥ t : Space d → ℝ)) ∧
      u ≤ᵐ[(volume : Measure (SpaceTime d)).restrict (Ioo a b ×ˢ D)] v := by
  let hDiff : ℝ → Lp ℝ 2 (volume.restrict D) := fun τ => hᵤ τ - hᵥ τ
  let GDiff : Lp (HsZero d s D →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b)) :=
    Gᵤ - Gᵥ
  let kDiff : ℝ → Lp ℝ 2 (volume.restrict D) := fun τ => kᵤ τ - kᵥ τ
  have hPhysical := orderedDifference_physicalData s (Ioo a b) D u v hu hv
    huL2 hvL2 huEnergy hvEnergy huTail hvTail hExterior
  have hTrace := orderedDifference_trace D u v hᵤ hᵥ hᵤcont hᵥcont
    hᵤtrace hᵥtrace
  have hGnonpos : ∀ᵐ τ ∂volume.restrict (Ioo a b),
      ∀ w : HsZero d s D,
        (0 : Space d → ℝ) ≤ᵐ[volume]
          Hs.toL2 s (w : Hs d s) → GDiff τ w ≤ 0 := by
    filter_upwards [hGorder, Lp.coeFn_sub Gᵤ Gᵥ] with τ hτ hsub
    intro w hw
    have hsubw : GDiff τ w = Gᵤ τ w - Gᵥ τ w := by
      exact congrArg (fun f : HsZero d s D →L[ℝ] ℝ => f w) hsub
    rw [hsubw]
    exact sub_nonpos.mpr (hτ w hw)
  have hknonpos : ∀ᵐ τ ∂volume.restrict (Ioo a b),
      (kDiff τ : Space d → ℝ) ≤ᵐ[volume.restrict D] 0 := by
    filter_upwards [hkorder] with τ hτ
    filter_upwards [hτ, Lp.coeFn_sub (kᵤ τ) (kᵥ τ)] with x hx hsub
    rw [hsub]
    exact sub_nonpos.mpr hx
  have hinitialDiff : (hDiff a : Space d → ℝ) ≤ᵐ[volume.restrict D] 0 := by
    filter_upwards [hinitial, Lp.coeFn_sub (hᵤ a) (hᵥ a)] with x hx hsub
    rw [hsub]
    exact sub_nonpos.mpr hx
  have hweakDiff := orderedDifference_upper_tensorInequality_with_sources
    hd s a b hs0 hs1 hab D hD hLambda hKm hK u v hu hv huL2 hvL2
    huEnergy hvEnergy hᵤ hᵥ hᵤcont hᵥcont Gᵤ Gᵥ kᵤ kᵥ
    hkᵤ hkᵥ fᵤ fᵥ hweakᵤ hweakᵥ
  have hnonpos := orderedPhysical_mixed_nonpos_of_tensor_inequality
    hd s a b hs0 hs1 hab D hD (fun z => u z - v z)
    hPhysical.1 hPhysical.2.1 hPhysical.2.2.1 hPhysical.2.2.2.1
    hPhysical.2.2.2.2 hDiff hTrace.1 hTrace.2 hmix q₁ r₁ q₂ r₂
    hq₁ hr₁ hq₂ hr₂ hgap₁ hgap₂ R hR t₀ x₀ hDB hIR
    fᵤ fᵥ hfᵤ hNᵤ hfᵥ hNᵥ hsourceOrder hLambda hKm hK
    GDiff kDiff (hkᵤ.sub hkᵥ) hGnonpos hknonpos hinitialDiff hweakDiff
  refine ⟨?_, ?_⟩
  · intro t ht
    have hdiff := hnonpos.1 t ht
    filter_upwards [hdiff, Lp.coeFn_sub (hᵤ t) (hᵥ t)] with x hx hsub
    simp only [Pi.sub_apply] at hsub
    have hsubx : (hᵤ t : Space d → ℝ) x - (hᵥ t : Space d → ℝ) x ≤ 0 := by
      rw [← hsub]
      exact hx
    exact sub_nonpos.mp hsubx
  · filter_upwards [hnonpos.2] with z hz
    exact sub_nonpos.mp hz

end MathLeanDirichletHeatKernelBounds.Internal.Variational
