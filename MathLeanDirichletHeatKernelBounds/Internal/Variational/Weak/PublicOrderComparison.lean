/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.PublicOrder
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.OrderedMixedComparison
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.MixedL2Embedding

/-! A scoped bridge from the literal public all-admissible-test predicates to
the full-interaction mixed-source comparison theorem. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ContDiff ENNReal Interval InnerProductSpace

private theorem zeroPublicOrderTensorSources_eqzero {d : ℕ} (s : ℝ)
    (D : Set (Space d)) (a b : ℝ) (η : ℝ → ℝ) (w : HsZero d s D) :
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

/-- Comparison of a weak subsolution and supersolution with ordered data, finite full interaction
energy, and continuous interior traces. The two sources may have different strict mixed exponents. -/
theorem weakSubSup_comparison_of_fullInteraction
    {d : ℕ} (hd : 0 < d) (s a b : ℝ) (hs0 : 0 < s) (hs1 : s < 1)
    (hab : a < b) (D : Set (Space d))
    (u v : SpaceTime d → ℝ)
    (huEnergy : (∫⁻ τ in Ioo a b,
      fractionalEnergy s D univ (fun x => u (τ, x))) < (∞ : ℝ≥0∞))
    (hvEnergy : (∫⁻ τ in Ioo a b,
      fractionalEnergy s D univ (fun x => v (τ, x))) < (∞ : ℝ≥0∞))
    (hExterior : u ≤ᵐ[(volume : Measure (SpaceTime d)).restrict
      (Ioo a b ×ˢ Dᶜ)] v)
    (hᵤ hᵥ : ℝ → Lp ℝ 2 (volume.restrict D))
    (hInitial : (hᵤ a : Space d → ℝ) ≤ᵐ[volume.restrict D]
      (hᵥ a : Space d → ℝ))
    (hᵤcont : ContinuousOn hᵤ (Icc a b))
    (hᵥcont : ContinuousOn hᵥ (Icc a b))
    (hᵤtrace : ∀ᵐ τ ∂(volume.restrict (Ioo a b)),
      (hᵤ τ : Space d → ℝ) =ᵐ[volume.restrict D]
        (fun x => u (τ, x)))
    (hᵥtrace : ∀ᵐ τ ∂(volume.restrict (Ioo a b)),
      (hᵥ τ : Space d → ℝ) =ᵐ[volume.restrict D]
        (fun x => v (τ, x)))
    (hmix : 2 * s < (d : ℝ))
    (q₁ r₁ q₂ r₂ : ℝ≥0∞)
    (hq₁ : 1 ≤ q₁) (hr₁ : 1 ≤ r₁)
    (hq₂ : 1 ≤ q₂) (hr₂ : 1 ≤ r₂)
    (hgap₁ : 2 * s * invExponent q₁ + (d : ℝ) * invExponent r₁ < 2 * s)
    (hgap₂ : 2 * s * invExponent q₂ + (d : ℝ) * invExponent r₂ < 2 * s)
    (R : ℝ) (hR : 0 < R) (t₀ : ℝ) (x₀ : Space d)
    (hDB : D ⊆ Metric.ball x₀ R)
    (hIR : Ioo a b ⊆ Ioo (t₀ - R ^ (2 * s)) t₀)
    {K : Kernel d} {Lambda : ℝ}
    (hLambda : 0 ≤ Lambda)
    (hKm : Measurable (fun z : ℝ × Space d × Space d =>
      K z.1 z.2.1 z.2.2))
    (hK : ∀ t x y, x ≠ y →
      K t x y ≤ ENNReal.ofReal
        (Lambda / ‖x - y‖ ^ ((d : ℝ) + 2 * s)))
    (fᵤ fᵥ : SpaceTime d → ℝ)
    (hNᵤ : mixedLpNorm q₁ r₁ (Ioo a b) D fᵤ < (∞ : ℝ≥0∞))
    (hNᵥ : mixedLpNorm q₂ r₂ (Ioo a b) D fᵥ < (∞ : ℝ≥0∞))
    (hsourceOrder : fᵤ ≤ᵐ[(volume : Measure (SpaceTime d)).restrict
      (Ioo a b ×ˢ D)] fᵥ)
    (hWeakᵤ : IsWeakSubsolution s K (Ioo a b) D u fᵤ)
    (hWeakᵥ : IsWeakSupersolution s K (Ioo a b) D v fᵥ) :
    (∀ t ∈ Icc a b,
      (hᵤ t : Space d → ℝ) ≤ᵐ[volume.restrict D]
        (hᵥ t : Space d → ℝ)) ∧
      u ≤ᵐ[(volume : Measure (SpaceTime d)).restrict (Ioo a b ×ˢ D)] v := by
  have hWeakᵤcopy := hWeakᵤ
  have hWeakᵥcopy := hWeakᵥ
  rcases hWeakᵤcopy with
    ⟨_, hD, hDbounded, hu, hfᵤ, _, hu22, _, huTail, hAllᵤ⟩
  rcases hWeakᵥcopy with
    ⟨_, _, _, hv, hfᵥ, _, hv22, _, hvTail, hAllᵥ⟩
  have huL2 : MemLp u 2
      ((volume : Measure (SpaceTime d)).restrict (Ioo a b ×ˢ D)) :=
    memLp_two_of_finite_mixedLpNorm 2 2 le_rfl le_rfl (Ioo a b)
      measure_Ioo_lt_top D hDbounded.measure_lt_top u
      (hu.mono_measure (Measure.restrict_mono (prod_mono_right (subset_univ D)) le_rfl)) hu22
  have hvL2 : MemLp v 2
      ((volume : Measure (SpaceTime d)).restrict (Ioo a b ×ˢ D)) :=
    memLp_two_of_finite_mixedLpNorm 2 2 le_rfl le_rfl (Ioo a b)
      measure_Ioo_lt_top D hDbounded.measure_lt_top v
      (hv.mono_measure (Measure.restrict_mono (prod_mono_right (subset_univ D)) le_rfl)) hv22
  let Gzero : Lp (HsZero d s D →L[ℝ] ℝ) 2
      (volume.restrict (Ioo a b)) := 0
  let kzero : ℝ → Lp ℝ 2 (volume.restrict D) := fun _ => 0
  have hkzero : Integrable kzero (volume.restrict (Ioo a b)) := by
    exact integrable_zero ℝ (Lp ℝ 2 (volume.restrict D)) _
  have hGorder : ∀ᵐ τ ∂volume.restrict (Ioo a b),
      ∀ w : HsZero d s D,
        (0 : Space d → ℝ) ≤ᵐ[volume]
          Hs.toL2 s (w : Hs d s) → Gzero τ w ≤ Gzero τ w := by
    filter_upwards [] with τ
    intro w hw
    exact le_rfl
  have hkorder : ∀ᵐ τ ∂volume.restrict (Ioo a b),
      (kzero τ : Space d → ℝ) ≤ᵐ[volume.restrict D]
        (kzero τ : Space d → ℝ) := by
    filter_upwards [] with τ
    exact Filter.Eventually.of_forall fun x => le_rfl
  have hweakᵤ : ∀ (η : ℝ → ℝ) (hη : ContDiff ℝ ∞ η)
      (hc : HasCompactSupport η), tsupport η ⊆ Ioo a b →
      (∀ x : ℝ, 0 ≤ η x) → ∀ w : HsZero d s D,
        (∀ᵐ x ∂volume.restrict D,
          0 ≤ ((energyTriple hd s hs0 hs1 D hD).inclusion w : Space d → ℝ) x) →
        -(∫ τ in Ioo a b, deriv η τ *
          (energyTriple hd s hs0 hs1 D hD).pivot (hᵤ τ) w) +
          (∫ τ in Ioo a b, η τ * energyForm K τ
            (fun x => u (τ, x)) (energyTestRep w)) ≤
        (∫ τ in Ioo a b, η τ * Gzero τ w) +
          (∫ τ in Ioo a b, η τ * inner ℝ (kzero τ)
            (HsZero.toL2Domain s D w)) +
          (∫ τ in Ioo a b, η τ *
            ∫ x in D, fᵤ (τ, x) * energyTestRep w x) := by
    intro η hη hc hηI hηnonneg w hw
    have hTensor := weakSubsolution_tensor_pivot_inequality hd hs0 hs1
      hWeakᵤ hᵤ hᵤtrace w hw η hη hc hηI hηnonneg
    have hzero := zeroPublicOrderTensorSources_eqzero s D a b η w
    calc
      _ ≤ ∫ τ in Ioo a b, η τ *
          ∫ x in D, fᵤ (τ, x) * energyTestRep w x := hTensor
      _ = (∫ τ in Ioo a b, η τ * Gzero τ w) +
          (∫ τ in Ioo a b, η τ * inner ℝ (kzero τ)
            (HsZero.toL2Domain s D w)) +
          (∫ τ in Ioo a b, η τ *
            ∫ x in D, fᵤ (τ, x) * energyTestRep w x) := by
        rw [hzero]
        ring
  have hweakᵥ : ∀ (η : ℝ → ℝ) (hη : ContDiff ℝ ∞ η)
      (hc : HasCompactSupport η), tsupport η ⊆ Ioo a b →
      (∀ x : ℝ, 0 ≤ η x) → ∀ w : HsZero d s D,
        (∀ᵐ x ∂volume.restrict D,
          0 ≤ ((energyTriple hd s hs0 hs1 D hD).inclusion w : Space d → ℝ) x) →
        -(∫ τ in Ioo a b, deriv η τ *
          (energyTriple hd s hs0 hs1 D hD).pivot (hᵥ τ) w) +
          (∫ τ in Ioo a b, η τ * energyForm K τ
            (fun x => v (τ, x)) (energyTestRep w)) ≥
        (∫ τ in Ioo a b, η τ * Gzero τ w) +
          (∫ τ in Ioo a b, η τ * inner ℝ (kzero τ)
            (HsZero.toL2Domain s D w)) +
          (∫ τ in Ioo a b, η τ *
            ∫ x in D, fᵥ (τ, x) * energyTestRep w x) := by
    intro η hη hc hηI hηnonneg w hw
    have hTensor := weakSupersolution_tensor_pivot_inequality hd hs0 hs1
      hWeakᵥ hᵥ hᵥtrace w hw η hη hc hηI hηnonneg
    have hzero := zeroPublicOrderTensorSources_eqzero s D a b η w
    calc
      _ ≥ ∫ τ in Ioo a b, η τ *
          ∫ x in D, fᵥ (τ, x) * energyTestRep w x := hTensor
      _ = (∫ τ in Ioo a b, η τ * Gzero τ w) +
          (∫ τ in Ioo a b, η τ * inner ℝ (kzero τ)
            (HsZero.toL2Domain s D w)) +
          (∫ τ in Ioo a b, η τ *
            ∫ x in D, fᵥ (τ, x) * energyTestRep w x) := by
        rw [hzero]
        ring
  exact orderedPhysical_mixed_sub_sup_comparison
    hd s a b hs0 hs1 hab D hD u v hu hv huL2 hvL2
    huEnergy hvEnergy huTail hvTail hExterior hᵤ hᵥ hᵤcont hᵥcont
    hᵤtrace hᵥtrace hmix q₁ r₁ q₂ r₂ hq₁ hr₁ hq₂ hr₂ hgap₁ hgap₂
    R hR t₀ x₀ hDB hIR fᵤ fᵥ hfᵤ hNᵤ hfᵥ hNᵥ hsourceOrder
    hLambda hKm hK Gzero Gzero kzero kzero hkzero hkzero hGorder hkorder
    hInitial hweakᵤ hweakᵥ

end MathLeanDirichletHeatKernelBounds.Internal.Variational
