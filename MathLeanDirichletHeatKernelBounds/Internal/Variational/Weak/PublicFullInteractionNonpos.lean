/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.OrderedSubsolutionNonpos
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.PublicOrder
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.MixedL2Embedding

/-! Nonpositivity for an actual all-admissible-test public subsolution.
The full-interaction helper is used after cutting off beyond a local buffer. -/

@[expose] public section
noncomputable section
namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set Filter
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ContDiff ENNReal InnerProductSpace

private theorem publicNonpos_zeroSources_eqzero {d : ℕ} (s : ℝ)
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

/-- A homogeneous public subsolution with full interaction energy, nonpositive
exterior data and genuine initial trace stays nonpositive at every trace time. -/
theorem weakSubsolution_zero_nonpos_of_fullInteraction
    {d : ℕ} (hd : 0 < d) (s a b : ℝ) (hs0 : 0 < s) (hs1 : s < 1)
    (hab : a < b) (D : Set (Space d))
    {K : Kernel d} (u : SpaceTime d → ℝ)
    (hu : IsWeakSubsolution s K (Ioo a b) D u (fun _ => 0))
    (hfullInteractionEnergy : (∫⁻ τ in Ioo a b,
      fractionalEnergy s D univ (fun x => u (τ, x))) < (∞ : ℝ≥0∞))
    (hExterior : u ≤ᵐ[(volume : Measure (SpaceTime d)).restrict
      (Ioo a b ×ˢ Dᶜ)] 0)
    (h : ℝ → Lp ℝ 2 (volume.restrict D))
    (hcont : ContinuousOn h (Icc a b))
    (htrace : ∀ᵐ τ ∂(volume.restrict (Ioo a b)),
      (h τ : Space d → ℝ) =ᵐ[volume.restrict D]
        (fun x => u (τ, x)))
    (hInitial : (h a : Space d → ℝ) ≤ᵐ[volume.restrict D]
      0)
    {Lambda : ℝ} (hLambda : 0 ≤ Lambda)
    (hKm : Measurable (fun z : ℝ × Space d × Space d =>
      K z.1 z.2.1 z.2.2))
    (hK : ∀ t x y, x ≠ y →
      K t x y ≤ ENNReal.ofReal
        (Lambda / ‖x - y‖ ^ ((d : ℝ) + 2 * s))) :
    (∀ t ∈ Icc a b,
      (h t : Space d → ℝ) ≤ᵐ[volume.restrict D] 0) ∧
      u ≤ᵐ[(volume : Measure (SpaceTime d)).restrict
        (Ioo a b ×ˢ D)] 0 := by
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
  apply orderedPhysical_dualL1_nonpos_of_tensor_inequality
    hd s a b hs0 hs1 hab D hD u huMeas huL2 hfullInteractionEnergy huTail
    hExterior h hcont htrace hLambda hKm hK Gzero kzero hkzero hGnonpos
    hk_nonpos hInitial
  intro η hη hc hηI hηnonneg w hw
  have ht := weakSubsolution_tensor_pivot_inequality hd hs0 hs1
    hu h htrace w hw η hη hc hηI hηnonneg
  have hzero := publicNonpos_zeroSources_eqzero s D a b η w
  change _ ≤ (∫ τ in Ioo a b, η τ *
      ((0 : Lp (HsZero d s D →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b))) τ) w) +
    (∫ τ in Ioo a b, η τ * inner ℝ (0 : Lp ℝ 2 (volume.restrict D))
      (HsZero.toL2Domain s D w))
  rw [hzero]
  simpa only [zero_mul, integral_zero, mul_zero] using ht

end MathLeanDirichletHeatKernelBounds.Internal.Variational
