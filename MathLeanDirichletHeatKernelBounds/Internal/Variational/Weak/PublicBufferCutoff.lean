/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.PublicOrder

import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.MixedL2Embedding
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.MixedNorms
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.BufferedInteractionCutoff
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.KernelExteriorOrder
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.InteractionTimePairing

/-! The public-buffer cutoff preserves all nonnegative weak tests when the
original function is nonpositive outside the domain. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set Filter
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ENNReal

private theorem publicBuffer_integral_prod_eq_iterated {d : ℕ}
    {I : Set ℝ} {D : Set (Space d)} {g : SpaceTime d → ℝ}
    (hg : Integrable g (volume.restrict (I ×ˢ D))) :
    (∫ z, g z ∂volume.restrict (I ×ˢ D)) =
      ∫ t in I, ∫ x in D, g (t, x) := by
  rw [spacetime_restrict_eq_prod I D]
  have hgprod : Integrable g ((volume.restrict I).prod (volume.restrict D)) := by
    rw [← spacetime_restrict_eq_prod I D]
    exact hg
  exact integral_prod _ hgprod

/-- Cutting off only beyond a public buffer preserves the literal public
subsolution inequality for every nonnegative admissible test. The cutoff's
finite full interaction energy is derived from the original buffered energy
and interior mixed L² norm; the original function need not have full energy or
global L². -/
theorem weakSubsolution_bufferCutoff {d : ℕ} (hd : 0 < d)
    {a b s Λ : ℝ} (hs : 0 < s) {K : Kernel d}
    (hKm : Measurable
      (fun z : ℝ × Space d × Space d => K z.1 z.2.1 z.2.2))
    (hK : ∀ t x y, x ≠ y →
      K t x y ≤ ENNReal.ofReal (Λ / ‖x - y‖ ^ ((d : ℝ) + 2 * s)))
    (hΛ : 0 ≤ Λ) {D U : Set (Space d)} {u f : SpaceTime d → ℝ}
    (hweak : IsWeakSubsolution s K (Ioo a b) D u f)
    (hU : IsOpen U) (hDU : closure D ⊆ U)
    (hE : (∫⁻ t in Ioo a b,
      fractionalEnergy s D U (fun x => u (t, x))) < ∞)
    (hExterior : u ≤ᵐ[volume.restrict (Ioo a b ×ˢ Dᶜ)] 0) :
    let w := (univ ×ˢ U).indicator u
    IsWeakSubsolution s K (Ioo a b) D w f ∧
      (∫⁻ t in Ioo a b, fractionalEnergy s D univ
        (fun x => w (t, x))) < ∞ := by
  let I : Set ℝ := Ioo a b
  let S : Set (SpaceTime d) := univ ×ˢ U
  let w : SpaceTime d → ℝ := S.indicator u
  change IsWeakSubsolution s K I D w f ∧
    (∫⁻ t in I, fractionalEnergy s D univ (fun x => w (t, x))) < ∞
  rcases hweak with ⟨hI, hD, hbD, hu, hf, hInf, h22, _, htail, htests⟩
  have hDsubset : D ⊆ U := subset_closure.trans hDU
  have hmemD : ∀ᵐ z ∂volume.restrict (I ×ˢ D), z.2 ∈ D := by
    have hset : I ×ˢ D ⊆ (univ : Set ℝ) ×ˢ D :=
      prod_mono (subset_univ I) Subset.rfl
    exact (ae_restrict_of_ae_restrict_of_subset hset
      (ae_restrict_mem (MeasurableSet.univ.prod hD.measurableSet))).mono
        fun _ hz => hz.2
  have hwEqD : w =ᵐ[volume.restrict (I ×ˢ D)] u := by
    filter_upwards [hmemD] with z hz
    have hzS : z ∈ S := ⟨mem_univ _, hDsubset hz⟩
    simp only [w, Set.indicator_of_mem hzS]
  have huD : AEStronglyMeasurable u (volume.restrict (I ×ˢ D)) :=
    hu.mono_measure (Measure.restrict_mono
      (prod_mono_right (subset_univ D)) le_rfl)
  have huL2 : MemLp u 2 (volume.restrict (I ×ˢ D)) :=
    memLp_two_of_finite_mixedLpNorm 2 2 le_rfl le_rfl I measure_Ioo_lt_top
      D hbD.measure_lt_top u huD h22
  have hfull : (∫⁻ t in I, fractionalEnergy s D univ
      (fun x => w (t, x))) < ∞ :=
    bufferCutoff_integratedInteractionEnergy hd hs hD hbD hU hDU
      u hu huL2 hE
  have hS : MeasurableSet S := MeasurableSet.univ.prod hU.measurableSet
  let Φ : SpaceTime d → ℝ := S.indicator (hu.mk u)
  have hΦ : Measurable Φ := hu.measurable_mk.indicator hS
  have hwEqΦ : w =ᵐ[volume.restrict (I ×ˢ univ)] Φ := by
    filter_upwards [hu.ae_eq_mk] with z hz
    by_cases hzS : z ∈ S
    · simpa only [w, Φ, Set.indicator_of_mem hzS] using hz
    · simp only [w, Φ, Set.indicator_of_notMem hzS]
  have hw : AEStronglyMeasurable w (volume.restrict (I ×ˢ univ)) :=
    hΦ.aestronglyMeasurable.congr hwEqΦ.symm
  have htailSlice (t : ℝ) :
      weightedTailNorm s (fun x => w (t, x)) ≤
        weightedTailNorm s (fun x => u (t, x)) := by
    unfold weightedTailNorm
    apply lintegral_mono
    intro x
    dsimp only
    by_cases hx : x ∈ U
    · have hwx : w (t, x) = u (t, x) := by
        simp [w, S, hx]
      rw [hwx]
    · have hwx : w (t, x) = 0 := by
        simp [w, S, hx]
      rw [hwx]
      simp only [abs_zero, zero_div, ENNReal.ofReal_zero]
      exact bot_le
  have htailW : (∫⁻ t in I, weightedTailNorm s
      (fun x => w (t, x))) < ∞ := by
    apply lt_of_le_of_lt _ htail
    exact lintegral_mono fun t => htailSlice t
  refine ⟨?_, hfull⟩
  refine ⟨hI, hD, hbD, hw, hf, ?_, ?_,
    ⟨univ, isOpen_univ, subset_univ _, hfull⟩, htailW, ?_⟩
  · rw [mixedLpNorm_congr_ae ∞ 2 I D hwEqD]
    exact hInf
  · rw [mixedLpNorm_congr_ae 2 2 I D hwEqD]
    exact h22
  · intro φ φt hφ hφnonneg
    have hOriginal := htests φ φt hφ hφnonneg
    have htimeEq : (fun z => w z * φt z) =ᵐ[
        volume.restrict (I ×ˢ D)] (fun z => u z * φt z) := by
      filter_upwards [hwEqD] with z hz
      rw [hz]
    have hWtime : Integrable (fun z => w z * φt z)
        (volume.restrict (I ×ˢ D)) := hOriginal.1.congr htimeEq.symm
    have hWtriple := interaction_fullPair_integrable hD.measurableSet hΛ hKm hK
      hw hφ.1.1.aestronglyMeasurable hfull hφ.2.2.2.2 hφ.2.1
    have hExteriorOrder : u ≤ᵐ[volume.restrict (I ×ˢ Dᶜ)] w := by
      filter_upwards [hExterior] with z hz
      by_cases hzU : z.2 ∈ U
      · have hwz : w z = u z := by simp [w, S, hzU]
        rw [hwz]
      · have hwz : w z = 0 := by simp [w, S, hzU]
        rw [hwz]
        exact hz
    have hformLe := time_energyForm_le_of_exterior_le I hI.measurableSet D
      hD.measurableSet K u w φ hwEqD.symm hExteriorOrder hφnonneg hφ.2.1
      hOriginal.2.2.1 hWtriple
    have htimeIntegralEq :
        (∫ t in I, ∫ x in D, w (t, x) * φt (t, x)) =
          ∫ t in I, ∫ x in D, u (t, x) * φt (t, x) := by
      rw [← publicBuffer_integral_prod_eq_iterated hWtime,
        ← publicBuffer_integral_prod_eq_iterated hOriginal.1]
      exact integral_congr_ae htimeEq
    have hWeakW :
        -(∫ t in I, ∫ x in D, w (t, x) * φt (t, x)) +
          (∫ t in I, energyForm K t (fun x => w (t, x))
            (fun x => φ (t, x))) ≤
        ∫ t in I, ∫ x in D, f (t, x) * φ (t, x) := by
      calc
        _ = -(∫ t in I, ∫ x in D, u (t, x) * φt (t, x)) +
            (∫ t in I, energyForm K t (fun x => w (t, x))
              (fun x => φ (t, x))) := by rw [htimeIntegralEq]
        _ ≤ -(∫ t in I, ∫ x in D, u (t, x) * φt (t, x)) +
            (∫ t in I, energyForm K t (fun x => u (t, x))
              (fun x => φ (t, x))) := add_le_add le_rfl hformLe
        _ ≤ ∫ t in I, ∫ x in D, f (t, x) * φ (t, x) := hOriginal.2.2.2
    exact ⟨hWtime, hOriginal.2.1, hWtriple, hWeakW⟩

end MathLeanDirichletHeatKernelBounds.Internal.Variational
