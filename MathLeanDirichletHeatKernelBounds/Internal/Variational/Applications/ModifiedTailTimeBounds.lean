/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications.FrozenLocalDataTails
import MathLeanDirichletHeatKernelBounds.Internal.Interior.ConstantTailFormula

/-! Exact essential time bounds for the original modified tails. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications

open Filter MeasureTheory Metric Set
open scoped ENNReal

/-- The extended time supremum of the original modified tail agrees with
its almost-everywhere bounds on the same time carrier. -/
theorem modifiedTailTimeNorm_top_le_iff_ae
    {d : ℕ} (s σ R : ℝ) (I : Set ℝ) (B : Set (Space d)) (x₀ : Space d)
    (u : SpaceTime d → ℝ) (hu : AEStronglyMeasurable u (volume.restrict (I ×ˢ univ)))
    (T : ℝ≥0∞) :
    modifiedTailTimeNorm ∞ I s σ B R x₀ u ≤ T ↔
      ∀ᵐ t ∂volume.restrict I, modifiedTail s σ B R x₀ u t ≤ T := by
  let v := hu.mk u
  have hv : Measurable v := hu.measurable_mk
  have he : (fun t => modifiedTail s σ B R x₀ u t) =ᵐ[volume.restrict I]
      (fun t => modifiedTail s σ B R x₀ v t) := by
    filter_upwards [ae_slices_of_ae_spacetime_restrict hu.ae_eq_mk] with t ht
    have ht' : (fun x => u (t, x)) =ᵐ[volume] (fun x => v (t, x)) := by
      change ∀ᵐ x : Space d ∂volume, u (t, x) = v (t, x)
      simpa only [Measure.restrict_univ] using ht
    exact modifiedTail_congr_ae s σ B R x₀ t ht'
  have hMeas : AEStronglyMeasurable (fun t => modifiedTail s σ B R x₀ u t) (volume.restrict I) :=
    (measurable_modifiedTail_time s σ B R x₀ hv).aestronglyMeasurable.congr he.symm
  rw [modifiedTailTimeNorm, eLpNorm_exponent_top hMeas]
  constructor
  · intro h
    have hb := ae_le_eLpNormEssSup (f := fun t => modifiedTail s σ B R x₀ u t)
      (μ := volume.restrict I)
    simpa only [eNorm_eq_self] using hb.mono fun t ht => ht.trans h
  · intro h
    exact eLpNormEssSup_le_of_ae_eNorm_bound (by simpa only [eNorm_eq_self] using h)

/-- Almost-everywhere bounds on a scaled modified tail give the same
real bound on its finite essential supremum. -/
theorem modifiedTailTimeNorm_top_mul_le_of_ae
    {d : ℕ} (s σ R : ℝ) (I : Set ℝ) (B : Set (Space d)) (x₀ : Space d)
    (u : SpaceTime d → ℝ) (hu : AEStronglyMeasurable u (volume.restrict (I ×ˢ univ)))
    {A W : ℝ} (hA : 0 ≤ A) (hW : 0 < W)
    (h : ∀ᵐ t ∂volume.restrict I,
      ENNReal.ofReal W * modifiedTail s σ B R x₀ u t ≤ ENNReal.ofReal A) :
    modifiedTailTimeNorm ∞ I s σ B R x₀ u < ∞ ∧
      W * (modifiedTailTimeNorm ∞ I s σ B R x₀ u).toReal ≤ A := by
  let c := ENNReal.ofReal W
  have hc : c ≠ 0 := (ENNReal.ofReal_pos.mpr hW).ne'
  have hcTop : c ≠ ∞ := ENNReal.ofReal_ne_top
  let N := modifiedTailTimeNorm ∞ I s σ B R x₀ u
  have hb : N ≤ c⁻¹ * ENNReal.ofReal A := by
    apply (modifiedTailTimeNorm_top_le_iff_ae s σ R I B x₀ u hu _).2
    filter_upwards [h] with t ht
    have he := mul_le_mul_of_nonneg_left ht (show 0 ≤ c⁻¹ from bot_le)
    change c⁻¹ * (c * modifiedTail s σ B R x₀ u t) ≤ _ at he
    rwa [← mul_assoc, ENNReal.inv_mul_cancel hc hcTop, one_mul] at he
  have hN : N < ∞ := lt_of_le_of_lt hb
    (ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr (ENNReal.ofReal_pos.mpr hW))
      ENNReal.ofReal_lt_top)
  have hProd := mul_le_mul_of_nonneg_left hb (show 0 ≤ c from bot_le)
  rw [← mul_assoc, ENNReal.mul_inv_cancel hc hcTop, one_mul] at hProd
  refine ⟨hN, ?_⟩
  have he := ENNReal.toReal_mono ENNReal.ofReal_ne_top hProd
  simpa only [ENNReal.toReal_mul, c, ENNReal.toReal_ofReal hW.le, ENNReal.toReal_ofReal hA] using he

/-- The modified tail at any positive radius is finite in time whenever
the original data are essentially bounded on the spatial cutoff. -/
theorem modifiedTailTimeNorm_top_le_of_local_height
    {d : ℕ} (hd : 0 < d) {s σ R M : ℝ}
    (hσ : σ < 2 * s) (hR : 0 < R) (hM : 0 ≤ M)
    (I : Set ℝ) (B : Set (Space d)) (hB : MeasurableSet B) (x₀ : Space d)
    (u : SpaceTime d → ℝ) (hu : AEStronglyMeasurable u (volume.restrict (I ×ˢ univ)))
    (hBound : ∀ᵐ z ∂volume.restrict (I ×ˢ B), |u z| ≤ M) :
    modifiedTailTimeNorm ∞ I s σ B R x₀ u ≤
      ENNReal.ofReal (M * ((d : ℝ) * (volume : Measure (Space d)).real (ball 0 1) / (2 *
        s - σ))) := by
  let k := s - σ / 2
  have hk : 0 < k := by dsimp only [k]; linarith
  apply (modifiedTailTimeNorm_top_le_iff_ae s σ R I B x₀ u hu _).2
  filter_upwards [ae_slices_of_ae_spacetime_restrict hBound] with t ht
  have hComp : modifiedTail s σ B R x₀ u t ≤
      modifiedTail s σ B R x₀ (fun _ => M) t := by
    unfold modifiedTail
    apply mul_le_mul_of_nonneg_left _ bot_le
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (sdiff_subset : B \ ball x₀ R ⊆ B) ht]
      with x hx
    apply ENNReal.ofReal_le_ofReal
    exact mul_le_mul_of_nonneg_right (hx.trans_eq (abs_of_nonneg hM).symm) (by positivity)
  refine hComp.trans ?_
  rw [modifiedTail_eq_cutoff_ordinaryTail s σ B hB]
  change tail k R x₀ (fun z => B.indicator (fun _ => M) z.2) t ≤ _
  have hMono : tail k R x₀ (fun z => B.indicator (fun _ => M) z.2) t ≤
      tail k R x₀ (fun _ => M) t := by
    unfold tail
    apply mul_le_mul_of_nonneg_left _ bot_le
    apply lintegral_mono
    intro x
    apply ENNReal.ofReal_le_ofReal
    apply div_le_div_of_nonneg_right _ (by positivity)
    change |B.indicator (fun _ => M) x| ≤ |M|
    by_cases hx : x ∈ B
    · rw [indicator_of_mem hx]
    · rw [indicator_of_notMem hx, abs_zero]
      exact abs_nonneg _
  refine hMono.trans_eq ?_
  rw [tail_const_eq hd hk R hR x₀ M t, abs_of_nonneg hM,
    show 2 * k = 2 * s - σ by dsimp only [k]; ring]

end MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications
