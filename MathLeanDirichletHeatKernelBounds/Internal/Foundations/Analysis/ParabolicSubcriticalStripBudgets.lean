/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.TailDecomposition
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.MixedNorms
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.SubcriticalGrowthWeightedTail
import Mathlib.Tactic.Ring

/-! Constant bounds for the literal mixed norms, and tail bounds from
uniform subcritical space growth on a finite time strip. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open Filter MeasureTheory Metric Set
open scoped ENNReal

/-- A bound on the original product measure controls the mixed norm
by the norm of the corresponding constant on the same factors. -/
theorem mixedLpNorm_le_const_of_ae_bound
    {d : ℕ} (q r : ℝ≥0∞) (I : Set ℝ) (D : Set (Space d)) {u : SpaceTime d → ℝ}
    (hu : AEStronglyMeasurable u (volume.restrict (I ×ˢ D))) (M : ℝ)
    (hBound : ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict (I ×ˢ D), |u z| ≤ M) :
    mixedLpNorm q r I D u ≤ mixedLpNorm q r I D (fun _ => M) := by
  let μ := (volume : Measure ℝ).restrict I
  let ν := (volume : Measure (Space d)).restrict D
  let W (t : ℝ) := eLpNorm (fun x => u (t, x)) r ν
  have hF := hu
  rw [spacetime_restrict_eq_prod] at hF
  have hSlice := ae_slices_of_ae_spacetime_restrict hBound
  have hLe : ∀ᵐ t ∂μ, W t ≤ eLpNorm (fun _ : Space d => M) r ν := by
    filter_upwards [hF.prodMk_left, hSlice] with t ht hb
    exact eLpNorm_mono_ae_real ht (by simpa only [Real.norm_eq_abs] using hb)
  have hW : AEMeasurable W μ := by
    let v := hu.mk u
    have hv : AEMeasurable (fun t => eLpNorm (fun x => v (t, x)) r ν) μ :=
      (measurable_spatial_eLpNorm r D v hu.measurable_mk).aemeasurable
    apply hv.congr
    filter_upwards [ae_slices_of_ae_spacetime_restrict hu.ae_eq_mk] with t ht
    exact (eLpNorm_congr_ae ht).symm
  change eLpNorm W q μ ≤ eLpNorm (fun _ : ℝ => eLpNorm (fun _ : Space d => M) r ν) q μ
  exact eLpNorm_mono_eNorm_ae hW.aestronglyMeasurable
    (by simpa only [eNorm_eq_self] using hLe)

/-- Both the full weighted tail and the time norm of every fixed ordinary
tail are uniformly finite on a finite time strip. Constants are fixed
before the function, using only its common growth envelope. -/
theorem parabolic_subcritical_strip_tail_budgets_exists
    {d : ℕ} (hd : 0 < d) {s γ G : ℝ} (hs : 0 < s)
    (hγ : 0 ≤ γ) (hγ₂ : γ < 2 * s) (hG : 0 ≤ G)
    (I : Set ℝ) (hI : (volume : Measure ℝ) I < ⊤)
    (x₀ : Space d) (R : ℝ) (hR : 0 < R) (p : ℝ≥0∞) :
    ∃ A B : ℝ≥0∞, A < ⊤ ∧ B < ⊤ ∧
      ∀ (u : SpaceTime d → ℝ),
      AEStronglyMeasurable u (volume.restrict (I ×ˢ univ)) →
      (∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict (I ×ˢ univ),
        |u z| ≤ G * (1 + ‖z.2‖ ^ γ)) →
      (∀ᵐ t ∂(volume : Measure ℝ).restrict I,
        weightedTailNorm s (fun x => u (t, x)) ≤ A) ∧
      (∫⁻ t in I, weightedTailNorm s (fun x => u (t, x))) < ⊤ ∧
      tailTimeNorm p I s R x₀ u ≤ B := by
  let V (x : Space d) := (2 * G) * (1 + ‖x‖) ^ γ
  let v : SpaceTime d → ℝ := fun z => V z.2
  let A := weightedTailNorm s V
  let L := tail s R x₀ v 0
  let μ := (volume : Measure ℝ).restrict I
  let B := eLpNorm (fun _ : ℝ => L) p μ
  have hVNonneg (x : Space d) : 0 ≤ V x := by dsimp only [V]; positivity
  have hVm : Measurable V := by dsimp only [V]; fun_prop
  have hA : A < ⊤ := weightedTailNorm_lt_top_of_ae_subcritical_growth hd s γ (2 * G)
    hs hγ hγ₂ (by positivity) hVm.aemeasurable
      (Eventually.of_forall fun x => le_of_eq (abs_of_nonneg (hVNonneg x)))
  have hL : L < ⊤ := tail_lt_top_of_weightedTailNorm_lt_top hd s hs hA x₀ R hR
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hI.ne
  have hB : B < ⊤ := (memLp_const_eNorm (by simpa only [eNorm_eq_self] using hL.ne)).eLpNorm_lt_top
  refine ⟨A, B, hA, hB, ?_⟩
  intro u hu hHeight
  have hSize : ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict (I ×ˢ univ), |u z| ≤ V z.2 := by
    filter_upwards [hHeight] with z hz
    have hOne := Real.one_le_rpow (le_add_of_nonneg_right (norm_nonneg z.2)) hγ
    have hPow := Real.rpow_le_rpow (norm_nonneg z.2)
      (le_add_of_nonneg_left (zero_le_one : (0 : ℝ) ≤ 1)) hγ
    calc
      _ ≤ G * (1 + ‖z.2‖ ^ γ) := hz
      _ ≤ G * ((1 + ‖z.2‖) ^ γ + (1 + ‖z.2‖) ^ γ) :=
        mul_le_mul_of_nonneg_left (add_le_add hOne hPow) hG
      _ = _ := by dsimp only [V]; ring
  have hSpatial : ∀ᵐ t ∂μ, ∀ᵐ x : Space d, |u (t, x)| ≤ |V x| := by
    have h := ae_slices_of_ae_spacetime_restrict hSize
    rw [Measure.restrict_univ] at h
    filter_upwards [h] with t ht
    exact ht.mono fun x hx => hx.trans (le_abs_self _)
  have hWeight : ∀ᵐ t ∂μ, weightedTailNorm s (fun x => u (t, x)) ≤ A := by
    filter_upwards [hSpatial] with t ht
    unfold weightedTailNorm
    apply lintegral_mono_ae
    filter_upwards [ht] with x hx
    exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hx (by positivity))
  have hTail : ∀ᵐ t ∂μ, tail s R x₀ u t ≤ L := by
    filter_upwards [hSpatial] with t ht
    unfold tail
    apply mul_le_mul_of_nonneg_left _ bot_le
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_of_ae (s := (ball x₀ R)ᶜ) ht] with x hx
    exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hx (by positivity))
  have hTailMeas : AEStronglyMeasurable (fun t => tail s R x₀ u t) μ := by
    apply AEMeasurable.aestronglyMeasurable
    apply (measurable_tail_time s R x₀ hu.measurable_mk).aemeasurable.restrict.congr
    have h := ae_slices_of_ae_spacetime_restrict hu.ae_eq_mk
    rw [Measure.restrict_univ] at h
    filter_upwards [h] with t ht
    exact (tail_congr_ae s R x₀ t ht).symm
  refine ⟨hWeight, ?_, ?_⟩
  · exact (lintegral_mono_ae hWeight).trans_lt
      (by rw [lintegral_const, Measure.restrict_apply_univ]; exact ENNReal.mul_lt_top hA hI)
  · exact eLpNorm_mono_eNorm_ae hTailMeas (by simpa only [eNorm_eq_self] using hTail)

end MathLeanDirichletHeatKernelBounds.Internal
