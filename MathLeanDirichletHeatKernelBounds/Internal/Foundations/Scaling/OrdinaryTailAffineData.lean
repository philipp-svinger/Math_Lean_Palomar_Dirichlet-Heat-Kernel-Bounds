/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.EnergyTailScaling
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.TailDecomposition
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.TailNormComparison

/-! Change of variables for the actual finite-time ordinary tail. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open Filter MeasureTheory Metric Set
open scoped ENNReal

/-- The actual ordinary tail time norm on a physical cylinder changes only
by the time Jacobian. Almost-everywhere measurability on the original time
strip suffices, including for the infinite time exponent. -/
theorem ordinary_tail_time_norm_affine
    {d : ℕ} (hd : 0 < d) {s : ℝ} (hs : 0 < s)
    (p : ℝ≥0∞) (t₀ : ℝ) (x₀ : Space d) {R : ℝ} (hR : 0 < R)
    (O : Space d ≃ₗᵢ[ℝ] Space d) {ρ : ℝ} (hρ : 0 < ρ) (u : SpaceTime d → ℝ) :
    let I := backwardInterval s t₀ R
    let J := Ioo (-1 : ℝ) 0
    let P := spacetimeAffine t₀ x₀ R s hR O
    AEStronglyMeasurable u (volume.restrict (I ×ˢ univ)) →
    tailTimeNorm p J s ρ (0 : Space d) (fun z => u (P z)) =
      ENNReal.ofReal (R ^ (-(2 * s) * invExponent p)) * tailTimeNorm p I s (R * ρ) x₀ u := by
  intro I J P hu
  let A := timeAffine t₀ R s hR
  let X := spatialAffine x₀ R hR O
  let g := hu.mk u
  have hI : A ⁻¹' I = J := timeAffine_preimage_backwardInterval t₀ R s hR
  have hFull : P ⁻¹' (I ×ˢ (univ : Set (Space d))) = J ×ˢ univ := by
    change (A ⁻¹' I) ×ˢ (X ⁻¹' (univ : Set (Space d))) = _
    rw [hI, preimage_univ]
  have hTailEq : ∀ᵐ t ∂volume.restrict I, tail s (R * ρ) x₀ u t = tail s (R * ρ) x₀ g t := by
    filter_upwards [ae_slices_of_ae_spacetime_restrict hu.ae_eq_mk] with t ht
    change (fun x => u (t, x)) =ᵐ[volume.restrict (univ : Set (Space d))]
      (fun x => g (t, x)) at ht
    rw [Measure.restrict_univ] at ht
    exact tail_congr_ae s (R * ρ) x₀ t ht
  have hPull : (fun z => u (P z)) =ᵐ[volume.restrict (J ×ˢ (univ : Set (Space d)))]
      fun z => g (P z) := by
    rw [← hFull]
    exact spacetimeAffine_ae_pull t₀ x₀ R s hR O (I ×ˢ univ) hu.ae_eq_mk
  have hTailPull : ∀ᵐ t ∂volume.restrict J,
      tail s ρ 0 (fun z => u (P z)) t = tail s ρ 0 (fun z => g (P z)) t := by
    filter_upwards [ae_slices_of_ae_spacetime_restrict hPull] with t ht
    change (fun x => u (P (t, x))) =ᵐ[volume.restrict (univ : Set (Space d))]
      (fun x => g (P (t, x))) at ht
    rw [Measure.restrict_univ] at ht
    exact tail_congr_ae s ρ 0 t ht
  have hCenter : X 0 = x₀ := by simp only [X, spatialAffine_apply, map_zero, smul_zero, add_zero]
  have hFormula := tail_time_eLpNorm_spatialAffine hd s hs p I measurableSet_Ioo
    g hu.measurable_mk t₀ x₀ R hR O (0 : Space d) ρ hρ
  change eLpNorm (fun t => tail s ρ 0 (fun z => g (P z)) t) p (volume.restrict (A ⁻¹' I)) =
    ENNReal.ofReal (R ^ (-(2 * s) * invExponent p)) * tailTimeNorm p I s (R * ρ) (X 0) g at hFormula
  rw [hI, hCenter] at hFormula
  unfold tailTimeNorm at hFormula ⊢
  rw [eLpNorm_congr_ae hTailPull, eLpNorm_congr_ae hTailEq]
  exact hFormula

private theorem ordinary_tail_time_norm_one_eq_integral {d : ℕ} {s r : ℝ}
    {I : Set ℝ} {x₀ : Space d} {u : SpaceTime d → ℝ}
    (hfin : ∀ᵐ t ∂volume.restrict I, tail s r x₀ u t < ∞)
    (hInt : Integrable (fun t => (tail s r x₀ u t).toReal) (volume.restrict I)) :
    tailTimeNorm 1 I s r x₀ u = ENNReal.ofReal (∫ t in I, (tail s r x₀ u t).toReal) := by
  rw [← tailTimeNorm_toReal_eq_of_ae_ne_top 1 I s r x₀ u (hfin.mono fun _ ht => ht.ne),
    eLpNorm_one_eq_lintegral_eNorm hInt.aestronglyMeasurable,
    ofReal_integral_eq_lintegral_ofReal hInt (Eventually.of_forall fun _ => ENNReal.toReal_nonneg)]
  exact lintegral_congr fun t => by
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg ENNReal.toReal_nonneg]

/-- The real tail integral scales by the time Jacobian on the backward cylinder. -/
theorem ordinary_tail_time_integral_affine
    {d : ℕ} (hd : 0 < d) {s : ℝ} (hs : 0 < s)
    (t₀ : ℝ) (x₀ : Space d) {R : ℝ} (hR : 0 < R)
    (O : Space d ≃ₗᵢ[ℝ] Space d) {ρ : ℝ} (hρ : 0 < ρ) (u : SpaceTime d → ℝ) :
    let I := backwardInterval s t₀ R
    let J := Ioo (-1 : ℝ) 0
    let P := spacetimeAffine t₀ x₀ R s hR O
    let uUnit : SpaceTime d → ℝ := fun z => u (P z)
    AEStronglyMeasurable u (volume.restrict (I ×ˢ univ)) →
    (∀ᵐ t ∂volume.restrict I, tail s (R * ρ) x₀ u t < ∞) →
    (∀ᵐ t ∂volume.restrict J, tail s ρ 0 uUnit t < ∞) →
    Integrable (fun t => (tail s (R * ρ) x₀ u t).toReal) (volume.restrict I) →
    Integrable (fun t => (tail s ρ 0 uUnit t).toReal) (volume.restrict J) →
    (∫ t in J, (tail s ρ 0 uUnit t).toReal) =
      R ^ (-2 * s) * (∫ t in I, (tail s (R * ρ) x₀ u t).toReal) := by
  intro I J P uUnit hu hFinU hFinUnit hIntU hIntUnit
  have h := ordinary_tail_time_norm_affine hd hs 1 t₀ x₀ hR O hρ u hu
  rw [invExponent_one, mul_one, ordinary_tail_time_norm_one_eq_integral hFinU hIntU,
    ordinary_tail_time_norm_one_eq_integral hFinUnit hIntUnit] at h
  have hU : 0 ≤ ∫ t in I, (tail s (R * ρ) x₀ u t).toReal :=
    integral_nonneg (fun _ => ENNReal.toReal_nonneg)
  have hUnit : 0 ≤ ∫ t in J, (tail s ρ 0 uUnit t).toReal :=
    integral_nonneg (fun _ => ENNReal.toReal_nonneg)
  simpa only [neg_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.rpow_nonneg hR.le _),
    ENNReal.toReal_ofReal hU, ENNReal.toReal_ofReal hUnit] using congrArg ENNReal.toReal h

end MathLeanDirichletHeatKernelBounds.Internal

end
