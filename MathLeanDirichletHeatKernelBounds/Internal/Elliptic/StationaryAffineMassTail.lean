/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.ParabolicChangeOfVariables
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.ZeroExteriorSpace
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.EnergyTailScaling
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.HsAffineTransport
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.QuantitativeWeightedTail
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.WholeSpaceWeightedTail

/-! Exact affine mass and tail of an almost everywhere measurable stationary
profile, and the structural bound on its normalized weighted norm. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Metric Set Variational
open scoped ENNReal

/-- The ball mass has its exact Jacobian and the ordinary tail keeps its
normalization under the affine pullback of an a.e. measurable profile. -/
theorem stationary_mass_tail_comp_spatialAffine
    {d : ℕ} (hd : 0 < d) {s : ℝ} (hs : 0 < s)
    (v : Space d → ℝ) (hv : AEMeasurable v volume)
    (x₀ : Space d) (R : ℝ) (hR : 0 < R) (O : Space d ≃ₗᵢ[ℝ] Space d)
    (r : ℝ) (hr : 0 < r) :
    let A := spatialAffine x₀ R hR O
    (∫ y in ball (0 : Space d) r, |v (A y)|) =
      (R ^ d)⁻¹ * (∫ y in ball x₀ (R * r), |v y|) ∧
    tail s r 0 (fun z : SpaceTime d => v (A z.2)) 0 =
      tail s (R * r) x₀ (fun z : SpaceTime d => v z.2) 0 := by
  intro A
  let w := hv.mk v
  have hw : Measurable w := hv.measurable_mk
  have he : v =ᵐ[volume] w := hv.ae_eq_mk
  have hA₀ : A 0 = x₀ := by simp [A, spatialAffine_apply]
  have hPull : (fun x => v (A x)) =ᵐ[volume] (fun x => w (A x)) := by
    have h₀ : v =ᵐ[volume.restrict (univ : Set (Space d))] w := ae_restrict_of_ae he
    have hEq := spatialAffine_ae_pull x₀ R hR O univ h₀
    simpa only [A, Filter.EventuallyEq, preimage_univ, Measure.restrict_univ] using hEq
  have hPre : A ⁻¹' ball x₀ (R * r) = ball 0 r := by
    have hBall := spatialAffine_preimage_ball x₀ R hR O (0 : Space d) r
    change A ⁻¹' ball (A 0) (R * r) = _ at hBall
    rwa [hA₀] at hBall
  constructor
  · have hLeft : (∫ y in ball (0 : Space d) r, |v (A y)|) =
        ∫ y in ball (0 : Space d) r, |w (A y)| :=
      integral_congr_ae (ae_restrict_of_ae (hPull.fun_comp abs))
    have hRight : (∫ y in ball x₀ (R * r), |v y|) =
        ∫ y in ball x₀ (R * r), |w y| :=
      integral_congr_ae (ae_restrict_of_ae (he.fun_comp abs))
    rw [hLeft, hRight, ← hPre]
    exact spatialAffine_integral_restrict x₀ R hR O _ measurableSet_ball _
      (continuous_abs.measurable.comp hw)
  · rw [tail_congr_ae s r 0 (u := fun z : SpaceTime d => v (A z.2))
      (v := fun z => w (A z.2)) 0 hPull,
      tail_congr_ae s (R * r) x₀ (u := fun z : SpaceTime d => v z.2)
      (v := fun z => w z.2) 0 he]
    have hTail := tail_spatialAffine hd s hs (fun z : SpaceTime d => w z.2)
      (hw.comp measurable_snd) 0 x₀ R hR O 0 (0 : Space d) r hr
    have hClock : timeAffine 0 R s hR 0 = 0 := by simp [timeAffine_apply]
    change tail s r 0 (fun z : SpaceTime d => w (A z.2)) 0 =
      tail s (R * r) (A 0) (fun z : SpaceTime d => w z.2) (timeAffine 0 R s hR 0) at hTail
    rwa [hA₀, hClock] at hTail

/-- A single constant bounds the normalized weighted norm by the two
physical data terms of the replacement's ordinary mass-tail excess. -/
theorem stationary_normalized_weightedTail_le_physical_mass_tail_exists
    {d : ℕ} (hd : 0 < d) {s : ℝ} (hs : 0 < s) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ v : Space d → ℝ, MemHs s v →
      ∀ (x₀ : Space d) (R : ℝ) (hR : 0 < R) (O : Space d ≃ₗᵢ[ℝ] Space d),
        (weightedTailNorm s (fun x => v (spatialAffine x₀ R hR O x))).toReal ≤
          C * ((R ^ d)⁻¹ * (∫ y in ball x₀ R, |v y|) +
            (tail s R x₀ (fun z : SpaceTime d => v z.2) 0).toReal) := by
  obtain ⟨A, hA, hNorm⟩ := weighted_tail_local_mass_and_tail_comparisons_exists hd hs
  obtain ⟨P, _, hWeighted⟩ := weightedTailNorm_le_of_memLp_two hd hs
  let C := max 1 A
  refine ⟨C, le_max_left _ _, ?_⟩
  intro v hv x₀ R hR O
  let w : Space d → ℝ := fun x => v (spatialAffine x₀ R hR O x)
  have hw : MemHs s w := by simpa only [w, one_mul] using hv.comp_spatialAffine s 1 x₀ R hR O
  have hFinite := (hWeighted w hw.1).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hw.1.eLpNorm_lt_top)
  have hBound := (hNorm w hw.1.aemeasurable hFinite).2.2 0 (by simp) 1 one_pos le_rfl
  have hW := hBound.2.2
  obtain ⟨hL1, hTail⟩ := stationary_mass_tail_comp_spatialAffine hd hs v hv.1.aemeasurable
    x₀ R hR O 1 one_pos
  change (∫ y in ball (0 : Space d) 1, |w y|) =
    (R ^ d)⁻¹ * (∫ y in ball x₀ (R * 1), |v y|) at hL1
  change tail s 1 0 (fun z : SpaceTime d => w z.2) 0 = _ at hTail
  rw [hL1, hTail, Real.one_rpow, mul_one, mul_one] at hW
  have hL : 0 ≤ (R ^ d)⁻¹ * (∫ y in ball x₀ R, |v y|) :=
    mul_nonneg (inv_nonneg.mpr (pow_nonneg hR.le _))
      (setIntegral_nonneg measurableSet_ball fun _ _ => abs_nonneg _)
  have hT : 0 ≤ (tail s R x₀ (fun z : SpaceTime d => v z.2) 0).toReal := ENNReal.toReal_nonneg
  refine hW.trans ?_
  rw [mul_add]
  exact add_le_add (le_mul_of_one_le_left hL (le_max_left _ _))
    (mul_le_mul_of_nonneg_right (le_max_right _ _) hT)

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic
