/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Interior.IntegratedRetainedTail
public import MathLeanDirichletHeatKernelBounds.Internal.Interior.OriginalHalfPowerTimeBound
import MathLeanDirichletHeatKernelBounds.Internal.Interior.ReciprocalTailClearing
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.MixedL2Embedding
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The positive half-power spacetime mass controls the unweighted tail for every positive
regularization parameter. See `Kassmann2024-v2-main.tex`, lines 877–896. -/

public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open MeasureTheory Set Filter
open MathLeanDirichletHeatKernelBounds.Internal
open MathLeanDirichletHeatKernelBounds.Internal.Variational
open scoped ENNReal NNReal Topology Interval

/-- All five positive constants are selected before geometry, kernels,
solutions, extended tail exponents and regularization. The original tail is
integrable, and its middle-half integral is bounded by the square of the raw
regularized half-power mass on the outer cylinder. -/
theorem publicWeak_original_tail_le_half_mass_sq
    {d : ℕ} (hd : 0 < d) {s lambda Lambda : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1)
    (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda) :
    ∃ ctData : ℝ, 0 < ctData ∧ ∃ ctail : ℝ, 0 < ctail ∧
      ∃ ctTime : ℝ, 0 < ctTime ∧ ∃ chData : ℝ, 0 < chData ∧
      ∃ chTime : ℝ, 0 < chTime ∧
      ∀ (x₀ : Space d) (rparent : ℝ), 0 < rparent →
      ∀ R : ℝ, 0 < R → R ≤ rparent / 4 →
      ∀ a b : ℝ, a < b → ∀ K : Kernel d,
      IsEllipticKernel s lambda Lambda K → ∀ u : SpaceTime d → ℝ,
      IsWeakSolution s K (Ioo a b) (Metric.ball x₀ (16 * rparent / 7)) u 0 →
      ∀ pTail : ℝ≥0∞, 2 ≤ pTail →
      tailTimeNorm pTail (Ioo a b) s (8 * rparent / 7) x₀ u < ∞ →
      (∀ᵐ z ∂volume.restrict (Ioo a b ×ˢ (univ : Set (Space d))), 0 ≤ u z) →
      ∀ ε : ℝ, 0 < ε →
      Integrable (fun t => (tail s R x₀ u t).toReal)
        (volume.restrict (Ioo a b)) ∧
      (∫ t in Ioo (a + (b - a) / 4) (a + 3 * (b - a) / 4),
        (tail s R x₀ u t).toReal) ≤
        ((((8 * ctTime / (b - a) + ctData * R ^ (-2 * s)) /
            (ctail * R ^ (-2 * s))) *
          (chTime / (b - a) + chData * R ^ (-2 * s))) /
          ((volume : Measure (Space d)).real (Metric.ball x₀ (R / 2))) ^ 2) *
        (∫ t in Ioo a b, ∫ x in Metric.ball x₀ (2 * R),
          (u (t, x) + ε) ^ (1 / 2 : ℝ)) ^ 2 := by
  obtain ⟨ctData, hctData, ctail, hctail, ctTime, hctTime, hretained⟩ :=
    publicWeak_original_integrated_retained_tail hd hs0 hs1 hlambda hLambda
  obtain ⟨chData, hchData, chTime, hchTime, hhalf⟩ :=
    publicWeak_original_half_power_time_bound hd hs0 hs1 hlambda hLambda
  refine ⟨ctData, hctData, ctail, hctail, ctTime, hctTime,
    chData, hchData, chTime, hchTime, ?_⟩
  intro x₀ rparent hrparent R hR hRparent a b hab K hK u hu pTail hpTail hTail hu0 ε hε
  obtain ⟨hTA, hL⟩ := hretained x₀ rparent hrparent R hR hRparent
    a b hab K hK u hu pTail hpTail hTail hu0 ε hε
  obtain ⟨_hMassInt, hBbound⟩ := hhalf x₀ rparent hrparent R hR hRparent
    a b hab K hK u hu pTail hpTail hTail hu0 ε hε
  let I : Set ℝ := Ioo a b
  let J : Set ℝ := Ioo (a + (b - a) / 4) (a + 3 * (b - a) / 4)
  let μ : Measure ℝ := volume.restrict I
  let Q : Set (Space d) := Metric.ball x₀ (R / 2)
  let P : Set (Space d) := Metric.ball x₀ (16 * rparent / 7)
  let ν : Measure (Space d) := volume.restrict Q
  let T : ℝ → ℝ := fun t => (tail s R x₀ u t).toReal
  let A : ℝ → ℝ := fun t => ∫ x in Q, (u (t, x) + ε) ^ (-1 / 2 : ℝ)
  let B : ℝ → ℝ := fun t => ∫ x in Q, (u (t, x) + ε) ^ (1 / 2 : ℝ)
  let m : ℝ := (volume : Measure (Space d)).real Q
  let M : ℝ := ∫ t in I, ∫ x in Metric.ball x₀ (2 * R),
    (u (t, x) + ε) ^ (1 / 2 : ℝ)
  let coefTail : ℝ := (8 * ctTime / (b - a) + ctData * R ^ (-2 * s)) /
    (ctail * R ^ (-2 * s))
  let coefHalf : ℝ := chTime / (b - a) + chData * R ^ (-2 * s)
  have hJI : J ⊆ I := by
    intro t ht
    constructor <;> dsimp only [J] at ht <;> linarith only [ht.1, ht.2, hab]
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have hm : 0 < m := by
    exact ENNReal.toReal_pos
      (ne_of_gt (Metric.measure_ball_pos volume x₀ (by linarith only [hR])))
      measure_ball_lt_top.ne
  have hcoefHalf : 0 ≤ coefHalf := by
    exact add_nonneg (div_nonneg hchTime.le (sub_pos.mpr hab).le)
      (mul_nonneg hchData.le (Real.rpow_nonneg hR.le _))
  have huNonnegSlices : ∀ᵐ t ∂μ, ∀ᵐ x ∂volume, 0 ≤ u (t, x) := by
    simpa only [Measure.restrict_univ] using ae_slices_of_ae_spacetime_restrict hu0
  have hM : 0 ≤ M := by
    apply integral_nonneg_of_ae
    filter_upwards [huNonnegSlices] with t ht
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_of_ae ht] with x hx
    exact Real.rpow_nonneg (add_nonneg hx hε.le) _
  -- Slice the actual local mixed-L2 field of the original weak solution.
  have hQP : Q ⊆ P := by
    intro x hx
    have hx' : dist x x₀ < R / 2 := hx
    change dist x x₀ < 16 * rparent / 7
    linarith only [hx', hRparent, hrparent]
  have hum : AEStronglyMeasurable u
      (volume.restrict (I ×ˢ (univ : Set (Space d)))) := hu.2.2.2.1
  have humP : AEStronglyMeasurable u (volume.restrict (I ×ˢ P)) :=
    hum.mono_measure (Measure.restrict_mono (prod_mono_right (subset_univ P)) le_rfl)
  have huL2P : MemLp u 2 (volume.restrict (I ×ˢ P)) :=
    memLp_two_of_finite_mixedLpNorm 2 2 le_rfl le_rfl I measure_Ioo_lt_top
      P measure_ball_lt_top u humP hu.2.2.2.2.2.2.1
  have huL2 : MemLp u 2 (μ.prod ν) := by
    rw [← spacetime_restrict_eq_prod I Q]
    exact huL2P.mono_measure (Measure.restrict_mono (prod_mono_right hQP) le_rfl)
  have huSq : Integrable (fun z => u z ^ 2) (μ.prod ν) := by
    simpa only [Real.norm_eq_abs, sq_abs] using
      huL2.integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)
  have huSlices : ∀ᵐ t ∂μ, MemLp (fun x => u (t, x)) 2 ν := by
    filter_upwards [huSq.prod_right_ae, huL2.aestronglyMeasurable.prodMk_left]
      with t hsq hmeas
    exact (memLp_two_iff_integrable_sq hmeas).2 hsq
  have hproductI : ∀ᵐ t ∂μ, m ^ 2 ≤ A t * B t := by
    filter_upwards [huSlices, huNonnegSlices] with t ht ht0
    have hj := (regularized_half_moments_product (fun x => u (t, x)) ht
      (ae_restrict_of_ae ht0) ε hε).2.2
    simpa only [ν, m, A, B, measureReal_restrict_apply_univ,
      show -(1 / 2 : ℝ) = -1 / 2 by norm_num] using hj
  have hA0I : 0 ≤ᵐ[μ] A := by
    filter_upwards [huNonnegSlices] with t ht
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_of_ae ht] with x hx
    exact Real.rpow_nonneg (add_nonneg hx hε.le) _
  have hB0I : 0 ≤ᵐ[μ] B := by
    filter_upwards [huNonnegSlices] with t ht
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_of_ae ht] with x hx
    exact Real.rpow_nonneg (add_nonneg hx hε.le) _
  -- Original extended-tail relocation gives real-tail integrability even
  -- when the prescribed time exponent is infinity.
  have hp1 : (1 : ℝ≥0∞) ≤ pTail := (by norm_num : (1 : ℝ≥0∞) ≤ 2).trans hpTail
  have hp0 : pTail ≠ 0 := ne_of_gt
    (lt_of_lt_of_le (by norm_num : (0 : ℝ≥0∞) < 2) hpTail)
  have hTailR : tailTimeNorm pTail I s R x₀ u < ∞ := by
    apply publicWeak_physical_ordinaryTailTimeNorm_lt_top hd hs0 x₀
      (16 * rparent / 7) (by positivity) K u 0 hu pTail hp1
      (by simpa only [show (16 * rparent / 7) / 2 = 8 * rparent / 7 by ring] using hTail)
      x₀ R hR
  have hFnorm : eLpNorm (fun t => tail s R x₀ u t) pTail μ < ∞ := hTailR
  have hTlp : MemLp T pTail μ := by
    rw [memLp_iff_eLpNorm_of_ne_zero hp0]
    rw [eLpNorm_toReal_of_lt_top μ pTail hp0 _ hFnorm]
    exact hFnorm
  have hTint : Integrable T μ := MemLp.integrable hp1 hTlp
  have hBJ : B ≤ᵐ[volume.restrict J] fun _ => coefHalf * M := by
    filter_upwards [hBbound] with t ht
    exact ht.2
  have hclear := integrable_and_integral_le_of_product_bounds
    (μ := volume.restrict J) T A B (m ^ 2) (coefHalf * M) (coefTail * M)
    (sq_pos_of_pos hm) (mul_nonneg hcoefHalf hM)
    (Filter.Eventually.of_forall fun t => ENNReal.toReal_nonneg)
    (ae_restrict_of_ae_restrict_of_subset hJI hA0I)
    (ae_restrict_of_ae_restrict_of_subset hJI hB0I)
    (ae_restrict_of_ae_restrict_of_subset hJI hproductI) hBJ
    (hTint.mono_measure (Measure.restrict_mono hJI le_rfl)).aestronglyMeasurable
    (hTA.mono_measure (Measure.restrict_mono hJI le_rfl)) hL
  refine ⟨hTint, ?_⟩
  change (∫ t in J, T t) ≤ (coefTail * coefHalf / m ^ 2) * M ^ 2
  calc
    (∫ t in J, T t) ≤ ((coefHalf * M) / m ^ 2) * (coefTail * M) := hclear.2
    _ = (coefTail * coefHalf / m ^ 2) * M ^ 2 := by ring

end MathLeanDirichletHeatKernelBounds.Internal.Interior

end
