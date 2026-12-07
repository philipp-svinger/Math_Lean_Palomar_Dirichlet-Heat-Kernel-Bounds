/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module
public import MathLeanDirichletHeatKernelBounds.Internal.Interior.InnerFiniteLpFiniteness
public import MathLeanDirichletHeatKernelBounds.Internal.Interior.PhysicalWeakExtendedTailL2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Finiteness of the past quantities in the Harnack estimate. -/

@[expose] public section
noncomputable section
namespace MathLeanDirichletHeatKernelBounds.Internal.Interior
open MeasureTheory Set
open MathLeanDirichletHeatKernelBounds.Internal
open MathLeanDirichletHeatKernelBounds.Internal.Variational
open scoped ENNReal

/-- Genuine qualitative boundedness on a buffered past slab, derived from
original weak energy and extended tail data. No height bound is an input. -/
theorem publicWeak_unit_buffered_past_infty_finite
    {d : ℕ} (hd : 0 < d) {s lambda Lambda : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hds : 2 * s < (d : ℝ))
    (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda)
    (K : Kernel d) (hK : IsEllipticKernel s lambda Lambda K)
    (u : SpaceTime d → ℝ)
    (hu : IsWeakSolution s K (Ioo (-1) 1)
      (Metric.ball (0 : Space d) (16 / 7)) u 0)
    (pTail : ℝ≥0∞) (hpTail : 2 ≤ pTail)
    (htail : tailTimeNorm pTail (Ioo (-1) 1) s (8 / 7) (0 : Space d) u < ∞) :
    eLpNorm u ∞ (volume.restrict
      (Ioo (-3 / 4 : ℝ) (-1 / 4) ×ˢ Metric.ball (0 : Space d) (1 / 2))) < ∞ := by
  have hweak : IsWeakSolution s K (Ioo (-1) 0)
      (Metric.ball (0 : Space d) 1) u 0 :=
    IsWeakSolution.restrict s K _ _ _ _ u 0 hu isOpen_Ioo
      (by intro t ht; exact ⟨ht.1, ht.2.trans (by norm_num)⟩)
      Metric.isOpen_ball (Metric.ball_subset_ball (by norm_num))
  have htailFull : tailTimeNorm 2 (Ioo (-1) 1) s (1 / 2) (0 : Space d) u < ∞ := by
    apply publicWeak_physical_tailTimeNorm_two_lt_top hd hs0 (-1) 1 0 (16 / 7)
      (by norm_num) K u 0 hu pTail hpTail ?_ 0 (1 / 2) (by norm_num)
    simpa only [show (16 / 7 : ℝ) / 2 = 8 / 7 by norm_num] using htail
  have htailPast : tailTimeNorm 2 (Ioo (-1) 0) s (1 / 2) (0 : Space d) u < ∞ := by
    unfold tailTimeNorm at htailFull ⊢
    exact (eLpNorm_mono_measure _ (Measure.restrict_mono
      (by intro t ht; exact ⟨ht.1, ht.2.trans (by norm_num)⟩) le_rfl)).trans_lt htailFull
  have hweakUniv : IsWeakSolution s K (Ioo (-1) 0)
      (univ ∩ Metric.ball (0 : Space d) 1) u 0 := by
    simpa only [univ_inter] using hweak
  have hzero : u =ᵐ[volume.restrict
      (Ioo (-1) 0 ×ˢ (Metric.ball (0 : Space d) 1 \ univ))] 0 := by simp [Filter.EventuallyEq]
  have hsource : mixedLpNorm ∞ ∞ (Ioo (-1) 0)
      (univ ∩ Metric.ball (0 : Space d) 1) (0 : SpaceTime d → ℝ) < ∞ := by
    simp [mixedLpNorm]
  have hg : 2 * s * invExponent (∞ : ℝ≥0∞) +
      (d : ℝ) * invExponent (∞ : ℝ≥0∞) < 2 * s := by
    simp only [invExponent, ENNReal.inv_top, ENNReal.toReal_zero, mul_zero, zero_add]
    positivity
  let b : ℝ := (3 / 4 : ℝ) ^ (1 / (2 * s))
  have hb0 : 0 < b := Real.rpow_pos_of_pos (by norm_num) _
  have hb1 : b < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by positivity)
  let theta : ℝ := (b + 1) / 2
  have htheta0 : 0 < theta := by dsimp only [theta]; positivity
  have htheta1 : theta < 1 := by dsimp only [theta]; linarith only [hb1]
  have hthetaHalf : 1 / 2 < theta := by dsimp only [theta]; linarith only [hb0]
  have hbtheta : b < theta := by dsimp only [theta]; linarith only [hb1]
  have hbpow : b ^ (2 * s) = (3 / 4 : ℝ) := by
    dsimp only [b]
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3 / 4)]
    have he : (1 / (2 * s)) * (2 * s) = 1 := div_mul_cancel₀ 1 (by positivity)
    rw [he, Real.rpow_one]
  have hthetapow : 3 / 4 < theta ^ (2 * s) := by
    rw [← hbpow]
    exact Real.rpow_lt_rpow hb0.le hbtheta (by positivity)
  have hfinite := publicWeak_finiteLp_tail_unit_theta_finite hd hs0 hs1 hds
    ∞ ∞ 1 1 (by simp) (by simp) hg 2 le_rfl lambda Lambda hlambda hLambda
    univ isOpen_univ K hK u 0 hweakUniv hzero hsource htailPast
    theta htheta0 htheta1
  apply lt_of_le_of_lt (eLpNorm_mono_measure _ (Measure.restrict_mono ?_ le_rfl)) hfinite
  intro z hz
  change z.1 ∈ backwardInterval s 0 theta ∧ z.2 ∈ univ ∩ Metric.ball 0 theta
  refine ⟨⟨?_, ?_⟩, mem_univ _, ?_⟩
  · linarith only [hz.1.1, hthetapow]
  · exact hz.1.2.trans (by norm_num)
  · exact Metric.ball_subset_ball hthetaHalf.le hz.2
end MathLeanDirichletHeatKernelBounds.Internal.Interior
