/- 
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Interior.PersistentHighSetPositivity
public import MathLeanDirichletHeatKernelBounds.Internal.Interior.CubicMeasurePersistence
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.WeakSolutionTransport
import MathLeanDirichletHeatKernelBounds.Internal.Interior.NegativeTailRadius
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Finite extended-tail data give a normalized initial-trace positivity
conclusion by composing cubic persistence with the unit persistent-high-set
positivity estimate. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open MeasureTheory Set
open MathLeanDirichletHeatKernelBounds.Internal
open scoped Topology ENNReal

/-- A positive fraction of one common initial trace yields positivity on the
last inner parabolic subcylinder when the original negative tail is small.
The data-only constants precede the finite extended-tail exponent and all
solution data. -/
theorem publicWeak_finiteLp_unit_initial_highSet_positivity_exists
    {d : ℕ} (hd : 0 < d) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (lambda Lambda : ℝ) (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda) :
    ∃ cTime kappa beta : ℝ,
      0 < cTime ∧ cTime < 1 ∧ 0 < kappa ∧ kappa ≤ 1 / 2 ∧ 2 < beta ∧
      ∀ p : ℝ≥0∞, 2 ≤ p →
      ∀ delta alpha : ℝ, 0 < delta → 0 < alpha → alpha ≤ 1 →
        delta ≤ cTime * alpha ^ 3 →
      ∀ (K : Kernel d), IsEllipticKernel s lambda Lambda K →
      ∀ u : SpaceTime d → ℝ,
        IsWeakSolution s K (Ioo (-delta) 0) (Metric.ball (0 : Space d) 2)
          u (fun _ => 0) →
        tailTimeNorm p (Ioo (-delta) 0) s 1 (0 : Space d) u < ∞ →
        (∀ᵐ z ∂volume.restrict
          (Ioo (-delta) 0 ×ˢ Metric.ball (0 : Space d) 2), 0 ≤ u z) →
        ∃ F : ℝ → Lp ℝ 2
            ((volume : Measure (Space d)).restrict (Metric.ball (0 : Space d) 1)),
          ContinuousOn F (Icc (-delta) 0) ∧
          (∀ᵐ t ∂volume.restrict (Ioo (-delta) 0),
            (F t : Space d → ℝ) =ᵐ[volume.restrict (Metric.ball (0 : Space d) 1)]
              (fun x => u (t, x))) ∧
          (∀ t ∈ Icc (-delta) 0,
            ∀ᵐ x ∂(volume : Measure (Space d)).restrict
                (Metric.ball (0 : Space d) 1),
              0 ≤ (F t : Space d → ℝ) x) ∧
          ∀ M : ℝ, 0 < M →
            (∀ᵐ t ∂volume.restrict (Ioo (-delta) 0),
              tail s 1 (0 : Space d) (fun z => negativePart (u z)) t ≤
                ENNReal.ofReal
                  ((kappa * (alpha / 2) * delta ^ beta) * ((alpha / 16) * M))) →
            alpha * (volume : Measure (Space d)).real
                (Metric.ball (0 : Space d) 1) ≤
              ((volume.restrict (Metric.ball (0 : Space d) 1))
                {x | M ≤ (F (-delta) : Space d → ℝ) x}).toReal →
            ∀ᵐ z ∂volume.restrict
              (Ioo (-delta * (1 / 2 : ℝ) ^ (2 * s)) 0 ×ˢ
                Metric.ball (0 : Space d) (1 / 2)),
              ((kappa * (alpha / 2) * delta ^ beta) * ((alpha / 16) * M)) / 2 ≤
                u z := by
  obtain ⟨cTime, hcTime, hcTime1, hCubic⟩ :=
    publicWeak_cubic_buffered_negative_measure_persistence_exists
      hd hs0 hs1 lambda Lambda hlambda hLambda
  obtain ⟨kappa, beta, hkappa, hkappa1, hbeta, hPositivity⟩ :=
    publicWeak_unit_persistent_highSet_positivity_exists
      hd hs0 hs1 lambda Lambda hlambda hLambda
  refine ⟨cTime, kappa, beta, hcTime, hcTime1, hkappa, hkappa1, hbeta, ?_⟩
  intro p hp delta alpha hdelta halpha halpha1 hlength K hK u hsol htail hNonneg
  have hAlphaSquare : alpha ^ 2 ≤ 1 := by
    have hprod : 0 ≤ (1 - alpha) * (1 + alpha) :=
      mul_nonneg (sub_nonneg.mpr halpha1) (by positivity)
    nlinarith only [hprod]
  have hAlphaCube : alpha ^ 3 ≤ 1 := by
    calc
      alpha ^ 3 = alpha ^ 2 * alpha := by ring
      _ ≤ 1 * 1 := mul_le_mul hAlphaSquare halpha1 halpha.le (by norm_num)
      _ = 1 := by norm_num
  have hdelta1 : delta ≤ 1 := by
    calc
      delta ≤ cTime * alpha ^ 3 := hlength
      _ ≤ cTime * 1 := mul_le_mul_of_nonneg_left hAlphaCube hcTime.le
      _ = cTime := by ring
      _ ≤ 1 := hcTime1.le
  let I : Set ℝ := Ioo (-delta) 0
  have htailAtOneAsHalf : tailTimeNorm p I s ((2 : ℝ) / 2) (0 : Space d) u < ∞ := by
    simpa only [div_self (by norm_num : (2 : ℝ) ≠ 0)] using htail
  have hTailTwo :
      MemLp (fun t =>
          (tail s (((3 : ℝ) * 1 / 2) / 2) (0 : Space d) u t).toReal)
        2 (volume.restrict I) :=
    (publicWeak_physical_ordinaryTail_memLp_two
      hd hs0 (-delta) 0 (0 : Space d) 2 (by norm_num)
      K u (fun _ => 0) hsol p hp htailAtOneAsHalf
      (0 : Space d) (((3 : ℝ) * 1 / 2) / 2) (by norm_num)).2
  have hBallParent : Metric.ball (0 : Space d) (3 / 2) ⊆
      Metric.ball (0 : Space d) 2 :=
    Metric.ball_subset_ball (by norm_num)
  have hsolParentBase :
      IsWeakSolution s K I (Metric.ball (0 : Space d) (3 / 2))
        u (fun _ => 0) :=
    IsWeakSolution.restrict_space s K I
      (Metric.ball (0 : Space d) 2) (Metric.ball (0 : Space d) (3 / 2))
      u (fun _ => 0) hsol Metric.isOpen_ball hBallParent
  have hsolParent :
      IsWeakSolution s K I
        (Metric.ball (0 : Space d) (3 * (1 : ℝ) / 2)) u (fun _ => 0) := by
    simpa only [mul_one] using hsolParentBase
  have hNonnegParentBase :
      ∀ᵐ z ∂volume.restrict
        (I ×ˢ Metric.ball (0 : Space d) (3 / 2)), 0 ≤ u z :=
    hNonneg.filter_mono (ae_mono (Measure.restrict_mono
      (Set.prod_mono (Subset.refl I) hBallParent) le_rfl))
  have hNonnegParent :
      ∀ᵐ z ∂volume.restrict
        (I ×ˢ Metric.ball (0 : Space d) (3 * (1 : ℝ) / 2)), 0 ≤ u z := by
    simpa only [mul_one] using hNonnegParentBase
  have hCubicTime :
      0 - (-delta) ≤ (cTime * alpha ^ 3) * (1 : ℝ) ^ (2 * s) := by
    simpa only [Real.one_rpow, mul_one, sub_neg_eq_add, zero_add] using hlength
  have hTraceData := hCubic alpha halpha halpha1
    (1 : ℝ) (0 : Space d) (by norm_num)
    (-delta) 0 (by linarith only [hdelta]) hCubicTime
    K hK u hsolParent hTailTwo hNonnegParent
  rcases hTraceData with ⟨F, hFcont, hFsections, hFclosedNonneg, hForAllM⟩
  refine ⟨F, hFcont, hFsections, hFclosedNonneg, ?_⟩
  intro M hM hTailOne hInitialHigh
  have hBallUnit : Metric.ball (0 : Space d) 1 ⊆
      Metric.ball (0 : Space d) 2 :=
    Metric.ball_subset_ball (by norm_num)
  have hNonnegUnit :
      ∀ᵐ z ∂volume.restrict
        (I ×ˢ Metric.ball (0 : Space d) 1), 0 ≤ u z :=
    hNonneg.filter_mono (ae_mono (Measure.restrict_mono
      (Set.prod_mono (Subset.refl I) hBallUnit) le_rfl))
  have hTailRadius := negativePart_tail_radius_le_ae_time_of_ae_nonneg_cylinder
    s (((3 : ℝ) * 1 / 2) / 2) 1 hs0 (by norm_num) (by norm_num)
    (0 : Space d) I u hNonnegUnit
  have hTailThreeQuarter :
      ∀ᵐ t ∂volume.restrict I,
        tail s (((3 : ℝ) * 1 / 2) / 2) (0 : Space d)
          (fun z => negativePart (u z)) t ≤
          ENNReal.ofReal
            ((kappa * (alpha / 2) * delta ^ beta) * ((alpha / 16) * M)) := by
    filter_upwards [hTailRadius, hTailOne] with t hRadius hBound
    exact hRadius.trans hBound
  have hdeltaBeta : delta ^ beta ≤ 1 :=
    Real.rpow_le_one hdelta.le hdelta1 (by linarith)
  have hAlphaHalfLeOne : alpha / 2 ≤ 1 := by linarith
  have hSigmaLeHalf :
      kappa * (alpha / 2) * delta ^ beta ≤ 1 / 2 := by
    calc
      kappa * (alpha / 2) * delta ^ beta ≤
          kappa * (alpha / 2) * 1 :=
        mul_le_mul_of_nonneg_left hdeltaBeta (by positivity)
      _ = kappa * (alpha / 2) := by ring
      _ ≤ kappa * 1 :=
        mul_le_mul_of_nonneg_left hAlphaHalfLeOne hkappa.le
      _ = kappa := by ring
      _ ≤ 1 / 2 := hkappa1
  have hAlphaSixteenthLeOne : alpha / 16 ≤ 1 := by linarith
  have hCoefficientLeOne :
      (kappa * (alpha / 2) * delta ^ beta) * (alpha / 16) ≤ 1 := by
    calc
      (kappa * (alpha / 2) * delta ^ beta) * (alpha / 16) ≤
          (1 / 2) * 1 :=
        mul_le_mul hSigmaLeHalf hAlphaSixteenthLeOne (by positivity) (by norm_num)
      _ ≤ 1 := by norm_num
  have hTailHeightLe :
      (kappa * (alpha / 2) * delta ^ beta) * ((alpha / 16) * M) ≤ M := by
    calc
      (kappa * (alpha / 2) * delta ^ beta) * ((alpha / 16) * M) =
          ((kappa * (alpha / 2) * delta ^ beta) * (alpha / 16)) * M := by ring
      _ ≤ 1 * M := mul_le_mul_of_nonneg_right hCoefficientLeOne hM.le
      _ = M := by ring
  have hTailThreeQuarterM :
      ∀ᵐ t ∂volume.restrict I,
        tail s (((3 : ℝ) * 1 / 2) / 2) (0 : Space d)
          (fun z => negativePart (u z)) t ≤ ENNReal.ofReal M := by
    filter_upwards [hTailThreeQuarter] with t hTailBound
    exact hTailBound.trans (ENNReal.ofReal_le_ofReal hTailHeightLe)
  have hPersistedHigh := hForAllM M hM.le hTailThreeQuarterM hInitialHigh
  have hHighForPositivity :
      ∀ᵐ t ∂volume.restrict I,
        (alpha / 2) * (volume : Measure (Space d)).real
            (Metric.ball (0 : Space d) 1) ≤
          (volume : Measure (Space d)).real
            (Metric.ball (0 : Space d) 1 ∩
              {x | (alpha / 16) * M ≤ u (t, x)}) := by
    filter_upwards [hPersistedHigh.2] with t ht
    change
      (alpha / 2) *
          ((volume : Measure (Space d)) (Metric.ball (0 : Space d) 1)).toReal ≤
        ((volume : Measure (Space d))
          (Metric.ball (0 : Space d) 1 ∩
            {x | (alpha / 16) * M ≤ u (t, x)})).toReal
    change
      (alpha / 2) *
          ((volume : Measure (Space d)) (Metric.ball (0 : Space d) 1)).toReal ≤
        ((volume.restrict (Metric.ball (0 : Space d) 1))
          {x | (alpha / 16) * M ≤ u (t, x)}).toReal at ht
    rw [Measure.restrict_apply' Metric.isOpen_ball.measurableSet] at ht
    simpa only [Set.inter_comm] using ht
  exact hPositivity p hp delta (alpha / 2) ((alpha / 16) * M)
    hdelta hdelta1 (by positivity) (by linarith) (by positivity)
    K hK u hsol htail hNonneg hTailOne hHighForPositivity

end MathLeanDirichletHeatKernelBounds.Internal.Interior
