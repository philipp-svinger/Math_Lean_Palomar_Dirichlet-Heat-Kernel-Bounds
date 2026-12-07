/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Interior.InitialHighSetHalfSlab
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.RadialIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! An initial high set in the quarter ball supplies the diluted unit-ball
initial density required by the initial-trace positivity estimate on the whole later half-time
  slab. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open MeasureTheory Set
open MathLeanDirichletHeatKernelBounds.Internal
open scoped Topology ENNReal

/-- A quarter-ball initial high set expands to positivity on the half ball
through the same continuous unit-ball trace. The initial density is diluted by
the exact ratio `4 ^ (-d)` of the quarter-ball and unit-ball volumes. -/
theorem publicWeak_finiteLp_unit_quarterBall_initial_highSet_halfSlab_positivity_exists
    {d : ℕ} (hd : 0 < d) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (lambda Lambda : ℝ) (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda) :
    ∃ cTime kappa beta : ℝ,
      0 < cTime ∧ cTime < 1 ∧ 0 < kappa ∧ kappa ≤ 1 / 2 ∧ 2 < beta ∧
      ∀ p : ℝ≥0∞, 2 ≤ p →
      ∀ delta alpha : ℝ, 0 < delta → 0 < alpha → alpha ≤ 1 →
        delta ≤ cTime * (alpha * ((1 / 4 : ℝ) ^ d)) ^ 3 →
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
                  ((kappa * ((alpha * ((1 / 4 : ℝ) ^ d)) / 2) * delta ^ beta) *
                    (((alpha * ((1 / 4 : ℝ) ^ d)) / 16) * M))) →
            alpha * (volume : Measure (Space d)).real
                (Metric.ball (0 : Space d) (1 / 4)) ≤
              ((volume.restrict (Metric.ball (0 : Space d) (1 / 4)))
                {x | M ≤ (F (-delta) : Space d → ℝ) x}).toReal →
            ∀ᵐ z ∂volume.restrict
              (Ioo (-delta / 2) 0 ×ˢ
                Metric.ball (0 : Space d) (1 / 2)),
              ((kappa * ((alpha * ((1 / 4 : ℝ) ^ d)) / 2) * delta ^ beta) *
                (((alpha * ((1 / 4 : ℝ) ^ d)) / 16) * M)) / 2 ≤ u z := by
  obtain ⟨cTime, kappa, beta, hcTime, hcTime1, hkappa, hkappa1, hbeta,
      hInitialPositivity⟩ :=
    publicWeak_finiteLp_unit_initial_highSet_halfSlab_positivity_exists
      hd hs0 hs1 lambda Lambda hlambda hLambda
  refine ⟨cTime, kappa, beta, hcTime, hcTime1, hkappa, hkappa1, hbeta, ?_⟩
  intro p hp delta alpha hdelta halpha halpha1 hlength K hK u hsol htail hNonneg
  let w : ℝ := (1 / 4 : ℝ) ^ d
  have hwPos : 0 < w := by
    dsimp [w]
    positivity
  have hwLeOne : w ≤ 1 := by
    dsimp [w]
    exact pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 1 / 4)
      (by norm_num : (1 / 4 : ℝ) ≤ 1)
  have hAlphaWPos : 0 < alpha * w := mul_pos halpha hwPos
  have hAlphaWLeOne : alpha * w ≤ 1 := by
    calc
      alpha * w ≤ 1 * w := mul_le_mul_of_nonneg_right halpha1 hwPos.le
      _ ≤ 1 * 1 := mul_le_mul_of_nonneg_left hwLeOne (by norm_num)
      _ = 1 := by ring
  have hlengthW : delta ≤ cTime * (alpha * w) ^ 3 := by
    simpa only [w] using hlength
  obtain ⟨F, hFcont, hFsections, hFclosedNonneg, hForAllM⟩ :=
    hInitialPositivity p hp delta (alpha * w) hdelta hAlphaWPos
      hAlphaWLeOne hlengthW K hK u hsol htail hNonneg
  refine ⟨F, hFcont, hFsections, hFclosedNonneg, ?_⟩
  intro M hM hTail hQuarterHigh
  have hVolumeQuarter :
      (volume : Measure (Space d)).real (Metric.ball (0 : Space d) (1 / 4)) =
        w * (volume : Measure (Space d)).real (Metric.ball (0 : Space d) 1) := by
    rw [ball_volume_real_eq_radius_pow hd (0 : Space d)
      (by norm_num : (0 : ℝ) < (1 / 4 : ℝ))]
  have hBallQuarter : Metric.ball (0 : Space d) (1 / 4) ⊆
      Metric.ball (0 : Space d) 1 :=
    Metric.ball_subset_ball (by norm_num)
  have hMeasureMono :
      (volume.restrict (Metric.ball (0 : Space d) (1 / 4)))
          {x | M ≤ (F (-delta) : Space d → ℝ) x} ≤
        (volume.restrict (Metric.ball (0 : Space d) 1))
          {x | M ≤ (F (-delta) : Space d → ℝ) x} :=
    Measure.le_iff'.1 (Measure.restrict_mono hBallQuarter le_rfl) _
  have hUnitSetFinite :
      (volume.restrict (Metric.ball (0 : Space d) 1))
        {x | M ≤ (F (-delta) : Space d → ℝ) x} < ∞ := by
    rw [Measure.restrict_apply' Metric.isOpen_ball.measurableSet]
    exact (measure_mono Set.inter_subset_right).trans_lt measure_ball_lt_top
  have hRealMeasureMono :
      ((volume.restrict (Metric.ball (0 : Space d) (1 / 4)))
        {x | M ≤ (F (-delta) : Space d → ℝ) x}).toReal ≤
      ((volume.restrict (Metric.ball (0 : Space d) 1))
        {x | M ≤ (F (-delta) : Space d → ℝ) x}).toReal :=
    ENNReal.toReal_mono
      hUnitSetFinite.ne
      hMeasureMono
  have hUnitHigh :
      (alpha * w) * (volume : Measure (Space d)).real
          (Metric.ball (0 : Space d) 1) ≤
        ((volume.restrict (Metric.ball (0 : Space d) 1))
          {x | M ≤ (F (-delta) : Space d → ℝ) x}).toReal := by
    calc
      (alpha * w) * (volume : Measure (Space d)).real
          (Metric.ball (0 : Space d) 1) =
        alpha * (volume : Measure (Space d)).real
          (Metric.ball (0 : Space d) (1 / 4)) := by
            rw [hVolumeQuarter]
            ring
      _ ≤ ((volume.restrict (Metric.ball (0 : Space d) (1 / 4)))
          {x | M ≤ (F (-delta) : Space d → ℝ) x}).toReal := hQuarterHigh
      _ ≤ ((volume.restrict (Metric.ball (0 : Space d) 1))
          {x | M ≤ (F (-delta) : Space d → ℝ) x}).toReal := hRealMeasureMono
  exact hForAllM M hM hTail hUnitHigh

end MathLeanDirichletHeatKernelBounds.Internal.Interior
