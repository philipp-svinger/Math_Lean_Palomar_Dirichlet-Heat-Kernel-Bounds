/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Interior.QuarterBallHalfSlab
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Fixed-time, fixed-height quarter-ball expansion at initial density `1/2`.
The original continuous unit-ball trace is selected before every height. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open MeasureTheory Set
open MathLeanDirichletHeatKernelBounds.Internal
open scoped Topology ENNReal

/-- Fixed-time and fixed-height positivity from half-density initial data in
the quarter ball, on the full later half-time slab and half ball. -/
theorem publicWeak_finiteLp_fixedQuarter_initialHalfDensity_expansion_exists
    {d : ℕ} (hd : 0 < d) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (lambda Lambda : ℝ) (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda) :
    ∃ cTime kappa beta delta eta : ℝ,
      0 < cTime ∧ cTime < 1 ∧ 0 < kappa ∧ kappa ≤ 1 / 2 ∧ 2 < beta ∧
      delta = cTime * (((1 / 2 : ℝ) * ((1 / 4 : ℝ) ^ d)) ^ 3) ∧
      0 < delta ∧ delta < 1 ∧
      eta =
        (((kappa * (((1 / 2 : ℝ) * ((1 / 4 : ℝ) ^ d)) / 2) * delta ^ beta) *
          (((1 / 2 : ℝ) * ((1 / 4 : ℝ) ^ d)) / 16)) / 2) ∧
      0 < eta ∧ eta < 1 ∧
      ∀ p : ℝ≥0∞, 2 ≤ p →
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
                ENNReal.ofReal (eta * M)) →
            (1 / 2 : ℝ) * (volume : Measure (Space d)).real
                (Metric.ball (0 : Space d) (1 / 4)) ≤
              ((volume.restrict (Metric.ball (0 : Space d) (1 / 4)))
                {x | M ≤ (F (-delta) : Space d → ℝ) x}).toReal →
            ∀ᵐ z ∂volume.restrict
              (Ioo (-delta / 2) 0 ×ˢ
                Metric.ball (0 : Space d) (1 / 2)),
              eta * M ≤ u z := by
  obtain ⟨cTime, kappa, beta, hcTime, hcTime1, hkappa, hkappa1, hbeta,
      hQuarterHalfSlab⟩ :=
    publicWeak_finiteLp_unit_quarterBall_initial_highSet_halfSlab_positivity_exists
      hd hs0 hs1 lambda Lambda hlambda hLambda
  let w : ℝ := (1 / 4 : ℝ) ^ d
  let a : ℝ := (1 / 2 : ℝ) * w
  let delta : ℝ := cTime * a ^ 3
  let eta : ℝ := ((kappa * (a / 2) * delta ^ beta * (a / 16)) / 2)
  have hwPos : 0 < w := by
    dsimp [w]
    positivity
  have hwLeOne : w ≤ 1 := by
    dsimp [w]
    exact pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 1 / 4)
      (by norm_num : (1 / 4 : ℝ) ≤ 1)
  have haPos : 0 < a := by
    dsimp [a]
    exact mul_pos (by norm_num) hwPos
  have haLeOne : a ≤ 1 := by
    calc
      a = (1 / 2 : ℝ) * w := rfl
      _ ≤ (1 / 2 : ℝ) * 1 :=
        mul_le_mul_of_nonneg_left hwLeOne (by norm_num)
      _ = 1 / 2 := by ring
      _ ≤ 1 := by norm_num
  have haDivTwoLeOne : a / 2 ≤ 1 := by
    nlinarith only [haLeOne]
  have haDivSixteenLeOne : a / 16 ≤ 1 := by
    nlinarith only [haLeOne]
  have haCubeLeOne : a ^ 3 ≤ 1 :=
    pow_le_one₀ haPos.le haLeOne
  have hdeltaPos : 0 < delta := by
    dsimp [delta]
    exact mul_pos hcTime (pow_pos haPos 3)
  have hdeltaLt : delta < 1 := by
    dsimp [delta]
    calc
      cTime * a ^ 3 < 1 * a ^ 3 :=
        mul_lt_mul_of_pos_right hcTime1 (pow_pos haPos 3)
      _ ≤ 1 := by nlinarith only [haCubeLeOne]
  have hbetaPos : 0 < beta := by
    linarith only [hbeta]
  have hdeltaBetaLt : delta ^ beta < 1 :=
    Real.rpow_lt_one hdeltaPos.le hdeltaLt hbetaPos
  have hetaPos : 0 < eta := by
    dsimp [eta]
    positivity
  have hetaFirst : kappa * (a / 2) ≤ 1 / 2 := by
    calc
      kappa * (a / 2) ≤ (1 / 2) * (a / 2) :=
        mul_le_mul_of_nonneg_right hkappa1 (by positivity)
      _ ≤ (1 / 2) * 1 :=
        mul_le_mul_of_nonneg_left haDivTwoLeOne (by norm_num)
      _ = 1 / 2 := by ring
  have hetaSecond : (kappa * (a / 2)) * delta ^ beta ≤ 1 / 2 := by
    calc
      (kappa * (a / 2)) * delta ^ beta ≤ (1 / 2) * delta ^ beta :=
        mul_le_mul_of_nonneg_right hetaFirst (by positivity)
      _ ≤ (1 / 2) * 1 :=
        mul_le_mul_of_nonneg_left hdeltaBetaLt.le (by norm_num)
      _ = 1 / 2 := by ring
  have hetaThird :
      ((kappa * (a / 2)) * delta ^ beta) * (a / 16) ≤ 1 / 2 := by
    calc
      ((kappa * (a / 2)) * delta ^ beta) * (a / 16) ≤
          (1 / 2) * (a / 16) :=
        mul_le_mul_of_nonneg_right hetaSecond (by positivity)
      _ ≤ (1 / 2) * 1 :=
        mul_le_mul_of_nonneg_left haDivSixteenLeOne (by norm_num)
      _ = 1 / 2 := by ring
  have hetaLt : eta < 1 := by
    calc
      eta = (((kappa * (a / 2)) * delta ^ beta) * (a / 16)) / 2 := rfl
      _ ≤ (1 / 2) / 2 :=
        div_le_div_of_nonneg_right hetaThird (by norm_num)
      _ < 1 := by norm_num
  have hdeltaEq :
      delta = cTime * (((1 / 2 : ℝ) * ((1 / 4 : ℝ) ^ d)) ^ 3) := by
    change cTime * a ^ 3 =
      cTime * (((1 / 2 : ℝ) * ((1 / 4 : ℝ) ^ d)) ^ 3)
    rfl
  have hetaEq :
      eta =
        (((kappa * (((1 / 2 : ℝ) * ((1 / 4 : ℝ) ^ d)) / 2) * delta ^ beta) *
          (((1 / 2 : ℝ) * ((1 / 4 : ℝ) ^ d)) / 16)) / 2) := by
    dsimp [eta, a, w]
  refine ⟨cTime, kappa, beta, delta, eta, hcTime, hcTime1, hkappa, hkappa1,
    hbeta, hdeltaEq, hdeltaPos, hdeltaLt, hetaEq, hetaPos, hetaLt, ?_⟩
  intro p hp K hK u hsol htail hNonneg
  have hLength :
      delta ≤ cTime * ((1 / 2 : ℝ) * ((1 / 4 : ℝ) ^ d)) ^ 3 := by
    change cTime * a ^ 3 ≤ cTime * a ^ 3
    exact le_rfl
  obtain ⟨F, hFcont, hFsections, hFclosedNonneg, hForAllM⟩ :=
    hQuarterHalfSlab p hp delta (1 / 2 : ℝ) hdeltaPos
      (by norm_num) (by norm_num) hLength K hK u hsol htail hNonneg
  refine ⟨F, hFcont, hFsections, hFclosedNonneg, ?_⟩
  intro M hM hTail hQuarterHigh
  have hTailHeight :
      eta * M ≤ (kappa * (a / 2) * delta ^ beta) * ((a / 16) * M) := by
    calc
      eta * M = (((kappa * (a / 2) * delta ^ beta) * (a / 16)) / 2) * M := rfl
      _ = ((kappa * (a / 2) * delta ^ beta) * ((a / 16) * M)) / 2 := by ring
      _ ≤ (kappa * (a / 2) * delta ^ beta) * ((a / 16) * M) := by
        have hnonneg :
            0 ≤ (kappa * (a / 2) * delta ^ beta) * ((a / 16) * M) := by
          positivity
        linarith
  have hTailForQuarterProducer :
      ∀ᵐ t ∂volume.restrict (Ioo (-delta) 0),
        tail s 1 (0 : Space d) (fun z => negativePart (u z)) t ≤
          ENNReal.ofReal ((kappa * (a / 2) * delta ^ beta) * ((a / 16) * M)) :=
    hTail.mono fun _ ht => ht.trans (ENNReal.ofReal_le_ofReal hTailHeight)
  have hExpanded := hForAllM M hM
    (by simpa only [a, w] using hTailForQuarterProducer) hQuarterHigh
  filter_upwards [hExpanded] with z hz
  change ((kappa * (a / 2) * delta ^ beta) * ((a / 16) * M)) / 2 ≤ u z at hz
  calc
    eta * M = ((kappa * (a / 2) * delta ^ beta) * ((a / 16) * M)) / 2 := by
      dsimp [eta]
      ring
    _ ≤ u z := hz

end MathLeanDirichletHeatKernelBounds.Internal.Interior
