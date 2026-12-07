/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Interior.ShiftedPersistentHighSet
import MathLeanDirichletHeatKernelBounds.Internal.Interior.TerminalSlabCover
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.WeakSolutionTransport
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Persistent high sets give positivity on the full later half-time slab. -/

@[expose] public section
noncomputable section
namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open MeasureTheory Set
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ENNReal

/-- The terminal-window positivity estimate covers the whole later half slab
by rational translated windows with a common positive width and lower bound.
All PDE restrictions, tail and high-set inputs are derived inside the proof. -/
theorem publicWeak_unit_persistent_highSet_halfSlab_positivity_exists
    {d : ℕ} (hd : 0 < d) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (lambda Lambda : ℝ) (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda) :
    ∃ kappa beta : ℝ, 0 < kappa ∧ kappa ≤ 1 / 2 ∧ 2 < beta ∧
      ∀ p : ℝ≥0∞, 2 ≤ p →
      ∀ delta alpha H : ℝ, 0 < delta → delta ≤ 1 →
        0 < alpha → alpha ≤ 1 → 0 < H →
      ∀ K : Kernel d, IsEllipticKernel s lambda Lambda K →
      ∀ u : SpaceTime d → ℝ,
        IsWeakSolution s K (Ioo (-delta) 0) (Metric.ball (0 : Space d) 2)
          u (fun _ => 0) →
        tailTimeNorm p (Ioo (-delta) 0) s 1 (0 : Space d) u < ∞ →
        (∀ᵐ z ∂volume.restrict
          (Ioo (-delta) 0 ×ˢ Metric.ball (0 : Space d) 2), 0 ≤ u z) →
        (∀ᵐ t ∂volume.restrict (Ioo (-delta) 0),
          tail s 1 (0 : Space d) (fun z => negativePart (u z)) t ≤
            ENNReal.ofReal ((kappa * alpha * delta ^ beta) * H)) →
        (∀ᵐ t ∂volume.restrict (Ioo (-delta) 0),
          alpha * (volume : Measure (Space d)).real (Metric.ball (0 : Space d) 1) ≤
            (volume : Measure (Space d)).real
              (Metric.ball (0 : Space d) 1 ∩ {x | H ≤ u (t, x)})) →
        ∀ᵐ z ∂volume.restrict
          (Ioo (-delta / 2) 0 ×ˢ Metric.ball (0 : Space d) (1 / 2)),
          ((kappa * alpha * delta ^ beta) * H) / 2 ≤ u z := by
  obtain ⟨Kappa, beta, hKappa, hKappa1, hbeta, hShift⟩ :=
    publicWeak_timeTranslated_unit_persistent_highSet_positivity_exists
      hd hs0 hs1 lambda Lambda hlambda hLambda
  let kappa : ℝ := Kappa * (1 / 4 : ℝ) ^ beta
  have hQuarter : (1 / 4 : ℝ) ^ beta ≤ 1 :=
    Real.rpow_le_one (by norm_num) (by norm_num) (by linarith only [hbeta])
  have hkappa : 0 < kappa := mul_pos hKappa (Real.rpow_pos_of_pos (by norm_num) _)
  have hkappa1 : kappa ≤ 1 / 2 :=
    (mul_le_of_le_one_right hKappa.le hQuarter).trans hKappa1
  refine ⟨kappa, beta, hkappa, hkappa1, hbeta, ?_⟩
  intro p hp delta alpha H hdelta hdelta1 halpha halpha1 hH K hK u hu htail
    hNonneg hTailMinus hHigh
  let theta : ℝ := delta / 4
  let width : ℝ := theta * (1 / 2 : ℝ) ^ (2 * s)
  let A : ℝ := ((kappa * alpha * delta ^ beta) * H) / 2
  have htheta : 0 < theta := div_pos hdelta (by norm_num)
  have htheta1 : theta ≤ 1 := by dsimp [theta]; linarith only [hdelta1]
  have hwidth : 0 < width :=
    mul_pos htheta (Real.rpow_pos_of_pos (by norm_num) _)
  have hLoss : (kappa * alpha * delta ^ beta) * H =
      (Kappa * alpha * theta ^ beta) * H := by
    dsimp only [kappa, theta]
    rw [show delta / 4 = delta * (1 / 4 : ℝ) by ring,
      Real.mul_rpow hdelta.le (by norm_num : (0 : ℝ) ≤ 1 / 4)]
    ring
  have hA : A = ((Kappa * alpha * theta ^ beta) * H) / 2 := by
    dsimp only [A]
    rw [hLoss]
  apply ae_ge_of_rational_terminal_slabs volume
    (Metric.ball (0 : Space d) (1 / 2)) Metric.isOpen_ball.measurableSet
    (-delta / 2) 0 width A hwidth u
  intro q hqa hqb
  let J : Set ℝ := Ioo ((q : ℝ) - theta) q
  have hJI : J ⊆ Ioo (-delta) 0 := by
    intro t ht
    have ht1 : (q : ℝ) - theta < t := ht.1
    have ht2 : t < (q : ℝ) := ht.2
    constructor
    · dsimp only [theta] at ht1
      linarith only [ht1, hqa, hdelta]
    · exact ht2.trans_le hqb
  have hJweak := IsWeakSolution.restrict_time s K (Ioo (-delta) 0) J
    (Metric.ball (0 : Space d) 2) u (fun _ => 0) hu isOpen_Ioo hJI
  have hJtail : tailTimeNorm p J s 1 (0 : Space d) u < ∞ :=
    (eLpNorm_mono_measure _ (Measure.restrict_mono hJI le_rfl)).trans_lt htail
  have hJnonneg : ∀ᵐ z ∂volume.restrict
      (J ×ˢ Metric.ball (0 : Space d) 2), 0 ≤ u z :=
    hNonneg.filter_mono (ae_mono (Measure.restrict_mono
      (Set.prod_mono hJI (Subset.refl _)) le_rfl))
  have hJhigh := hHigh.filter_mono (ae_mono (Measure.restrict_mono hJI le_rfl))
  have hJminus : ∀ᵐ t ∂volume.restrict J,
      tail s 1 (0 : Space d) (fun z => negativePart (u z)) t ≤
        ENNReal.ofReal ((Kappa * alpha * theta ^ beta) * H) := by
    have h := hTailMinus.filter_mono (ae_mono (Measure.restrict_mono hJI le_rfl))
    simpa only [hLoss] using h
  have hLength : (q : ℝ) - ((q : ℝ) - theta) = theta := by ring
  have hLengthPos : 0 < (q : ℝ) - ((q : ℝ) - theta) := by rw [hLength]; exact htheta
  have hLengthLe : (q : ℝ) - ((q : ℝ) - theta) ≤ 1 := by rw [hLength]; exact htheta1
  have hJminus' : ∀ᵐ t ∂volume.restrict J,
      tail s 1 (0 : Space d) (fun z => negativePart (u z)) t ≤
        ENNReal.ofReal ((Kappa * alpha * ((q : ℝ) - ((q : ℝ) - theta)) ^ beta) * H) := by
    simpa only [hLength] using hJminus
  have hResult := hShift p hp ((q : ℝ) - theta) q alpha H hLengthPos hLengthLe
    halpha halpha1 hH K hK u hJweak hJtail hJnonneg hJhigh hJminus'
  simpa only [hLength, width, hA] using hResult

end MathLeanDirichletHeatKernelBounds.Internal.Interior
