/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Interior.NegativeMeasureToPoint
public import MathLeanDirichletHeatKernelBounds.Internal.Interior.PhysicalWeakTailL2
import MathLeanDirichletHeatKernelBounds.Internal.Interior.FiniteLpTailMeasureEstimates
import MathLeanDirichletHeatKernelBounds.Internal.Interior.NegativeTailRadius
import MathLeanDirichletHeatKernelBounds.Internal.Interior.PositivityThreshold
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.WeakSolutionTransport
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.RadialIntegrals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The persistent-high-set step in quadratic expansion of positivity. -/

@[expose] public section
noncomputable section
namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open MeasureTheory Set
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ENNReal

/-- A persistent high-set fraction and a suitably small negative tail yield
actual positivity on the inner unit cylinder. The constants precede the finite
extended-tail exponent and all geometric and solution data. -/
theorem publicWeak_unit_persistent_highSet_positivity_exists
    {d : ℕ} (hd : 0 < d) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (lambda Lambda : ℝ) (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda) :
    ∃ kappa beta : ℝ, 0 < kappa ∧ kappa ≤ 1 / 2 ∧ 2 < beta ∧
      ∀ p : ℝ≥0∞, 2 ≤ p →
      ∀ delta alpha H : ℝ, 0 < delta → delta ≤ 1 →
        0 < alpha → alpha ≤ 1 → 0 < H →
      ∀ (K : Kernel d), IsEllipticKernel s lambda Lambda K →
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
          (Ioo (-delta * (1 / 2 : ℝ) ^ (2 * s)) 0 ×ˢ
            Metric.ball (0 : Space d) (1 / 2)),
          ((kappa * alpha * delta ^ beta) * H) / 2 ≤ u z := by
  obtain ⟨nu, c, hnu, hnu1, hc, _, _, hDG⟩ :=
    publicWeak_unit_negative_measure_to_point_exists hd hs0 hs1
      lambda Lambda hlambda hLambda
  obtain ⟨Cs, hCs, hShrink⟩ := publicWeak_finiteLp_tail_negative_measure_shrinking
    hd hs0 hs1 lambda Lambda hlambda hLambda
  let omega : ℝ := (volume : Measure (Space d)).real (Metric.ball (0 : Space d) 1)
  have homega : 0 < omega := unit_ball_volume_real_pos hd
  obtain ⟨kappa, beta, hkappa, hkappa1, hbeta, _, hThreshold⟩ :=
    positivity_threshold_parameters Cs omega c nu hCs homega hc hnu hnu1
  refine ⟨kappa, beta, hkappa, hkappa1, hbeta, ?_⟩
  intro p hp delta alpha H hdelta hdelta1 halpha halpha1 hH K hK u hu htail
    hNonneg hTailMinus hHigh
  let sigma : ℝ := kappa * alpha * delta ^ beta
  obtain ⟨hsigma, hsigma1, hNumeric⟩ := hThreshold delta hdelta hdelta1 alpha halpha halpha1
  have hShrinkData := hShrink p hp delta hdelta hdelta1 alpha sigma H
    halpha halpha1 hsigma hsigma1 hH 1 (0 : Space d) (by norm_num)
    (-delta) 0 (by linarith only [hdelta])
    (by simp only [Real.one_rpow, mul_one, sub_neg_eq_add, zero_add]; exact le_rfl)
    K hK u (by simpa only [mul_one] using hu) htail
      (by simpa only [mul_one] using hNonneg) hTailMinus hHigh
  let Q : Set (SpaceTime d) := Ioo (-delta) 0 ×ˢ Metric.ball (0 : Space d) 1
  have hQmeas : MeasurableSet Q := measurableSet_Ioo.prod Metric.isOpen_ball.measurableSet
  have hQfinite : (volume : Measure (SpaceTime d)) Q < ∞ := by
    dsimp only [Q]
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_lt_top measure_Ioo_lt_top measure_ball_lt_top
  have hNonStrictFinite : (volume : Measure (SpaceTime d))
      ({z | u z ≤ sigma * H} ∩ Q) < ∞ :=
    (measure_mono inter_subset_right).trans_lt hQfinite
  have hLow : (((volume : Measure (SpaceTime d)).restrict Q)
      {z | u z < sigma * H}).toReal ≤
        (Cs * sigma / (delta * alpha)) * (volume : Measure (SpaceTime d)).real Q := by
    apply le_trans _ hShrinkData
    rw [Measure.restrict_apply' hQmeas]
    apply ENNReal.toReal_mono hNonStrictFinite.ne
    apply measure_mono
    intro z hz
    have hzul : u z < sigma * H := hz.1
    exact ⟨hzul.le, hz.2⟩
  have hVolume : (volume : Measure (SpaceTime d)).real Q = delta * omega := by
    dsimp only [Measure.real, Q, omega]
    rw [Measure.volume_eq_prod, Measure.prod_prod, ENNReal.toReal_mul,
      Real.volume_Ioo]
    have hlen : 0 - -delta = delta := by ring
    rw [hlen, ENNReal.toReal_ofReal hdelta.le]
  have hInitial : (((volume : Measure (SpaceTime d)).restrict Q)
      {z | u z < sigma * H}).toReal / delta ≤ c * delta ^ (1 / nu) := by
    apply le_trans (div_le_div_of_nonneg_right hLow hdelta.le)
    rw [hVolume]
    have hCancel : (Cs * sigma / (delta * alpha) * (delta * omega)) / delta =
        Cs * sigma / (delta * alpha) * omega := by field_simp [hdelta.ne']
    rw [hCancel]
    exact hNumeric
  have hBall : Metric.ball (0 : Space d) 1 ⊆ Metric.ball (0 : Space d) 2 :=
    Metric.ball_subset_ball (by norm_num)
  have hu1 : IsWeakSolution s K (Ioo (-delta) 0) (Metric.ball (0 : Space d) 1)
      u (fun _ => 0) :=
    IsWeakSolution.restrict_space s K (Ioo (-delta) 0)
      (Metric.ball (0 : Space d) 2) (Metric.ball (0 : Space d) 1)
      u (fun _ => 0) hu Metric.isOpen_ball hBall
  have hNonneg1 : ∀ᵐ z ∂volume.restrict Q, 0 ≤ u z :=
    hNonneg.filter_mono (ae_mono (Measure.restrict_mono
      (Set.prod_mono (Subset.refl _) hBall) le_rfl))
  have htailParent : tailTimeNorm p (Ioo (-delta) 0) s ((2 : ℝ) / 2) (0 : Space d) u < ∞ := by
    simpa only [div_self (by norm_num : (2 : ℝ) ≠ 0)] using htail
  have hTail2 := (publicWeak_physical_ordinaryTail_memLp_two hd hs0
    (-delta) 0 (0 : Space d) 2 (by norm_num) K u (fun _ => 0) hu p hp htailParent
    (0 : Space d) (1 / 2) (by norm_num)).2
  have hRadius := negativePart_tail_radius_le_ae_time_of_ae_nonneg_cylinder
    s (1 / 2) 1 hs0 (by norm_num) (by norm_num) (0 : Space d)
    (Ioo (-delta) 0) u hNonneg1
  have hTailInner : ∀ᵐ t ∂volume.restrict (Ioo (-delta) 0),
      tail s (1 / 2) (0 : Space d) (fun z => negativePart (u z)) t ≤
        ENNReal.ofReal (sigma * H) := by
    filter_upwards [hRadius, hTailMinus] with t hr ht
    exact hr.trans ht
  exact hDG delta hdelta hdelta1 K hK u hu1 hTail2 hNonneg1
    (sigma * H) (mul_pos hsigma hH) hTailInner hInitial

end MathLeanDirichletHeatKernelBounds.Internal.Interior
