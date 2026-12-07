/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Interior.QuarterBallHalfSlab
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.PublicLevelShift
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.PublicNegation
import MathLeanDirichletHeatKernelBounds.Internal.Interior.ShiftedTailFiniteness
import MathLeanDirichletHeatKernelBounds.Internal.Interior.FixedQuarterExpansion
import MathLeanDirichletHeatKernelBounds.Internal.Interior.ClosedTraceHighSetDichotomy

import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! A normalized oscillation reduction for homogeneous weak solutions, assuming bounds on the two
negative tails. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open MeasureTheory Set
open MathLeanDirichletHeatKernelBounds.Internal
open MathLeanDirichletHeatKernelBounds.Internal.Variational
open scoped ENNReal Topology

/-- An actual zero-source weak solution with a finite ordinary time-tail norm
and two small signed negative tails has a smaller range on the later half slab.
Both shifted finite-tail inputs and the closed-time alternative are derived
internally. The two negative-tail bounds still need to be proved before this
conditional step can be iterated. -/
theorem publicWeak_unit_normalized_oscillation_step_exists
    {d : ℕ} (hd : 0 < d) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (lambda Lambda : ℝ) (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda) :
    ∃ delta eta : ℝ,
      0 < delta ∧ delta < 1 ∧ 0 < eta ∧ eta < 1 ∧
      ∀ p : ℝ≥0∞, 2 ≤ p →
      ∀ K : Kernel d, IsEllipticKernel s lambda Lambda K →
      ∀ u : SpaceTime d → ℝ,
        IsWeakSolution s K (Ioo (-delta) 0)
          (Metric.ball (0 : Space d) 2) u (fun _ => 0) →
      ∀ m omega : ℝ, 0 < omega →
        (∀ᵐ z ∂volume.restrict
          (Ioo (-delta) 0 ×ˢ Metric.ball (0 : Space d) 2),
          m ≤ u z ∧ u z ≤ m + omega) →
        tailTimeNorm p (Ioo (-delta) 0) s 1 (0 : Space d) u < ∞ →
        (∀ᵐ t ∂volume.restrict (Ioo (-delta) 0),
          tail s 1 (0 : Space d)
            (fun z => negativePart (u z - m)) t ≤
              ENNReal.ofReal (eta * (omega / 4))) →
        (∀ᵐ t ∂volume.restrict (Ioo (-delta) 0),
          tail s 1 (0 : Space d)
            (fun z => negativePart (m + omega - u z)) t ≤
              ENNReal.ofReal (eta * (omega / 4))) →
        ∃ mNew : ℝ, m ≤ mNew ∧ mNew ≤ m + (eta / 4) * omega ∧
          ∀ᵐ z ∂volume.restrict
            (Ioo (-delta / 2) 0 ×ˢ
              Metric.ball (0 : Space d) (1 / 2)),
            mNew ≤ u z ∧
              u z ≤ mNew + (1 - eta / 4) * omega := by
  obtain ⟨cTime, kappa, beta, delta, eta, hcTime, hcTime1, hkappa,
      hkappa1, hbeta, hdeltaEq, hdeltaPos, hdeltaLt, hetaEq, hetaPos,
      hetaLt, hFixedExpansion⟩ :=
    publicWeak_finiteLp_fixedQuarter_initialHalfDensity_expansion_exists
      hd hs0 hs1 lambda Lambda hlambda hLambda
  refine ⟨delta, eta, hdeltaPos, hdeltaLt, hetaPos, hetaLt, ?_⟩
  intro p hp K hK u hsol m omega hOmega hRange hTailNorm
    hNegativeTailV hNegativeTailW
  let v : SpaceTime d → ℝ := fun z => u z - m
  let w : SpaceTime d → ℝ := fun z => m + omega - u z
  have hOuterTime : -delta < 0 := by linarith
  have hp1 : 1 ≤ p := (by norm_num : (1 : ℝ≥0∞) ≤ 2).trans hp
  have hum : AEStronglyMeasurable u
      (volume.restrict (Ioo (-delta) 0 ×ˢ (Set.univ : Set (Space d)))) := hsol.2.2.2.1
  have hTailNormV : tailTimeNorm p (Ioo (-delta) 0) s 1 (0 : Space d) v < ∞ :=
    tailTimeNorm_sub_const_lt_top hd hs0 p hp1 _ measurableSet_Ioo
      measure_Ioo_lt_top _ (by norm_num) u hum hTailNorm m
  have hTailNormW : tailTimeNorm p (Ioo (-delta) 0) s 1 (0 : Space d) w < ∞ :=
    tailTimeNorm_const_sub_lt_top hd hs0 p hp1 _ measurableSet_Ioo
      measure_Ioo_lt_top _ (by norm_num) u hum hTailNorm (m + omega)
  have hsolV : IsWeakSolution s K (Ioo (-delta) 0)
      (Metric.ball (0 : Space d) 2) v (fun _ => 0) := by
    simpa only [v] using
      publicWeak_sub_const hd hs0 hs1 hOuterTime hsol m
  have hsolShift : IsWeakSolution s K (Ioo (-delta) 0)
      (Metric.ball (0 : Space d) 2)
      (fun z => u z - (m + omega)) (fun _ => 0) :=
    publicWeak_sub_const hd hs0 hs1 hOuterTime hsol (m + omega)
  have hsolWneg := publicWeak_neg s K (Ioo (-delta) 0)
    (Metric.ball (0 : Space d) 2)
    (fun z => u z - (m + omega)) (fun _ => 0) hsolShift
  have hnegShiftEq : (fun z => -(u z - (m + omega))) = w := by
    funext z
    dsimp [w]
    ring
  have hsolW : IsWeakSolution s K (Ioo (-delta) 0)
      (Metric.ball (0 : Space d) 2) w (fun _ => 0) := by
    rw [← hnegShiftEq]
    simpa only [neg_zero] using hsolWneg
  have hNonnegV : ∀ᵐ z ∂volume.restrict
      (Ioo (-delta) 0 ×ˢ Metric.ball (0 : Space d) 2), 0 ≤ v z := by
    filter_upwards [hRange] with z hz
    dsimp [v]
    linarith only [hz.1]
  have hNonnegW : ∀ᵐ z ∂volume.restrict
      (Ioo (-delta) 0 ×ˢ Metric.ball (0 : Space d) 2), 0 ≤ w z := by
    filter_upwards [hRange] with z hz
    dsimp [w]
    linarith only [hz.2]
  obtain ⟨F, hFcont, hFsections, _hFclosedNonneg, hFAllHeights⟩ :=
    hFixedExpansion p hp K hK v hsolV hTailNormV hNonnegV
  obtain ⟨G, hGcont, hGsections, _hGclosedNonneg, hGAllHeights⟩ :=
    hFixedExpansion p hp K hK w hsolW hTailNormW hNonnegW
  let M : ℝ := omega / 4
  have hM : 0 < M := by
    dsimp [M]
    positivity
  have hThresholdEq : eta * M = (eta / 4) * omega := by
    dsimp [M]
    ring
  have hEtaMPos : 0 < eta * M := mul_pos hetaPos hM
  let BQuarter : Set (Space d) := Metric.ball (0 : Space d) (1 / 4)
  let mu : Measure (Space d) :=
    (volume : Measure (Space d)).restrict
      (Metric.ball (0 : Space d) 1)
  let : IsFiniteMeasure mu :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have hFG : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo (-delta) 0)),
      ∀ᵐ x ∂mu,
        2 * M ≤ (F t : Space d → ℝ) x + (G t : Space d → ℝ) x := by
    filter_upwards [hFsections, hGsections] with t hFt hGt
    filter_upwards [hFt, hGt] with x hFx hGx
    have hSum : (F t : Space d → ℝ) x + (G t : Space d → ℝ) x = omega := by
      rw [hFx, hGx]
      dsimp [v, w]
      ring
    calc
      2 * M ≤ omega := by dsimp [M]; linarith only [hOmega]
      _ = (F t : Space d → ℝ) x + (G t : Space d → ℝ) x := hSum.symm
  have hInnerTime : Ioo (-delta / 2) 0 ⊆ Ioo (-delta) 0 :=
    Ioo_subset_Ioo (by linarith) le_rfl
  have hInnerBall : Metric.ball (0 : Space d) (1 / 2) ⊆
      Metric.ball (0 : Space d) 2 :=
    Metric.ball_subset_ball (by norm_num)
  have hRangeInner : ∀ᵐ z ∂volume.restrict
      (Ioo (-delta / 2) 0 ×ˢ Metric.ball (0 : Space d) (1 / 2)),
      m ≤ u z ∧ u z ≤ m + omega :=
    ae_restrict_of_ae_restrict_of_subset
      (Set.prod_mono hInnerTime hInnerBall) hRange
  have hTraceDichotomy :=
    continuousOn_lp_ae_two_high_sets_half_restrict mu BQuarter
      (a := -delta) (b := 0) (M := M) (by linarith)
      F G hFcont hGcont hFG
  have hInitialHigh := hTraceDichotomy (-delta)
    ⟨le_rfl, by linarith⟩
  have hQuarterSubset : BQuarter ⊆
      Metric.ball (0 : Space d) 1 := by
    dsimp [BQuarter]
    exact Metric.ball_subset_ball (by norm_num)
  have hRestrictQuarter : mu.restrict BQuarter =
      (volume : Measure (Space d)).restrict BQuarter := by
    dsimp only [mu]
    exact Measure.restrict_restrict_of_subset hQuarterSubset
  have hmuQuarter : mu BQuarter = (volume : Measure (Space d)) BQuarter := by
    simpa only [Measure.restrict_apply_univ] using congrArg (fun m : Measure (Space d) => m univ)
      hRestrictQuarter
  rcases hInitialHigh with hHighF | hHighG
  · rw [hRestrictQuarter, hmuQuarter] at hHighF
    have hQuarterHighF :
        (1 / 2 : ℝ) * (volume : Measure (Space d)).real BQuarter ≤
          (((volume : Measure (Space d)).restrict BQuarter)
            {x | M ≤ (F (-delta) : Space d → ℝ) x}).toReal := by
      simpa only [Measure.real_def, div_eq_mul_inv, one_mul, mul_comm] using hHighF
    have hTailVHeight : ∀ᵐ t ∂volume.restrict (Ioo (-delta) 0),
        tail s 1 (0 : Space d) (fun z => negativePart (v z)) t ≤
          ENNReal.ofReal (eta * M) := by
      simpa only [v, M] using hNegativeTailV
    have hExpandedV :=
      hFAllHeights M hM hTailVHeight hQuarterHighF
    have hUpperIdentity :
        m + omega = (m + eta * M) + (1 - eta / 4) * omega := by
      rw [hThresholdEq]
      ring
    refine ⟨m + eta * M, ?_, ?_, ?_⟩
    · exact le_add_of_nonneg_right hEtaMPos.le
    · exact le_of_eq (by rw [hThresholdEq])
    · filter_upwards [hExpandedV, hRangeInner] with z hz hr
      constructor
      · dsimp [v] at hz
        linarith only [hz]
      · calc
          u z ≤ m + omega := hr.2
          _ = (m + eta * M) + (1 - eta / 4) * omega := hUpperIdentity
  · rw [hRestrictQuarter, hmuQuarter] at hHighG
    have hQuarterHighG :
        (1 / 2 : ℝ) * (volume : Measure (Space d)).real BQuarter ≤
          (((volume : Measure (Space d)).restrict BQuarter)
            {x | M ≤ (G (-delta) : Space d → ℝ) x}).toReal := by
      simpa only [Measure.real_def, div_eq_mul_inv, one_mul, mul_comm] using hHighG
    have hTailWHeight : ∀ᵐ t ∂volume.restrict (Ioo (-delta) 0),
        tail s 1 (0 : Space d) (fun z => negativePart (w z)) t ≤
          ENNReal.ofReal (eta * M) := by
      simpa only [w, M] using hNegativeTailW
    have hExpandedW :=
      hGAllHeights M hM hTailWHeight hQuarterHighG
    have hComplementIdentity :
        m + omega - eta * M = m + (1 - eta / 4) * omega := by
      rw [hThresholdEq]
      ring
    refine ⟨m, le_rfl, ?_, ?_⟩
    · exact le_add_of_nonneg_right (by positivity)
    · filter_upwards [hExpandedW, hRangeInner] with z hz hr
      constructor
      · exact hr.1
      · have hu : u z ≤ m + omega - eta * M := by
          dsimp [w] at hz
          linarith only [hz]
        calc
          u z ≤ m + omega - eta * M := hu
          _ = m + (1 - eta / 4) * omega := hComplementIdentity

end MathLeanDirichletHeatKernelBounds.Internal.Interior
