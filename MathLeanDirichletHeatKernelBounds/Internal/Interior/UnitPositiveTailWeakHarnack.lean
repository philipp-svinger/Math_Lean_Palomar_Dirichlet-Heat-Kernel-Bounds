/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Interior.UnitWeakHarnack
import MathLeanDirichletHeatKernelBounds.Internal.Interior.OriginalTailHalfMoment
import MathLeanDirichletHeatKernelBounds.Internal.Interior.HalfMomentRegularization
import MathLeanDirichletHeatKernelBounds.Internal.Interior.ReciprocalTailClearing
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.WeakSolutionTransport
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.MixedL2Embedding
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! For unforced symmetric weak solutions, later values control the positive L¹ tail on a buffered
past interval. The time-tail exponent may be any `pTail ≥ 2`, including infinity. -/

public section
noncomputable section
namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open MeasureTheory Set Filter
open MathLeanDirichletHeatKernelBounds.Internal
open MathLeanDirichletHeatKernelBounds.Internal.Variational
open scoped ENNReal NNReal Topology

/-- A data-only constant bounds the actual original tail integral by almost
every later value. Integrability of that tail is derived. Both time buffers
and the future spatial ball are fixed explicitly; no endpoint value is used. -/
theorem publicWeak_unit_positive_tail_weak_harnack_exists
    {d : ℕ} (hd : 0 < d) {s lambda Lambda : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1)
    (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (K : Kernel d), IsEllipticKernel s lambda Lambda K →
      ∀ (u : SpaceTime d → ℝ),
      IsWeakSolution s K (Ioo (-1) 1) (Metric.ball (0 : Space d) (16 / 7)) u 0 →
      ∀ pTail : ℝ≥0∞, 2 ≤ pTail →
      tailTimeNorm pTail (Ioo (-1) 1) s (8 / 7) 0 u < ∞ →
      (∀ᵐ z ∂volume.restrict (Ioo (-1) 1 ×ˢ (univ : Set (Space d))), 0 ≤ u z) →
      Integrable (fun t => (tail s (1 / 8) 0 u t).toReal)
        (volume.restrict (Ioo (-11 / 16 : ℝ) (-5 / 16))) ∧
      ∀ᵐ z ∂volume.restrict
          (Ioo (3 / 8 : ℝ) (5 / 8) ×ˢ Metric.ball (0 : Space d) (1 / 8)),
        (∫ t in Ioo (-11 / 16 : ℝ) (-5 / 16),
          (tail s (1 / 8) 0 u t).toReal) ≤ C * u z := by
  obtain ⟨ctData, hctData, ctail, hctail, ctTime, hctTime,
      chData, hchData, chTime, hchTime, hhalf⟩ :=
    publicWeak_original_tail_le_half_mass_sq hd hs0 hs1 hlambda hLambda
  obtain ⟨q, Cweak, hq, _hq0, _hq1, hCweak, hweak⟩ :=
    publicWeak_unit_weak_harnack_at_radii_exists hd hs0 hs1 hlambda hLambda
      (7 / 8) (1 / 4) (1 / 2) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  subst q
  -- All quantities in A depend only on d,s,lambda,Lambda and fixed geometry.
  let A : ℝ :=
    ((((8 * ctTime / (3 / 4) + ctData * (1 / 8 : ℝ) ^ (-2 * s)) /
        (ctail * (1 / 8 : ℝ) ^ (-2 * s))) *
      (chTime / (3 / 4) + chData * (1 / 8 : ℝ) ^ (-2 * s))) /
      ((volume : Measure (Space d)).real (Metric.ball 0 (1 / 16))) ^ 2)
  have hballvol : 0 < (volume : Measure (Space d)).real (Metric.ball 0 (1 / 16)) :=
    ENNReal.toReal_pos
      (ne_of_gt (Metric.measure_ball_pos volume (0 : Space d) (by norm_num)))
      measure_ball_lt_top.ne
  have hA : 0 < A := by
    dsimp only [A]
    exact div_pos
      (mul_pos
        (div_pos
          (add_pos (div_pos (mul_pos (by norm_num) hctTime) (by norm_num))
            (mul_pos hctData (Real.rpow_pos_of_pos (by norm_num) _)))
          (mul_pos hctail (Real.rpow_pos_of_pos (by norm_num) _)))
        (add_pos (div_pos hchTime (by norm_num))
          (mul_pos hchData (Real.rpow_pos_of_pos (by norm_num) _))))
      (sq_pos_of_pos hballvol)
  refine ⟨A * Cweak, mul_pos hA hCweak, ?_⟩
  intro K hK u hu pTail hpTail htail hnonneg
  let I : Set ℝ := Ioo (-7 / 8) (-1 / 8)
  let J : Set ℝ := Ioo (-11 / 16) (-5 / 16)
  let S : Set (Space d) := Metric.ball 0 (1 / 4)
  let P : Set (Space d) := Metric.ball 0 (16 / 7)
  let Qpast : Set (SpaceTime d) := Ioo (-15 / 16) (-1 / 16) ×ˢ Metric.ball 0 (7 / 16)
  let Qfuture : Set (SpaceTime d) := Ioo (3 / 8) (5 / 8) ×ˢ Metric.ball 0 (1 / 8)
  let μt : Measure ℝ := volume.restrict I
  let μx : Measure (Space d) := volume.restrict S
  let μ : Measure (SpaceTime d) := μt.prod μx
  let T : ℝ → ℝ := fun t => (tail s (1 / 8) 0 u t).toReal
  let Tint : ℝ := ∫ t in J, T t
  have hI : I ⊆ Ioo (-1 : ℝ) 1 := by
    intro t ht
    constructor <;> dsimp only [I, mem_Ioo] at ht <;> linarith only [ht.1, ht.2]
  have hJI : J ⊆ I := by
    intro t ht
    constructor <;> dsimp only [J, mem_Ioo] at ht <;> linarith only [ht.1, ht.2]
  have hSP : S ⊆ P := Metric.ball_subset_ball (by norm_num)
  have huI : IsWeakSolution s K I P u 0 :=
    IsWeakSolution.restrict s K (Ioo (-1) 1) I P P u 0 hu
      isOpen_Ioo hI Metric.isOpen_ball (Subset.refl _)
  have htailI : tailTimeNorm pTail I s (8 / 7) 0 u < ∞ :=
    (eLpNorm_mono_measure _ (Measure.restrict_mono hI le_rfl)).trans_lt htail
  have hnonnegI : ∀ᵐ z ∂volume.restrict (I ×ˢ (univ : Set (Space d))), 0 ≤ u z :=
    hnonneg.filter_mono (ae_mono
      (Measure.restrict_mono (prod_mono_left hI) le_rfl))
  let : IsFiniteMeasure μt := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure μx := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  let : IsFiniteMeasure μ := inferInstance
  have humP : AEStronglyMeasurable u (volume.restrict (I ×ˢ P)) :=
    huI.2.2.2.1.mono_measure
      (Measure.restrict_mono (prod_mono_right (subset_univ P)) le_rfl)
  have huL2P : MemLp u 2 (volume.restrict (I ×ˢ P)) :=
    memLp_two_of_finite_mixedLpNorm 2 2 le_rfl le_rfl I measure_Ioo_lt_top
      P measure_ball_lt_top u humP huI.2.2.2.2.2.2.1
  have hμ : μ = volume.restrict (I ×ˢ S) :=
    (spacetime_restrict_eq_prod I S).symm
  have huL2 : MemLp u 2 μ := by
    rw [hμ]
    exact huL2P.mono_measure (Measure.restrict_mono (prod_mono_right hSP) le_rfl)
  have hu0μ : ∀ᵐ z ∂μ, 0 ≤ u z := by
    rw [hμ]
    exact hnonnegI.filter_mono (ae_mono
      (Measure.restrict_mono (prod_mono_right (subset_univ S)) le_rfl))
  -- Every nested regularized mass is an actual finite product integral.
  have hregularized (n : ℕ) :
      Integrable T (volume.restrict I) ∧
      Tint ≤ A * (∫ z, (u z + (1 / 2 : ℝ) ^ n) ^ (1 / 2 : ℝ) ∂μ) ^ 2 := by
    have hε : 0 < (1 / 2 : ℝ) ^ n := pow_pos (by norm_num) n
    have hpower : Integrable
        (fun z => (u z + (1 / 2 : ℝ) ^ n) ^ (1 / 2 : ℝ)) μ :=
      (regularized_half_moments_product u huL2 hu0μ _ hε).2.1
    have hmass :
        (∫ t in I, ∫ x in S,
          (u (t, x) + (1 / 2 : ℝ) ^ n) ^ (1 / 2 : ℝ)) =
        ∫ z, (u z + (1 / 2 : ℝ) ^ n) ^ (1 / 2 : ℝ) ∂μ :=
      (integral_prod _ hpower).symm
    have hfixed := hhalf (0 : Space d) 1 (by norm_num) (1 / 8)
      (by norm_num) (by norm_num) (-7 / 8) (-1 / 8) (by norm_num)
      K hK u (by simpa only [mul_one] using huI) pTail hpTail
      (by simpa only [mul_one] using htailI) hnonnegI _ hε
    have hfixed' : Integrable T (volume.restrict I) ∧
        Tint ≤ A * (∫ t in I, ∫ x in S,
          (u (t, x) + (1 / 2 : ℝ) ^ n) ^ (1 / 2 : ℝ)) ^ 2 := by
      convert hfixed using 1; norm_num [T, Tint, I, J, S, A]
    rw [hmass] at hfixed'
    exact hfixed'
  -- Relocation and the nonzero extended exponent certify AE finiteness
  -- before converting the original extended tail to its real values.
  have hp1 : (1 : ℝ≥0∞) ≤ pTail := (by norm_num : (1 : ℝ≥0∞) ≤ 2).trans hpTail
  have hp0 : pTail ≠ 0 := ne_of_gt
    (lt_of_lt_of_le (by norm_num : (0 : ℝ≥0∞) < 2) hpTail)
  have hTailR : tailTimeNorm pTail I s (1 / 8) 0 u < ∞ :=
    publicWeak_physical_ordinaryTailTimeNorm_lt_top hd hs0 (0 : Space d)
      (16 / 7) (by norm_num) K u 0 huI pTail hp1
      (by simpa only [show (16 / 7 : ℝ) / 2 = 8 / 7 by norm_num] using htailI)
      0 (1 / 8) (by norm_num)
  have hTlp : MemLp T pTail μt := by
    rw [memLp_iff_eLpNorm_of_ne_zero hp0]
    rw [eLpNorm_toReal_of_lt_top μt pTail hp0 _ hTailR]
    exact hTailR
  have hTint : Integrable T (volume.restrict J) :=
    (MemLp.integrable hp1 hTlp).mono_measure (Measure.restrict_mono hJI le_rfl)
  obtain ⟨_hhalfInt, hnorm⟩ := actual_half_power_eLpNorm_eq_square_integral huL2 hu0μ
  have hlimit := (actual_half_power_regularization_tendsto huL2 hu0μ).2
  have hlimitSq : Tendsto
      (fun n : ℕ => A * (∫ z, (u z + (1 / 2 : ℝ) ^ n) ^ (1 / 2 : ℝ) ∂μ) ^ 2)
      atTop (𝓝 (A * (∫ z, (u z) ^ (1 / 2 : ℝ) ∂μ) ^ 2)) :=
    (hlimit.pow 2).const_mul A
  have hlimBound : Tint ≤ A * (∫ z, (u z) ^ (1 / 2 : ℝ) ∂μ) ^ 2 :=
    ge_of_tendsto' hlimitSq (fun n => (hregularized n).2)
  have hsmallPast : I ×ˢ S ⊆ Qpast := by
    intro z hz
    refine ⟨⟨?_, ?_⟩, Metric.ball_subset_ball (by norm_num : (1 / 4 : ℝ) ≤ 7 / 16) hz.2⟩
    · change (-15 / 16 : ℝ) < z.1
      have hz1 := hz.1.1
      change (-7 / 8 : ℝ) < z.1 at hz1
      linarith only [hz1]
    · change z.1 < (-1 / 16 : ℝ)
      have hz2 := hz.1.2
      change z.1 < (-1 / 8 : ℝ) at hz2
      linarith only [hz2]
  have hnormMono : eLpNorm u (ENNReal.ofReal (1 / 2 : ℝ)) μ ≤
      eLpNorm u (ENNReal.ofReal (1 / 2 : ℝ)) (volume.restrict Qpast) := by
    rw [hμ]
    exact eLpNorm_mono_measure u (Measure.restrict_mono hsmallPast le_rfl)
  have hweakActual := hweak K hK u hu pTail hpTail htail hnonneg
  have hweakFixed :
      eLpNorm u (ENNReal.ofReal (1 / 2 : ℝ)) (volume.restrict Qpast) < ∞ ∧
      ∀ᵐ z ∂volume.restrict Qfuture,
        eLpNorm u (ENNReal.ofReal (1 / 2 : ℝ)) (volume.restrict Qpast) ≤
          ENNReal.ofReal (Cweak * u z) := by
    convert hweakActual using 1 <;> norm_num [Qpast, Qfuture]
  have hfutureP : Qfuture ⊆ Ioo (-1 : ℝ) 1 ×ˢ (univ : Set (Space d)) := by
    intro z hz
    refine ⟨⟨?_, ?_⟩, mem_univ _⟩ <;>
      dsimp only [Qfuture, mem_prod, mem_Ioo] at hz <;> linarith only [hz.1.1, hz.1.2]
  have hu0Future : ∀ᵐ z ∂volume.restrict Qfuture, 0 ≤ u z :=
    hnonneg.filter_mono (ae_mono (Measure.restrict_mono hfutureP le_rfl))
  refine ⟨hTint, ?_⟩
  filter_upwards [hweakFixed.2, hu0Future] with z hz hz0
  apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (mul_pos hA hCweak).le hz0)).mp
  calc
    ENNReal.ofReal Tint ≤
        ENNReal.ofReal (A * (∫ z, (u z) ^ (1 / 2 : ℝ) ∂μ) ^ 2) :=
      ENNReal.ofReal_le_ofReal hlimBound
    _ = ENNReal.ofReal A * eLpNorm u (ENNReal.ofReal (1 / 2 : ℝ)) μ := by
      rw [ENNReal.ofReal_mul hA.le, hnorm]
    _ ≤ ENNReal.ofReal A *
        eLpNorm u (ENNReal.ofReal (1 / 2 : ℝ)) (volume.restrict Qpast) :=
      mul_le_mul_of_nonneg_left hnormMono (show 0 ≤ ENNReal.ofReal A from bot_le)
    _ ≤ ENNReal.ofReal A * ENNReal.ofReal (Cweak * u z) :=
      mul_le_mul_of_nonneg_left hz (show 0 ≤ ENNReal.ofReal A from bot_le)
    _ = ENNReal.ofReal ((A * Cweak) * u z) := by
      rw [← ENNReal.ofReal_mul hA.le, mul_assoc]

end MathLeanDirichletHeatKernelBounds.Internal.Interior
