/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.Tails
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.CylinderAverages
import Mathlib.MeasureTheory.Integral.Prod

/-! Bounded spacetime data give an actual finite and square-integrable centered
modified tail, with its literal moving ball mean. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications

open MeasureTheory Set Metric
open scoped ENNReal
open MathLeanDirichletHeatKernelBounds.Internal

variable {d : ℕ}

private theorem centeredModifiedTail_bound_of_slice_bound
    (hd : 0 < d) {s alpha : ℝ} (halpha2s : alpha < 2 * s)
    (x₀ : Space d) {R U : ℝ} (hR : 0 < R) (hU : 0 ≤ U)
    (B : Set (Space d)) (u : SpaceTime d → ℝ) (t : ℝ)
    (hu : AEMeasurable (fun y : Space d => u (t, y)) (volume : Measure (Space d)))
    (hbound : ∀ᵐ y ∂(volume : Measure (Space d)), |u (t, y)| ≤ U) :
    modifiedTail s alpha B R x₀
      (fun z => u z - (⨍ y in ball x₀ R, u (t, y) ∂volume)) t ≤
      ENNReal.ofReal
        ((2 * (d : ℝ) * (volume : Measure (Space d)).real (ball 0 1) /
          (2 * s - alpha)) * U) := by
  let μB : Measure (Space d) :=
    (volume : Measure (Space d)).restrict (ball x₀ R)
  let m : ℝ := ⨍ y in ball x₀ R, u (t, y) ∂volume
  let beta : ℝ := -(d : ℝ) - 2 * s + alpha
  let C : ℝ := 2 * (d : ℝ) * (volume : Measure (Space d)).real (ball 0 1) /
    (2 * s - alpha)
  have hbeta : beta < -(d : ℝ) := by
    dsimp [beta]
    linarith
  have hUnitVol : 0 < (volume : Measure (Space d)).real (ball 0 1) :=
    unit_ball_volume_real_pos hd
  have h2U : 0 ≤ 2 * U := by positivity
  have hBfinite : μB Set.univ < ∞ := by
    dsimp [μB]
    simpa only [Measure.restrict_apply_univ, measurableSet_ball] using
      (ball_volume_pos_finite x₀ hR).2
  have hBmeasure : μB Set.univ ≠ 0 := by
    simpa only [μB, Measure.restrict_apply_univ, measurableSet_ball] using
      (ball_volume_pos_finite x₀ hR).1.ne'
  let : IsFiniteMeasure μB := ⟨hBfinite⟩
  have hBreal : μB.real Set.univ =
      (volume : Measure (Space d)).real (ball x₀ R) := by
    simp [μB, Measure.real_def]
  have hBrealPos : 0 < μB.real Set.univ := by
    rw [hBreal, ball_volume_real_eq_radius_pow hd x₀ hR]
    exact mul_pos (pow_pos hR _) hUnitVol
  let : NeZero μB := ⟨by
    intro hzero
    have hzeroUniv : μB Set.univ = 0 := by rw [hzero]; simp
    exact hBmeasure hzeroUniv
  ⟩
  have huInt : Integrable (fun y : Space d => u (t, y)) μB := by
    apply Integrable.mono' (integrable_const U)
    · exact hu.aestronglyMeasurable.restrict
    · filter_upwards [ae_restrict_of_ae hbound] with y hy
      simpa only [Real.norm_eq_abs, abs_of_nonneg hU] using hy
  have hmeanAbs : |m| ≤ ⨍ y in ball x₀ R, |u (t, y)| ∂volume := by
    simpa only [μB, m, sub_zero] using
      (MathLeanDirichletHeatKernelBounds.Internal.abs_average_sub_le_average_abs
        μB (fun y : Space d => u (t, y)) huInt 0)
  have huAbsInt : Integrable (fun y : Space d => |u (t, y)|) μB := huInt.abs
  have huAbsIntegralLe :
      (∫ y : Space d, |u (t, y)| ∂μB) ≤ U * μB.real Set.univ := by
    calc
      _ ≤ ∫ y : Space d, U ∂μB := integral_mono_ae huAbsInt (integrable_const U) (by
        filter_upwards [ae_restrict_of_ae hbound] with y hy
        exact hy)
      _ = U * μB.real Set.univ := by
        simp only [integral_const, smul_eq_mul]
        ring
  have haverageMeasure :
      μB.real Set.univ * (⨍ y : Space d, |u (t, y)| ∂μB) =
        ∫ y : Space d, |u (t, y)| ∂μB := by
    simpa only [smul_eq_mul] using
      (measure_smul_average μB (fun y : Space d => |u (t, y)|))
  have haverageAbsLe : (⨍ y : Space d, |u (t, y)| ∂μB) ≤ U := by
    apply (mul_le_mul_iff_of_pos_left hBrealPos).mp
    rw [haverageMeasure]
    simpa only [mul_comm] using huAbsIntegralLe
  have hmeanBound : |m| ≤ U := by
    exact hmeanAbs.trans (by simpa only [μB] using haverageAbsLe)
  have hcenterBound : ∀ᵐ y ∂(volume : Measure (Space d)),
      |u (t, y) - m| ≤ 2 * U := by
    filter_upwards [hbound] with y hy
    calc
      |u (t, y) - m| ≤ |u (t, y)| + |m| := abs_sub _ _
      _ ≤ U + U := add_le_add hy hmeanBound
      _ = 2 * U := by ring
  have hRpow : 0 ≤ R ^ (2 * s - alpha) :=
    Real.rpow_nonneg hR.le _
  have hSbound :
      (∫⁻ y in B \ ball x₀ R,
        ENNReal.ofReal (|u (t, y) - m| * ‖y - x₀‖ ^ beta)) ≤
      ENNReal.ofReal (2 * U) *
        ENNReal.ofReal ((d : ℝ) *
          (volume : Measure (Space d)).real (ball 0 1) *
            (R ^ (alpha - 2 * s) / (2 * s - alpha))) := by
    have hpoint : ∀ᵐ y ∂(volume : Measure (Space d)).restrict
        (B \ ball x₀ R),
        ENNReal.ofReal (|u (t, y) - m| * ‖y - x₀‖ ^ beta) ≤
          ENNReal.ofReal (2 * U * ‖y - x₀‖ ^ beta) := by
      filter_upwards [ae_restrict_of_ae hcenterBound] with y hy
      apply ENNReal.ofReal_le_ofReal
      exact mul_le_mul_of_nonneg_right hy
        (Real.rpow_nonneg (norm_nonneg _) _)
    calc
      _ ≤ ∫⁻ y in B \ ball x₀ R,
          ENNReal.ofReal (2 * U * ‖y - x₀‖ ^ beta) := lintegral_mono_ae hpoint
      _ ≤ ∫⁻ y in (ball x₀ R)ᶜ,
          ENNReal.ofReal (2 * U * ‖y - x₀‖ ^ beta) := by
        apply lintegral_mono'
          (Measure.restrict_mono (by
            intro y hy
            exact hy.2) le_rfl)
        exact le_rfl
      _ = ENNReal.ofReal (2 * U) *
          ∫⁻ y in (ball x₀ R)ᶜ, ENNReal.ofReal (‖y - x₀‖ ^ beta) := by
        simp_rw [ENNReal.ofReal_mul h2U]
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ = ENNReal.ofReal (2 * U) *
          ENNReal.ofReal ((d : ℝ) *
            (volume : Measure (Space d)).real (ball 0 1) *
              (R ^ (alpha - 2 * s) / (2 * s - alpha)) : ℝ) := by
        rw [lintegral_norm_rpow_compl_ball hd hbeta x₀ hR]
        have hnum : (d : ℝ) + beta = alpha - 2 * s := by
          dsimp [beta]
          ring
        have hden : -(d : ℝ) - beta = 2 * s - alpha := by
          dsimp [beta]
          ring
        rw [hnum, hden]
  have hcancel : R ^ (2 * s - alpha) * R ^ (alpha - 2 * s) = 1 := by
    rw [← Real.rpow_add hR]
    have hexp : 2 * s - alpha + (alpha - 2 * s) = 0 := by ring
    rw [hexp, Real.rpow_zero]
  have hprod :
      ENNReal.ofReal (R ^ (2 * s - alpha)) *
        (ENNReal.ofReal (2 * U) *
          ENNReal.ofReal ((d : ℝ) *
            (volume : Measure (Space d)).real (ball 0 1) *
              (R ^ (alpha - 2 * s) / (2 * s - alpha)))) =
        ENNReal.ofReal (C * U) := by
    rw [← ENNReal.ofReal_mul h2U, ← ENNReal.ofReal_mul hRpow]
    congr 1
    dsimp [C]
    rw [div_eq_mul_inv]
    calc
      R ^ (2 * s - alpha) *
          (2 * U * ((d : ℝ) * (volume : Measure (Space d)).real (ball 0 1) *
            (R ^ (alpha - 2 * s) * (2 * s - alpha)⁻¹))) =
        ((2 * (d : ℝ) * (volume : Measure (Space d)).real (ball 0 1)) *
          (2 * s - alpha)⁻¹ * U) *
          (R ^ (2 * s - alpha) * R ^ (alpha - 2 * s)) := by ring
      _ = ((2 * (d : ℝ) * (volume : Measure (Space d)).real (ball 0 1)) *
          (2 * s - alpha)⁻¹ * U) := by rw [hcancel, mul_one]
      _ = _ := by ring
  change ENNReal.ofReal (R ^ (2 * s - alpha)) *
      (∫⁻ y in B \ ball x₀ R,
        ENNReal.ofReal (|u (t, y) - m| *
          ‖y - x₀‖ ^ (-(d : ℝ) - 2 * s + alpha))) ≤
      ENNReal.ofReal (C * U)
  calc
    _ ≤ ENNReal.ofReal (R ^ (2 * s - alpha)) *
        (ENNReal.ofReal (2 * U) *
          ENNReal.ofReal ((d : ℝ) *
            (volume : Measure (Space d)).real (ball 0 1) *
              (R ^ (alpha - 2 * s) / (2 * s - alpha)))) :=
      mul_le_mul_of_nonneg_left hSbound zero_le
    _ = ENNReal.ofReal (C * U) := hprod

/-- A bounded spacetime function has an actual finite centered modified tail
for almost every time. Its real-valued tail belongs to `L²` on every bounded
open interval. The coefficient depends only on dimension, `s`, and `alpha`;
the estimate uses the literal time-dependent average over `ball x₀ R`. -/
theorem bounded_centeredModifiedTail_time_memLp_two
    (hd : 0 < d) {s alpha : ℝ} (_hs : 0 < s)
    (_halpha : 0 ≤ alpha) (halpha2s : alpha < 2 * s) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (a b : ℝ), a < b →
        ∀ (B : Set (Space d)) (x₀ : Space d) (R U : ℝ),
          0 < R → 0 ≤ U →
          ∀ (u : SpaceTime d → ℝ),
            AEStronglyMeasurable u
              ((volume : Measure (SpaceTime d)).restrict
                (Ioo a b ×ˢ (Set.univ : Set (Space d)))) →
            (∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict
                (Ioo a b ×ˢ (Set.univ : Set (Space d))), |u z| ≤ U) →
            (∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioo a b),
              modifiedTail s alpha B R x₀
                (fun z => u z - (⨍ y in ball x₀ R, u (t, y) ∂volume)) t ≤
              ENNReal.ofReal (C * U)) ∧
            (∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioo a b),
              modifiedTail s alpha B R x₀
                (fun z => u z - (⨍ y in ball x₀ R, u (t, y) ∂volume)) t < ∞) ∧
            MemLp
              (fun t : ℝ =>
                (modifiedTail s alpha B R x₀
                  (fun z => u z - (⨍ y in ball x₀ R, u (t, y) ∂volume)) t).toReal)
              2 ((volume : Measure ℝ).restrict (Ioo a b)) := by
  let C : ℝ := 2 * (d : ℝ) *
    (volume : Measure (Space d)).real (ball 0 1) / (2 * s - alpha)
  have hgap : 0 < 2 * s - alpha := by linarith
  have hUnitVol : 0 < (volume : Measure (Space d)).real (ball 0 1) :=
    unit_ball_volume_real_pos hd
  have hC : 0 < C := by
    dsimp [C]
    exact div_pos
      (mul_pos (mul_pos (by norm_num : (0 : ℝ) < 2)
        (Nat.cast_pos.mpr hd)) hUnitVol) hgap
  refine ⟨C, hC, ?_⟩
  intro a b hab B x₀ R U hR hU u hu hUbound
  let I : Set ℝ := Ioo a b
  let μI : Measure ℝ := (volume : Measure ℝ).restrict I
  let V : SpaceTime d → ℝ := hu.mk u
  let m : ℝ → ℝ := fun t => ⨍ y in ball x₀ R, u (t, y) ∂volume
  let mV : ℝ → ℝ := fun t => ⨍ y in ball x₀ R, V (t, y) ∂volume
  let centered : SpaceTime d → ℝ := fun z => u z - m z.1
  let centeredV : SpaceTime d → ℝ := fun z => V z - mV z.1
  let tail : ℝ → ℝ≥0∞ := fun t => modifiedTail s alpha B R x₀ centered t
  let tailV : ℝ → ℝ≥0∞ := fun t => modifiedTail s alpha B R x₀ centeredV t
  have hUsec : ∀ᵐ t ∂μI,
      (fun y : Space d => u (t, y)) =ᵐ[(volume : Measure (Space d))]
        (fun y => V (t, y)) := by
    simpa only [I, μI, Measure.restrict_univ, Filter.EventuallyEq] using
      ae_slices_of_ae_spacetime_restrict hu.ae_eq_mk
  have hUboundSec : ∀ᵐ t ∂μI,
      ∀ᵐ y ∂(volume : Measure (Space d)), |u (t, y)| ≤ U := by
    simpa only [I, μI, Measure.restrict_univ] using
      ae_slices_of_ae_spacetime_restrict hUbound
  have huAEMeasSec : ∀ᵐ t ∂μI,
      AEMeasurable (fun y : Space d => u (t, y)) (volume : Measure (Space d)) := by
    filter_upwards [hUsec] with t ht
    exact ((hu.measurable_mk.comp
      (measurable_const.prodMk measurable_id)).aemeasurable).congr ht.symm
  have hTailBound : ∀ᵐ t ∂μI, tail t ≤ ENNReal.ofReal (C * U) := by
    filter_upwards [hUboundSec, huAEMeasSec] with t htBound htMeas
    dsimp [tail, centered, m]
    exact centeredModifiedTail_bound_of_slice_bound hd halpha2s
      x₀ hR hU B u t htMeas htBound
  have hmV : Measurable mV := by
    have hJ : Measurable (fun t : ℝ =>
        ∫ y, V (t, y) ∂(volume : Measure (Space d)).restrict (ball x₀ R)) := by
      have hjoint : StronglyMeasurable (fun z : ℝ × Space d => V z) :=
        hu.measurable_mk.stronglyMeasurable
      exact hjoint.integral_prod_right'.measurable
    have haverage : mV = fun t =>
        (((volume : Measure (Space d)).restrict (ball x₀ R)).real Set.univ)⁻¹ *
          ∫ y, V (t, y) ∂(volume : Measure (Space d)).restrict (ball x₀ R) := by
      funext t
      dsimp [mV]
      rw [average_eq, smul_eq_mul]
    rw [haverage]
    exact measurable_const.mul hJ
  have hmean : m =ᵐ[μI] mV := by
    filter_upwards [hUsec] with t ht
    dsimp [m, mV]
    rw [average_eq, average_eq, smul_eq_mul, smul_eq_mul]
    congr 1
    apply integral_congr_ae
    exact ht.filter_mono (ae_mono Measure.restrict_le_self)
  have hcenterSec : ∀ᵐ t ∂μI,
      (fun y : Space d => centered (t, y)) =ᵐ[volume]
        (fun y => centeredV (t, y)) := by
    filter_upwards [hUsec, hmean] with t ht huMean
    filter_upwards [ht] with y hy
    dsimp [centered, centeredV]
    rw [hy, huMean]
  have htailEq : tail =ᵐ[μI] tailV := by
    filter_upwards [hcenterSec] with t ht
    exact modifiedTail_congr_ae s alpha B R x₀ t ht
  have htailVMeas : Measurable tailV := by
    apply measurable_modifiedTail_time s alpha B R x₀
    exact hu.measurable_mk.sub (hmV.comp measurable_fst)
  have htailVToRealMeas : Measurable (fun t => (tailV t).toReal) :=
    ENNReal.measurable_toReal.comp htailVMeas
  have htailToRealMeas : AEStronglyMeasurable
      (fun t => (tail t).toReal) μI := by
    apply (htailVToRealMeas.aestronglyMeasurable.restrict).congr
    filter_upwards [htailEq] with t ht
    exact congrArg ENNReal.toReal ht.symm
  have hTailFinite : ∀ᵐ t ∂μI, tail t < ∞ := by
    filter_upwards [hTailBound] with t ht
    exact lt_of_le_of_lt ht ENNReal.ofReal_lt_top
  have hTailToRealBound : ∀ᵐ t ∂μI,
      ‖(tail t).toReal‖ ≤ C * U := by
    filter_upwards [hTailBound] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
    have ht' := ENNReal.toReal_mono ENNReal.ofReal_ne_top ht
    simpa only [ENNReal.toReal_ofReal (mul_nonneg hC.le hU)] using ht'
  have : IsFiniteMeasure μI := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  refine ⟨hTailBound, hTailFinite, ?_⟩
  exact MemLp.of_bound htailToRealMeas (C * U) hTailToRealBound

end MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications
