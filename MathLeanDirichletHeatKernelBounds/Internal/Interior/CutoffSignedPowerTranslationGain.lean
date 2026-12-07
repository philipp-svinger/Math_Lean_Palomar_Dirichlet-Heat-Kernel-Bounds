/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.EnergyCutoff
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.EnergyTranslation
import MathLeanDirichletHeatKernelBounds.Internal.Interior.SignedPowerDifference
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! A local finite-`L^(p+1)` difference estimate from generic global `Hˢ`
regularity of a fixed cutoff times the signed power. This is an analytic leaf;
it does not derive the cutoff regularity input from a PDE. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open MeasureTheory
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ENNReal NNReal

/-- On the inner ball, the actual `L^(p+1)` spatial difference is controlled
by the global fractional energy of the actual ball-cutoff signed power. The
hypothesis is generic analytic `Hˢ` data, not a PDE-produced estimate. The
constant depends only on `d`, `s`, and `p`, and is selected before `w` and `h`.
-/
theorem cutoff_signed_power_translation_gain_exists {d : ℕ}
    (hd : 0 < d) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (p : ℝ) (hp : 1 ≤ p) :
    ∃ C : ℝ, 0 < C ∧ ∀ (w : Space d → ℝ),
      AEStronglyMeasurable w (volume : Measure (Space d)) →
      MemHs s (fun x =>
        ballCutoff (0 : Space d) (1 / 4) (by norm_num) x *
          (|w x| ^ ((p - 1) / 2) * w x)) →
      ∀ h : Space d, ‖h‖ ≤ (1 / 16 : ℝ) →
        MemLp (fun x => w (x + h) - w x) (ENNReal.ofReal (p + 1))
          ((volume : Measure (Space d)).restrict
            (Metric.ball (0 : Space d) (1 / 16 : ℝ))) ∧
        (eLpNorm (fun x => w (x + h) - w x)
          (ENNReal.ofReal (p + 1))
          ((volume : Measure (Space d)).restrict
            (Metric.ball (0 : Space d) (1 / 16 : ℝ)))) ^ (p + 1) ≤
          ENNReal.ofReal (C * ‖h‖ ^ (2 * s) *
            (fractionalEnergy s Set.univ Set.univ
              (fun x => ballCutoff (0 : Space d) (1 / 4) (by norm_num) x *
                (|w x| ^ ((p - 1) / 2) * w x))).toReal) := by
  obtain ⟨C₂, hC₂, htranslation⟩ := translation_L2_bound hd hs0 hs1
  let q : ℝ := p + 1
  let A : ℝ := (2 : ℝ) ^ (p - 1)
  let C : ℝ := A * C₂
  have hq : 0 < q := by dsimp [q]; linarith
  have hA : 0 ≤ A := by
    dsimp [A]
    exact Real.rpow_nonneg (by norm_num) _
  have hC : 0 < C := by
    dsimp [C, A]
    exact mul_pos (Real.rpow_pos_of_pos (by norm_num) _) hC₂
  refine ⟨C, hC, ?_⟩
  intro w hw hVcutInput h hh
  let η : Space d → ℝ :=
    ballCutoff (0 : Space d) (1 / 4) (by norm_num)
  let Vcut : Space d → ℝ := fun x =>
    η x * (|w x| ^ ((p - 1) / 2) * w x)
  let B : Set (Space d) := Metric.ball (0 : Space d) (1 / 16 : ℝ)
  let μ : Measure (Space d) := (volume : Measure (Space d)).restrict B
  let delta : Space d → ℝ := fun x => w (h + x) - w x
  change MemHs s Vcut at hVcutInput
  have hdeltaShift : AEStronglyMeasurable (fun x : Space d => w (h + x))
      (volume : Measure (Space d)) :=
    hw.comp_measurePreserving (measurePreserving_vadd h
      (volume : Measure (Space d)))
  have hdelta : AEStronglyMeasurable delta (volume : Measure (Space d)) := by
    exact hdeltaShift.sub hw
  have hdeltaLocal : AEStronglyMeasurable delta μ := hdelta.restrict
  have hBmeas : MeasurableSet B := by
    dsimp [B]
    exact measurableSet_ball
  have hcutoff_one_inner (x : Space d) (hx : x ∈ B) : η x = 1 := by
    have hxnorm : ‖x‖ < (1 / 16 : ℝ) := by
      simpa only [B, Metric.mem_ball, dist_eq_norm, sub_zero] using hx
    have hxclosed : x ∈ Metric.closedBall (0 : Space d) (1 / 8 : ℝ) := by
      rw [Metric.mem_closedBall, dist_eq_norm, sub_zero]
      exact le_trans hxnorm.le (by norm_num : (1 / 16 : ℝ) ≤ 1 / 8)
    have hxcut : x ∈ Metric.closedBall (0 : Space d) ((1 / 4 : ℝ) / 2) := by
      have hr : (1 / 4 : ℝ) / 2 = 1 / 8 := by norm_num
      simpa only [hr] using hxclosed
    exact ballCutoff_one (0 : Space d) (1 / 4) (by norm_num) hxcut
  have hcutoff_one_shift (x : Space d) (hx : x ∈ B) : η (h + x) = 1 := by
    have hxnorm : ‖x‖ < (1 / 16 : ℝ) := by
      simpa only [B, Metric.mem_ball, dist_eq_norm, sub_zero] using hx
    have hshiftclosed : h + x ∈ Metric.closedBall (0 : Space d) (1 / 8 : ℝ) := by
      rw [Metric.mem_closedBall, dist_eq_norm, sub_zero]
      calc
        ‖h + x‖ ≤ ‖h‖ + ‖x‖ := norm_add_le h x
        _ ≤ (1 / 16 : ℝ) + (1 / 16 : ℝ) := add_le_add hh hxnorm.le
        _ = 1 / 8 := by norm_num
    have hxcut : h + x ∈ Metric.closedBall (0 : Space d) ((1 / 4 : ℝ) / 2) := by
      have hr : (1 / 4 : ℝ) / 2 = 1 / 8 := by norm_num
      simpa only [hr] using hshiftclosed
    exact ballCutoff_one (0 : Space d) (1 / 4) (by norm_num) hxcut
  have hfactorPoint (x : Space d) (hx : x ∈ B) :
      ENNReal.ofReal (|delta x| ^ q) ≤
        ENNReal.ofReal A *
          ENNReal.ofReal ((Vcut (h + x) - Vcut x) ^ 2) := by
    have hVx : Vcut x = |w x| ^ ((p - 1) / 2) * w x := by
      simp only [Vcut, hcutoff_one_inner x hx, one_mul]
    have hVshift : Vcut (h + x) =
        |w (h + x)| ^ ((p - 1) / 2) * w (h + x) := by
      simp only [Vcut, hcutoff_one_shift x hx, one_mul]
    rw [← ENNReal.ofReal_mul hA]
    apply ENNReal.ofReal_le_ofReal
    calc
      |delta x| ^ q ≤ A *
          ((|w (h + x)| ^ ((p - 1) / 2) * w (h + x)) -
            (|w x| ^ ((p - 1) / 2) * w x)) ^ 2 := by
        simpa only [delta, q, A] using
          signed_power_difference_gain p (w (h + x)) (w x) hp
      _ = A * (Vcut (h + x) - Vcut x) ^ 2 := by
        rw [← hVshift, ← hVx]
  have hfactorAE : ∀ᵐ x ∂μ,
      ENNReal.ofReal (|delta x| ^ q) ≤
        ENNReal.ofReal A *
          ENNReal.ofReal ((Vcut (h + x) - Vcut x) ^ 2) := by
    filter_upwards [ae_restrict_mem hBmeas] with x hx
    exact hfactorPoint x hx
  have hmoment :
      (∫⁻ x in B, ENNReal.ofReal (|delta x| ^ q)) ≤
        ENNReal.ofReal A *
          ∫⁻ x : Space d,
            ENNReal.ofReal ((Vcut (h + x) - Vcut x) ^ 2) := by
    calc
      _ ≤ ∫⁻ x in B,
          ENNReal.ofReal A * ENNReal.ofReal ((Vcut (h + x) - Vcut x) ^ 2) :=
            lintegral_mono_ae hfactorAE
      _ ≤ ∫⁻ x : Space d,
          ENNReal.ofReal A * ENNReal.ofReal ((Vcut (h + x) - Vcut x) ^ 2) :=
            by simpa only [Measure.restrict_univ] using
              (lintegral_mono_set (μ := (volume : Measure (Space d)))
                (f := fun x => ENNReal.ofReal A *
                  ENNReal.ofReal ((Vcut (h + x) - Vcut x) ^ 2))
                (Set.subset_univ B))
      _ = _ := by rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hshiftSq := translation_L2_lintegral_sq_concrete s Vcut hVcutInput h
  have hmomentBound :
      (∫⁻ x in B, ENNReal.ofReal (|delta x| ^ q)) ≤
        ENNReal.ofReal (C * ‖h‖ ^ (2 * s) *
          (fractionalEnergy s Set.univ Set.univ Vcut).toReal) := by
    calc
      _ ≤ ENNReal.ofReal A *
          ∫⁻ x : Space d, ENNReal.ofReal ((Vcut (h + x) - Vcut x) ^ 2) := hmoment
      _ = ENNReal.ofReal A *
          ENNReal.ofReal
            (‖Hs.toL2 s (Hs.translate s h (Hs.ofMemHs s Vcut hVcutInput)) -
              Hs.toL2 s (Hs.ofMemHs s Vcut hVcutInput)‖ ^ 2) := by
          rw [hshiftSq]
      _ = ENNReal.ofReal
          (A * ‖Hs.toL2 s (Hs.translate s h (Hs.ofMemHs s Vcut hVcutInput)) -
            Hs.toL2 s (Hs.ofMemHs s Vcut hVcutInput)‖ ^ 2) :=
          (ENNReal.ofReal_mul hA).symm
      _ ≤ ENNReal.ofReal
          (A * (C₂ * ‖h‖ ^ (2 * s) *
            (fractionalEnergy s Set.univ Set.univ Vcut).toReal)) := by
          apply ENNReal.ofReal_le_ofReal
          exact mul_le_mul_of_nonneg_left (htranslation Vcut hVcutInput h) hA
      _ = ENNReal.ofReal (C * ‖h‖ ^ (2 * s) *
          (fractionalEnergy s Set.univ Set.univ Vcut).toReal) := by
          congr 1
          dsimp [C]
          ring
  have hmomentTop :
      (∫⁻ x in B, ENNReal.ofReal (|delta x| ^ q)) < ∞ :=
    hmomentBound.trans_lt ENNReal.ofReal_lt_top
  have hqReal : (ENNReal.ofReal q).toReal = q :=
    ENNReal.toReal_ofReal hq.le
  have hqZero : ENNReal.ofReal q ≠ 0 :=
    ENNReal.ofReal_ne_zero_iff.mpr hq
  have hqTop : ENNReal.ofReal q ≠ ∞ := ENNReal.ofReal_ne_top
  have hdeltaNormTop : eLpNorm delta (ENNReal.ofReal q) μ < ∞ := by
    apply (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top
      (p := ENNReal.ofReal q) (μ := μ) hqZero hqTop hdeltaLocal).2
    rw [hqReal]
    have hmomentEq :
        (∫⁻ x in B, ‖delta x‖ₑ ^ q) =
          ∫⁻ x in B, ENNReal.ofReal (|delta x| ^ q) := by
      apply lintegral_congr
      intro x
      simp only [Real.eNorm_eq_ofReal_abs,
        ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq.le]
    rw [hmomentEq]
    exact hmomentTop
  have hdeltaMem : MemLp delta (ENNReal.ofReal q) μ :=
    (memLp_iff_eLpNorm_of_ne_zero hqZero).2 hdeltaNormTop
  let qNN : NNReal := ⟨q, hq.le⟩
  have hqNN : qNN ≠ 0 := by
    change (⟨q, hq.le⟩ : NNReal) ≠ 0
    simp [hq.ne']
  have hnormPower :
      (eLpNorm delta (ENNReal.ofReal q) μ) ^ q =
        ∫⁻ x in B, ENNReal.ofReal (|delta x| ^ q) := by
    rw [ENNReal.ofReal_eq_coe_nnreal hq.le]
    have h := eLpNorm_nnreal_pow_eq_lintegral (p := qNN) hqNN hdeltaLocal
    convert h using 1
    · rfl
    · apply lintegral_congr
      intro x
      simp only [Real.eNorm_eq_ofReal_abs,
        show (qNN : ℝ) = q from rfl,
        ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq.le]
  have hpowerBound :
      (eLpNorm delta (ENNReal.ofReal q) μ) ^ q ≤
        ENNReal.ofReal (C * ‖h‖ ^ (2 * s) *
          (fractionalEnergy s Set.univ Set.univ Vcut).toReal) := by
    rw [hnormPower]
    exact hmomentBound
  refine ⟨?_, ?_⟩
  · simpa only [delta, q, add_comm, μ, B] using hdeltaMem
  · simpa only [delta, q, add_comm, μ, B, Vcut, η] using hpowerBound

end MathLeanDirichletHeatKernelBounds.Internal.Interior
