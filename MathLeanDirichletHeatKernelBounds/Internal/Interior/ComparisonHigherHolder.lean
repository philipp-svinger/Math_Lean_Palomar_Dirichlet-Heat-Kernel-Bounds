/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Source: Byun2023-main.tex, approximation proof, lines 1750–1830, especially
1810–1826 (local boundedness followed by homogeneous Hölder regularity).
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Interior.PhysicalHigherParabolicHolder
import MathLeanDirichletHeatKernelBounds.Internal.Interior.ComparisonHolderScalars
import MathLeanDirichletHeatKernelBounds.Internal.Interior.UnitL1LocalBound
import MathLeanDirichletHeatKernelBounds.Internal.Interior.ActualLpInterpolation
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.CompactCorrectionTail
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.MixedNorms
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications.BoundedOrdinaryTail
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Higher parabolic Hölder control for the actual homogeneous comparison
from the original global bound and the correction's actual spatial L² sections.
Local bounds and extended tails are derived before applying regularity. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open MeasureTheory Set Metric
open MathLeanDirichletHeatKernelBounds.Internal
open MathLeanDirichletHeatKernelBounds.Internal.Variational
open MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications
open scoped ENNReal

/-- Actual extended tails of jointly a.e. measurable data are a.e. measurable
in time. This includes infinite values and does not use a real-valued tail. -/
private theorem comparison_tail_aesm {d : ℕ} (s rho : ℝ) (I : Set ℝ)
    (f : SpaceTime d → ℝ)
    (hf : AEStronglyMeasurable f
      (volume.restrict (I ×ˢ (Set.univ : Set (Space d))))) :
    AEStronglyMeasurable (fun t => tail s rho (0 : Space d) f t)
      ((volume : Measure ℝ).restrict I) := by
  let F := hf.mk f
  have hF : Measurable F := hf.measurable_mk
  have hslices : ∀ᵐ t ∂(volume : Measure ℝ).restrict I,
      (fun x : Space d => f (t, x)) =ᵐ[volume] (fun x => F (t, x)) := by
    simpa only [Measure.restrict_univ, Filter.EventuallyEq] using
      ae_slices_of_ae_spacetime_restrict hf.ae_eq_mk
  have htail : (fun t => tail s rho (0 : Space d) f t) =ᵐ[volume.restrict I]
      (fun t => tail s rho (0 : Space d) F t) := by
    filter_upwards [hslices] with t ht
    exact tail_congr_ae s rho 0 t ht
  exact (measurable_tail_time s rho 0 hF).aestronglyMeasurable.restrict.congr htail.symm

/-- Both tail inputs needed below are derived from the original bounded
function and the compact correction's spatial L² sections. -/
private theorem comparison_tail_budget_exists {d : ℕ} (hd : 0 < d)
    {s : ℝ} (hs : 0 < s) (rho : ℝ) (hrho : 0 < rho) :
    ∃ T : ℝ, 0 < T ∧ ∀ (u w : SpaceTime d → ℝ) (M L : ℝ),
      0 ≤ M → 0 ≤ L →
      AEStronglyMeasurable u (volume.restrict
        (Ioo (-1 : ℝ) 0 ×ˢ (Set.univ : Set (Space d)))) →
      (∀ᵐ z ∂volume.restrict
        (Ioo (-1 : ℝ) 0 ×ˢ (Set.univ : Set (Space d))), |u z| ≤ M) →
      AEStronglyMeasurable w (volume.restrict
        (Ioo (-1 : ℝ) 0 ×ˢ (Set.univ : Set (Space d)))) →
      w =ᵐ[volume.restrict (Ioo (-1 : ℝ) 0 ×ˢ (ball (0 : Space d) 2)ᶜ)] 0 →
      (∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioo (-1 : ℝ) 0),
        eLpNorm (fun x => w (t, x)) 2 (volume.restrict (ball (0 : Space d) 2)) ≤
          ENNReal.ofReal L) →
      (∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioo (-1 : ℝ) 0),
        tail s rho (0 : Space d) (fun z => u z - w z) t ≤
          ENNReal.ofReal (T * (M + L))) ∧
      tailTimeNorm ∞ (Ioo (-1 : ℝ) 0) s rho (0 : Space d)
        (fun z => u z - w z) ≤ ENNReal.ofReal (T * (M + L)) := by
  obtain ⟨Cu, hCu, hU⟩ := bounded_ordinary_tail_time_memLp_all hd hs
  obtain ⟨Cw, hCw, hW⟩ := compact_support_tailTimeNorm_l2_bound_exists
    hd s 2 rho hs (by norm_num) hrho (0 : Space d)
  let T := Cu + Cw + 1
  have hT : 0 < T := by dsimp [T]; linarith only [hCu, hCw]
  refine ⟨T, hT, ?_⟩
  intro u w M L hM hL hu huBound hw hwZero hwL2
  have htu := (hU (-1) 0 (by norm_num) 0 rho M hrho hM ∞ u hu huBound).1
  have htw := (hW (Ioo (-1) 0) measurableSet_Ioo w L hL hw hwZero hwL2).1
  let U := hu.mk u
  let W := hw.mk w
  have hUmeas : Measurable U := hu.measurable_mk
  have hWmeas : Measurable W := hw.measurable_mk
  have huSlices : ∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioo (-1 : ℝ) 0),
      (fun x : Space d => u (t, x)) =ᵐ[volume] (fun x => U (t, x)) := by
    simpa only [Measure.restrict_univ, Filter.EventuallyEq] using
      ae_slices_of_ae_spacetime_restrict hu.ae_eq_mk
  have hwSlices : ∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioo (-1 : ℝ) 0),
      (fun x : Space d => w (t, x)) =ᵐ[volume] (fun x => W (t, x)) := by
    simpa only [Measure.restrict_univ, Filter.EventuallyEq] using
      ae_slices_of_ae_spacetime_restrict hw.ae_eq_mk
  have hbudget : Cu * M + Cw * L ≤ T * (M + L) := by
    have hCuT : Cu ≤ T := by dsimp [T]; linarith only [hCw]
    have hCwT : Cw ≤ T := by dsimp [T]; linarith only [hCu]
    calc
      _ ≤ T * M + T * L := add_le_add
        (mul_le_mul_of_nonneg_right hCuT hM)
        (mul_le_mul_of_nonneg_right hCwT hL)
      _ = _ := by ring
  have hbound : ∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioo (-1 : ℝ) 0),
      tail s rho (0 : Space d) (fun z => u z - w z) t ≤
        ENNReal.ofReal (T * (M + L)) := by
    filter_upwards [htu, htw, huSlices, hwSlices] with t htU htW heU heW
    have hsub : tail s rho (0 : Space d) (fun z => u z - w z) t ≤
        tail s rho (0 : Space d) u t + tail s rho (0 : Space d) w t := by
      have huM : AEMeasurable (fun x : Space d => u (t, x)) volume :=
        (hUmeas.comp (measurable_const.prodMk measurable_id)).aemeasurable.congr heU.symm
      have hwM : AEMeasurable (fun x : Space d => w (t, x)) volume :=
        (hWmeas.comp (measurable_const.prodMk measurable_id)).aemeasurable.congr heW.symm
      simpa only [sub_eq_add_neg, tail, abs_neg] using
        (tail_add_le_ae s rho (0 : Space d) (u := u) (v := fun z => -w z)
          t huM hwM.neg)
    calc
      _ ≤ tail s rho (0 : Space d) u t + tail s rho (0 : Space d) w t := hsub
      _ ≤ ENNReal.ofReal (Cu * M) + ENNReal.ofReal (Cw * L) := add_le_add htU htW
      _ = ENNReal.ofReal (Cu * M + Cw * L) :=
        (ENNReal.ofReal_add (mul_nonneg hCu.le hM) (mul_nonneg hCw hL)).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal hbudget
  refine ⟨hbound, ?_⟩
  unfold tailTimeNorm
  have hmeas : AEStronglyMeasurable
      (fun t => tail s rho (0 : Space d) (fun z => u z - w z) t)
      ((volume : Measure ℝ).restrict (Ioo (-1 : ℝ) 0)) :=
    comparison_tail_aesm s rho _ (fun z => u z - w z) (hu.sub hw)
  rw [eLpNorm_exponent_top hmeas]
  apply eLpNormEssSup_le_of_ae_eNorm_bound
  filter_upwards [hbound] with t ht
  simpa only [eNorm_eq_self] using ht

/-- Uniform actual spatial L² sections yield the joint L² budget. The
measurable model is used solely to apply the existing Tonelli identity. -/
private theorem comparison_joint_l2 {d : ℕ} (w : SpaceTime d → ℝ) (L : ℝ)
    (_hL : 0 ≤ L)
    (hw : AEStronglyMeasurable w (volume.restrict
      (Ioo (-1 : ℝ) 0 ×ˢ (Set.univ : Set (Space d)))))
    (hL2 : ∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioo (-1 : ℝ) 0),
      eLpNorm (fun x => w (t, x)) 2 (volume.restrict (ball (0 : Space d) 2)) ≤
        ENNReal.ofReal L) :
    eLpNorm w 2 (volume.restrict
      (Ioo (-1 : ℝ) 0 ×ˢ ball (0 : Space d) 2)) ≤ ENNReal.ofReal L := by
  let W := hw.mk w
  have hW : Measurable W := hw.measurable_mk
  have heq : w =ᵐ[volume.restrict
      (Ioo (-1 : ℝ) 0 ×ˢ ball (0 : Space d) 2)] W :=
    ae_mono (Measure.restrict_mono
      (Set.prod_mono Subset.rfl (Set.subset_univ _)) le_rfl) hw.ae_eq_mk
  have hslices := ae_slices_of_ae_spacetime_restrict heq
  have hmodel : ∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioo (-1 : ℝ) 0),
      eLpNorm (fun x => W (t, x)) 2 (volume.restrict (ball (0 : Space d) 2)) ≤
        ENNReal.ofReal L := by
    filter_upwards [hL2, hslices] with t ht he
    rwa [← eLpNorm_congr_ae he]
  rw [eLpNorm_congr_ae heq, ← mixedLpNorm_two_two_eq_prod _ _ W hW]
  unfold mixedLpNorm
  have hnormMeas : AEStronglyMeasurable
      (fun t => eLpNorm (fun x => W (t, x)) 2
        (volume.restrict (ball (0 : Space d) 2)))
      ((volume : Measure ℝ).restrict (Ioo (-1 : ℝ) 0)) :=
    (measurable_spatial_eLpNorm_two (ball (0 : Space d) 2) W hW).aestronglyMeasurable.restrict
  have hmono := eLpNorm_mono_eNorm_ae (p := (2 : ℝ≥0∞))
    (g := fun _ : ℝ => ENNReal.ofReal L) hnormMeas
    (hmodel.mono fun _ ht => by simpa only [eNorm_eq_self] using ht)
  refine hmono.trans_eq ?_
  rw [eLpNorm_const' _ (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    (by norm_num : (2 : ℝ≥0∞) ≠ ∞)]
  simp [Real.volume_Ioo]

/-- A data-only joint L¹ budget, derived from the bounded original and the
correction's actual spatial L² sections. No joint integrability is assumed. -/
private theorem comparison_joint_l1_budget_exists {d : ℕ} :
    ∃ A : ℝ, 0 < A ∧ ∀ (u w : SpaceTime d → ℝ) (M L : ℝ),
      0 ≤ M → 0 ≤ L →
      AEStronglyMeasurable u (volume.restrict
        (Ioo (-1 : ℝ) 0 ×ˢ (Set.univ : Set (Space d)))) →
      (∀ᵐ z ∂volume.restrict
        (Ioo (-1 : ℝ) 0 ×ˢ (Set.univ : Set (Space d))), |u z| ≤ M) →
      AEStronglyMeasurable w (volume.restrict
        (Ioo (-1 : ℝ) 0 ×ˢ (Set.univ : Set (Space d)))) →
      (∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioo (-1 : ℝ) 0),
        eLpNorm (fun x => w (t, x)) 2 (volume.restrict (ball (0 : Space d) 2)) ≤
          ENNReal.ofReal L) →
      eLpNorm (fun z => u z - w z) 1 (volume.restrict
        (Ioo (-1 : ℝ) 0 ×ˢ ball (0 : Space d) 1)) ≤
          ENNReal.ofReal (A * (M + L)) := by
  let μ : Measure (SpaceTime d) := volume.restrict
    (Ioo (-1 : ℝ) 0 ×ˢ ball (0 : Space d) 1)
  let : IsFiniteMeasure ((volume : Measure ℝ).restrict (Ioo (-1 : ℝ) 0)) :=
    isFiniteMeasure_restrict.mpr (by simp [Real.volume_Ioo])
  let : IsFiniteMeasure ((volume : Measure (Space d)).restrict
      (ball (0 : Space d) 1)) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  let : IsFiniteMeasure μ := by
    dsimp [μ]
    rw [spacetime_restrict_eq_prod]
    infer_instance
  let one : SpaceTime d → ℝ := fun _ => 1
  have hone : MemLp one 2 μ := memLp_const 1
  let b : ℝ := (μ Set.univ).toReal
  let a : ℝ := (eLpNorm one 2 μ).toReal
  let A := b + a + 1
  have hb : 0 ≤ b := ENNReal.toReal_nonneg
  have ha : 0 ≤ a := ENNReal.toReal_nonneg
  have hA : 0 < A := by dsimp [A]; linarith only [ha, hb]
  refine ⟨A, hA, ?_⟩
  intro u w M L hM hL hu huBound hw hwL2
  have hμ : μ ≤ volume.restrict
      (Ioo (-1 : ℝ) 0 ×ˢ (Set.univ : Set (Space d))) :=
    Measure.restrict_mono (Set.prod_mono Subset.rfl (Set.subset_univ _)) le_rfl
  have huμ := hu.mono_measure hμ
  have hwμ := hw.mono_measure hμ
  have huBoundμ : ∀ᵐ z ∂μ, |u z| ≤ M := ae_mono hμ huBound
  have huNorm : eLpNorm u 1 μ ≤ ENNReal.ofReal (b * M) := by
    have hh := eLpNorm_mono_ae_real (p := (1 : ℝ≥0∞)) huμ
      (huBoundμ.mono fun _ hz => by simpa only [Real.norm_eq_abs] using hz)
    calc
      _ ≤ eLpNorm (fun _ : SpaceTime d => M) 1 μ := hh
      _ = ENNReal.ofReal M * μ Set.univ := by
        rw [eLpNorm_const' M one_ne_zero ENNReal.one_ne_top]
        simp [Real.eNorm_eq_ofReal_abs, abs_of_nonneg hM]
      _ = ENNReal.ofReal (b * M) := by
        rw [ENNReal.ofReal_mul hb, ENNReal.ofReal_toReal (measure_ne_top μ Set.univ)]
        exact mul_comm _ _
  have hwNorm2 : eLpNorm w 2 μ ≤ ENNReal.ofReal L :=
    (eLpNorm_mono_measure w (Measure.restrict_mono
      (Set.prod_mono Subset.rfl (ball_subset_ball (by norm_num : (1 : ℝ) ≤ 2)))
      le_rfl)).trans (comparison_joint_l2 w L hL hw hwL2)
  have hwNorm1 : eLpNorm w 1 μ ≤ ENNReal.ofReal (a * L) := by
    have hh := eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm (fun x y : ℝ => x * y)
      1 continuous_mul hwμ hone.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => by simp [norm_mul])
      (p := 2) (q := 2) (r := 1)
    have hh' : eLpNorm w 1 μ ≤ eLpNorm w 2 μ * eLpNorm one 2 μ := by
      simpa [one] using hh
    calc
      _ ≤ eLpNorm w 2 μ * eLpNorm one 2 μ := hh'
      _ ≤ ENNReal.ofReal L * eLpNorm one 2 μ := mul_le_mul_of_nonneg_right hwNorm2 bot_le
      _ = ENNReal.ofReal (a * L) := by
        rw [ENNReal.ofReal_mul ha, ENNReal.ofReal_toReal hone.eLpNorm_ne_top]
        exact mul_comm _ _
  have hbudget : b * M + a * L ≤ A * (M + L) := by
    have hbA : b ≤ A := by dsimp [A]; linarith only [ha]
    have haA : a ≤ A := by dsimp [A]; linarith only [hb]
    calc
      _ ≤ A * M + A * L := add_le_add
        (mul_le_mul_of_nonneg_right hbA hM)
        (mul_le_mul_of_nonneg_right haA hL)
      _ = _ := by ring
  calc
    _ ≤ eLpNorm u 1 μ + eLpNorm w 1 μ := eLpNorm_sub_le le_rfl
    _ ≤ ENNReal.ofReal (b * M) + ENNReal.ofReal (a * L) := add_le_add huNorm hwNorm1
    _ = ENNReal.ofReal (b * M + a * L) :=
      (ENNReal.ofReal_add (mul_nonneg hb hM) (mul_nonneg ha hL)).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal hbudget

/-- A bounded original function minus a compactly supported, uniformly
spatial-L2 correction is the actual homogeneous comparison solution.  The
constants are fixed before the kernel, functions, and amplitude budgets.  The
same representative supplied by physical higher parabolic Holder is returned
on the closed-top small cylinder. -/
theorem publicWeak_comparison_higher_parabolic_holder_closedTop_exists
    {d : ℕ} (hd : 0 < d) {s lambda Lambda : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hds : 2 * s < (d : ℝ))
    (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda)
    (gamma : ℝ) (hgamma : 0 < gamma)
    (hgammaMax : gamma < min (2 * s) 1) :
    ∃ TAU RHO C : ℝ,
      0 < TAU ∧ TAU ≤ (1 / 4 : ℝ) ∧
      0 < RHO ∧ RHO ≤ (1 / 4 : ℝ) ∧ 0 < C ∧
      ∀ {K : Kernel d}, IsEllipticKernel s lambda Lambda K →
      (∀ (t : ℝ) (x y a : Space d), K t (x + a) (y + a) = K t x y) →
      ∀ (u w : SpaceTime d → ℝ),
        AEStronglyMeasurable u
          ((volume : Measure (SpaceTime d)).restrict
            (Ioo (-1 : ℝ) 0 ×ˢ (Set.univ : Set (Space d)))) →
        ∀ M : ℝ, 0 ≤ M →
        (∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict
            (Ioo (-1 : ℝ) 0 ×ˢ (Set.univ : Set (Space d))), |u z| ≤ M) →
        AEStronglyMeasurable w
          ((volume : Measure (SpaceTime d)).restrict
            (Ioo (-1 : ℝ) 0 ×ˢ (Set.univ : Set (Space d)))) →
        (∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict
            (Ioo (-1 : ℝ) 0 ×ˢ (ball (0 : Space d) 2)ᶜ), w z = 0) →
        ∀ L : ℝ, 0 ≤ L →
        (∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioo (-1 : ℝ) 0),
          eLpNorm (fun x : Space d => w (t, x)) 2
              ((volume : Measure (Space d)).restrict (ball (0 : Space d) 2)) ≤
            ENNReal.ofReal L) →
        IsWeakSolution s K (Ioo (-1 : ℝ) 0) (ball (0 : Space d) 2)
          (fun z => u z - w z) 0 →
        ∃ v : {z : SpaceTime d // z ∈
            Ioc (-(TAU * (1 / 4 : ℝ) ^ (2 * s))) 0 ×ˢ
              ball (0 : Space d) (RHO * (1 / 4 : ℝ))} → ℝ,
          Continuous v ∧
          (∀ᵐ z : {z : SpaceTime d // z ∈
              Ioc (-(TAU * (1 / 4 : ℝ) ^ (2 * s))) 0 ×ˢ
                ball (0 : Space d) (RHO * (1 / 4 : ℝ))} ∂
            (volume : Measure (SpaceTime d)).comap
              (Subtype.val : {z : SpaceTime d // z ∈
                Ioc (-(TAU * (1 / 4 : ℝ) ^ (2 * s))) 0 ×ˢ
                  ball (0 : Space d) (RHO * (1 / 4 : ℝ))} → SpaceTime d),
            u z.val - w z.val = v z) ∧
          ∀ z q : {z : SpaceTime d // z ∈
              Ioc (-(TAU * (1 / 4 : ℝ) ^ (2 * s))) 0 ×ˢ
                ball (0 : Space d) (RHO * (1 / 4 : ℝ))},
            |v z - v q| ≤ C * (M + L) *
              (‖z.val.2 - q.val.2‖ ^ gamma +
                |z.val.1 - q.val.1| ^ (gamma / (2 * s)))
 := by
  obtain ⟨TAU, RHO, Ch, hTAU, hTAU1, hRHO, hRHO1, hCh, hHolder⟩ :=
    publicWeak_physical_higher_parabolic_holder_closedTop_exists
      hd hs0 hs1 hlambda hLambda gamma hgamma hgammaMax
  obtain ⟨Cb, hCb, hBound⟩ := publicWeak_unit_L1_local_bound hd hs0 hs1 hds
    ∞ ∞ 1 1 (by simp) (by simp)
    (by simpa only [invExponent_top, mul_zero, add_zero] using
      (mul_pos (by norm_num : (0 : ℝ) < 2) hs0))
    lambda Lambda hlambda hLambda
  obtain ⟨A, hA, hL1⟩ := comparison_joint_l1_budget_exists (d := d)
  obtain ⟨Th, hTh, hTailHalf⟩ := comparison_tail_budget_exists hd hs0 (1 / 2) (by norm_num)
  obtain ⟨Tq, hTq, hTailQuarter⟩ := comparison_tail_budget_exists hd hs0 (1 / 4) (by norm_num)
  let B := Cb * (A + Th)
  have hB : 0 < B := mul_pos (lt_of_lt_of_le zero_lt_one hCb) (add_pos hA hTh)
  let D := ((1 / 4 : ℝ) ^ gamma)⁻¹ +
    (((1 / 4 : ℝ) ^ (2 * s)) ^ (gamma / (2 * s)))⁻¹ + 1
  have hpSpace : 0 < (1 / 4 : ℝ) ^ gamma := Real.rpow_pos_of_pos (by norm_num) _
  have hpTime : 0 < (1 / 4 : ℝ) ^ (2 * s) := Real.rpow_pos_of_pos (by norm_num) _
  have hpTimeGamma : 0 < ((1 / 4 : ℝ) ^ (2 * s)) ^ (gamma / (2 * s)) :=
    Real.rpow_pos_of_pos hpTime _
  have hD : 0 < D := by
    dsimp [D]
    positivity
  let C := Ch * (B + Tq) * D
  have hC : 0 < C := mul_pos (mul_pos hCh (add_pos hB hTq)) hD
  refine ⟨TAU, RHO, C, hTAU, hTAU1, hRHO, hRHO1, hC, ?_⟩
  intro K hK htrans u w hu M hM huBound hw hwZero L hL hwL2 hweak
  let V : SpaceTime d → ℝ := fun z => u z - w z
  let I : Set ℝ := Ioo (-1 : ℝ) 0
  let Ih : Set ℝ := Ioo (-((1 / 2 : ℝ) ^ (2 * s))) 0
  let Iq : Set ℝ := Ioo (-((1 / 4 : ℝ) ^ (2 * s))) 0
  have hML : 0 ≤ M + L := add_nonneg hM hL
  have hzero : w =ᵐ[volume.restrict (I ×ˢ (ball (0 : Space d) 2)ᶜ)] 0 := hwZero
  have hhalf := hTailHalf u w M L hM hL hu huBound hw hzero hwL2
  have hquarter := hTailQuarter u w M L hM hL hu huBound hw hzero hwL2
  have hV1 : eLpNorm V 1 (volume.restrict
      (I ×ˢ ball (0 : Space d) 1)) ≤ ENNReal.ofReal (A * (M + L)) :=
    hL1 u w M L hM hL hu huBound hw hwL2
  have hV1real : (eLpNorm V 1 (volume.restrict
      (I ×ˢ ball (0 : Space d) 1))).toReal ≤ A * (M + L) := by
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hV1).trans_eq
      (ENNReal.toReal_ofReal (mul_nonneg hA.le hML))
  have hweak1 : IsWeakSolution s K I (Set.univ ∩ ball (0 : Space d) 1) V 0 := by
    simpa only [Set.univ_inter] using
      (IsWeakSolution.restrict_space s K I (ball (0 : Space d) 2)
        (ball (0 : Space d) 1) V 0 hweak isOpen_ball
        (ball_subset_ball (by norm_num)))
  have hzeroExterior : V =ᵐ[volume.restrict
      (I ×ˢ (ball (0 : Space d) 1 \ Set.univ))] 0 := by
    simp [Filter.EventuallyEq]
  have hsource : mixedLpNorm ∞ ∞ I (Set.univ ∩ ball (0 : Space d) 1)
      (0 : SpaceTime d → ℝ) ≤ ENNReal.ofReal (Th * (M + L)) := by
    simp [mixedLpNorm]
  have hlocalNorm := hBound Set.univ isOpen_univ K hK V 0 hweak1 hzeroExterior
    (Th * (M + L)) (mul_nonneg hTh.le hML) hsource hhalf.1
  have hlocalNorm' : eLpNorm V ∞ (volume.restrict
      (Ih ×ˢ ball (0 : Space d) (1 / 2))) ≤ ENNReal.ofReal (B * (M + L)) := by
    apply hlocalNorm.trans
    apply ENNReal.ofReal_le_ofReal
    calc
      Cb * ((eLpNorm V 1 (volume.restrict
          (I ×ˢ ball (0 : Space d) 1))).toReal + Th * (M + L)) ≤
          Cb * (A * (M + L) + Th * (M + L)) :=
        mul_le_mul_of_nonneg_left (add_le_add hV1real le_rfl) (zero_le_one.trans hCb)
      _ = _ := by dsimp [B]; ring
  have hlocalAE : ∀ᵐ z ∂volume.restrict (Ih ×ˢ ball (0 : Space d) (1 / 2)),
      |V z| ≤ B * (M + L) := by
    have hfinite := hlocalNorm'.trans_lt ENNReal.ofReal_lt_top
    have hraw := ae_abs_le_eLpNorm_top_toReal _ V hfinite
    have hh := (ENNReal.toReal_mono ENNReal.ofReal_ne_top hlocalNorm').trans_eq
      (ENNReal.toReal_ofReal (mul_nonneg hB.le hML))
    exact hraw.mono fun z hz => hz.trans hh
  have hqh : Iq ⊆ Ih := by
    apply Set.Ioo_subset_Ioo _ le_rfl
    apply neg_le_neg
    exact Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 1 / 4)
      (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2) (by positivity)
  have hqI : Iq ⊆ I := by
    apply Set.Ioo_subset_Ioo _ le_rfl
    have hh : (1 / 4 : ℝ) ^ (2 * s) ≤ 1 :=
      Real.rpow_le_one (by norm_num) (by norm_num) (by positivity)
    exact neg_le_neg hh
  have hparentAE : ∀ᵐ z ∂volume.restrict
      (Iq ×ˢ ball (0 : Space d) (1 / 2)), |V z| ≤ B * (M + L) :=
    ae_mono (Measure.restrict_mono (Set.prod_mono hqh Subset.rfl) le_rfl) hlocalAE
  have hweakq : IsWeakSolution s K Iq (ball (0 : Space d) (1 / 2)) V 0 :=
    IsWeakSolution.restrict s K I Iq (ball (0 : Space d) 2)
      (ball (0 : Space d) (1 / 2)) V 0 hweak isOpen_Ioo hqI isOpen_ball
      (ball_subset_ball (by norm_num))
  have hquarterNorm : tailTimeNorm ∞ Iq s (1 / 4) (0 : Space d) V ≤
      ENNReal.ofReal (Tq * (M + L)) :=
    (eLpNorm_mono_measure _ (Measure.restrict_mono hqI le_rfl)).trans hquarter.2
  have hquarterFinite : tailTimeNorm ∞ Iq s (1 / 4) (0 : Space d) V < ∞ :=
    hquarterNorm.trans_lt ENNReal.ofReal_lt_top
  have hquarterReal : (tailTimeNorm ∞ Iq s (1 / 4) (0 : Space d) V).toReal ≤
      Tq * (M + L) :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top hquarterNorm).trans_eq
      (ENNReal.toReal_ofReal (mul_nonneg hTq.le hML))
  have hwPhys : IsWeakSolution s K
      (Ioo (0 - (1 / 4 : ℝ) ^ (2 * s)) 0)
      (ball (0 : Space d) (2 * (1 / 4 : ℝ))) V 0 := by
    simpa only [zero_sub, show (2 * (1 / 4 : ℝ)) = 1 / 2 by norm_num] using hweakq
  have hbPhys : ∀ᵐ z ∂volume.restrict
      (Ioo (0 - (1 / 4 : ℝ) ^ (2 * s)) 0 ×ˢ
        ball (0 : Space d) (2 * (1 / 4 : ℝ))), |V z| ≤ B * (M + L) := by
    simpa only [zero_sub, show (2 * (1 / 4 : ℝ)) = 1 / 2 by norm_num] using hparentAE
  have htPhys : tailTimeNorm ∞ (Ioo (0 - (1 / 4 : ℝ) ^ (2 * s)) 0)
      s (1 / 4) (0 : Space d) V < ∞ := by
    simpa only [zero_sub] using hquarterFinite
  have hPhysical := hHolder 0 (0 : Space d) (1 / 4)
    (by norm_num) K hK V hwPhys htrans (B * (M + L)) (mul_nonneg hB.le hML)
    hbPhys htPhys
  rw [zero_sub] at hPhysical
  obtain ⟨v, hvCont, hvAE, hvHolder⟩ := hPhysical
  refine ⟨v, hvCont, hvAE, ?_⟩
  intro z q
  exact comparison_holder_rescale_bound (r := 1 / 4) (s := s) (gamma := gamma)
    (by norm_num) (norm_nonneg _) (abs_nonneg _) hCh.le hB.le hTq.le hML hquarterReal
    (by simpa only [zero_sub, Iq] using hvHolder z q)

end MathLeanDirichletHeatKernelBounds.Internal.Interior
