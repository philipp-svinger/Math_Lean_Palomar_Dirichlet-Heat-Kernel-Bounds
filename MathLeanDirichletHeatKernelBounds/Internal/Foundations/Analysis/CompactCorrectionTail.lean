/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.TailDecomposition
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-! Compact support turns a local spatial L² bound into an actual ordinary-tail
bound, with the same bound on arbitrary measurable time sets. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open MeasureTheory Metric Set
open scoped ENNReal

variable {d : ℕ}

/-- Compact support controls the actual ordinary tail by the local L² norm,
with the explicit reciprocal-radius and ball-volume factors. -/
theorem compact_support_tail_l2_bound (hd : 0 < d) (s R rho : ℝ)
    (hs : 0 < s) (hR : 0 < R) (hrho : 0 < rho) (x₀ : Space d)
    (f : Space d → ℝ)
    (hf : MemLp f 2 (volume.restrict (ball x₀ R)))
    (hzero : f =ᵐ[volume.restrict (ball x₀ R)ᶜ] 0) :
    tail s rho x₀ (fun z => f z.2) 0 ≤
      ENNReal.ofReal (rho ^ (-(d : ℝ)) *
        (eLpNorm (fun _ : Space d => (1 : ℝ)) 2 (volume.restrict (ball x₀ R))).toReal) *
        eLpNorm f 2 (volume.restrict (ball x₀ R)) := by
  let μR : Measure (Space d) := volume.restrict (ball x₀ R)
  let one : Space d → ℝ := fun _ => 1
  have hballFinite : (volume : Measure (Space d)) (ball x₀ R) < ∞ :=
    (ball_volume_pos_finite x₀ hR).2
  let : IsFiniteMeasure μR := isFiniteMeasure_restrict.mpr hballFinite.ne
  have hone : MemLp one 2 μR := memLp_const 1
  let C : ℝ := rho ^ (-(d : ℝ)) * (eLpNorm one 2 μR).toReal
  have hCeq : ENNReal.ofReal C =
      ENNReal.ofReal (rho ^ (-(d : ℝ))) * eLpNorm one 2 μR := by
    dsimp [C]
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg hrho.le _),
      ENNReal.ofReal_toReal hone.eLpNorm_ne_top]
  let q : ℝ := (d : ℝ) + 2 * s
  let S : Set (Space d) := (ball x₀ rho)ᶜ ∩ ball x₀ R
  let F : Space d → ℝ≥0∞ := fun y =>
    ENNReal.ofReal (|f y| / ‖y - x₀‖ ^ q)
  have hq : 0 < q := by
    dsimp [q]
    positivity
  have hS : MeasurableSet S := measurableSet_ball.compl.inter measurableSet_ball
  have hFzero : F =ᵐ[volume.restrict (ball x₀ R)ᶜ] 0 := by
    filter_upwards [hzero] with y hy
    simp [F, hy]
  have hzeroR : (∫⁻ y in (ball x₀ R)ᶜ, F y) = 0 :=
    lintegral_eq_zero_of_ae_eq_zero hFzero
  have hfarZero : (∫⁻ y in (ball x₀ rho)ᶜ \ ball x₀ R, F y) = 0 := by
    apply le_antisymm
    · exact (lintegral_mono_set (s := (ball x₀ rho)ᶜ \ ball x₀ R)
        (fun _ hy => hy.2)).trans_eq hzeroR
    · exact bot_le
  have hsplit := lintegral_inter_add_sdiff
    (μ := (volume : Measure (Space d))) (B := ball x₀ R) F
    (ball x₀ rho)ᶜ measurableSet_ball
  have hkernel : (∫⁻ y in S, F y) ≤
      ENNReal.ofReal (rho ^ (-q)) *
        (∫⁻ y in S, ENNReal.ofReal |f y|) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem hS] with y hy
    have hdist : rho ≤ ‖y - x₀‖ := by
      have hnot : ¬ ‖y - x₀‖ < rho := by
        simpa only [Set.mem_compl_iff, mem_ball, dist_eq_norm] using hy.1
      exact le_of_not_gt hnot
    have hdistpos : 0 < ‖y - x₀‖ := hrho.trans_le hdist
    have hpow : ‖y - x₀‖ ^ (-q) ≤ rho ^ (-q) :=
      Real.rpow_le_rpow_of_nonpos hrho hdist (neg_nonpos.mpr hq.le)
    have hF : F y = ENNReal.ofReal (|f y| * ‖y - x₀‖ ^ (-q)) := by
      dsimp [F, q]
      congr 1
      rw [Real.rpow_neg hdistpos.le]
      ring
    have hreal : |f y| / ‖y - x₀‖ ^ q ≤ rho ^ (-q) * |f y| := by
      calc
        _ = |f y| * ‖y - x₀‖ ^ (-q) := by
          rw [Real.rpow_neg hdistpos.le]
          ring
        _ ≤ |f y| * rho ^ (-q) :=
          mul_le_mul_of_nonneg_left hpow (abs_nonneg (f y))
        _ = _ := by ring
    calc
      F y = ENNReal.ofReal (|f y| * ‖y - x₀‖ ^ (-q)) := hF
      _ ≤ ENNReal.ofReal (rho ^ (-q) * |f y|) :=
        ENNReal.ofReal_le_ofReal (by
          simpa only [Real.rpow_neg hdistpos.le, div_eq_mul_inv] using hreal)
      _ = ENNReal.ofReal (rho ^ (-q)) * ENNReal.ofReal |f y| :=
        ENNReal.ofReal_mul (Real.rpow_nonneg hrho.le _)
  have hproductMeas : AEStronglyMeasurable (fun y : Space d => f y * one y) μR :=
    hf.aestronglyMeasurable.mul hone.aestronglyMeasurable
  have hproductNorm : eLpNorm (fun y : Space d => f y * one y) 1 μR =
      ∫⁻ y, ENNReal.ofReal |f y| ∂μR := by
    rw [eLpNorm_one_eq_lintegral_eNorm hproductMeas]
    apply lintegral_congr
    intro y
    simp [one, Real.eNorm_eq_ofReal_abs]
  have hholder : eLpNorm (fun y : Space d => f y * one y) 1 μR ≤
      eLpNorm f 2 μR * eLpNorm one 2 μR := by
    simpa using
      (eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm (fun a b : ℝ => a * b) 1
        continuous_mul hf.aestronglyMeasurable hone.aestronglyMeasurable
        (Filter.Eventually.of_forall fun y => by simp [norm_mul])
        (p := 2) (q := 2) (r := 1))
  have hmass : (∫⁻ y in ball x₀ R, ENNReal.ofReal |f y|) ≤
      eLpNorm f 2 μR * eLpNorm one 2 μR := by
    calc
      _ = eLpNorm (fun y : Space d => f y * one y) 1 μR := by
        simpa only [μR] using hproductNorm.symm
      _ ≤ _ := hholder
  have hcoef : ENNReal.ofReal (rho ^ (2 * s)) *
      ENNReal.ofReal (rho ^ (-q)) = ENNReal.ofReal (rho ^ (-(d : ℝ))) := by
    have hradial : rho ^ (2 * s) * rho ^ (-q) = rho ^ (-(d : ℝ)) := by
      rw [← Real.rpow_add hrho]
      dsimp [q]
      congr 1
      ring
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hrho.le _), hradial]
  have htailEq : tail s rho x₀ (fun z => f z.2) 0 =
      ENNReal.ofReal (rho ^ (2 * s)) * (∫⁻ y in S, F y) := by
    unfold tail
    change ENNReal.ofReal (rho ^ (2 * s)) *
      (∫⁻ y in (ball x₀ rho)ᶜ, F y) = _
    rw [← hsplit, hfarZero, add_zero]
  calc
    tail s rho x₀ (fun z => f z.2) 0 =
        ENNReal.ofReal (rho ^ (2 * s)) * (∫⁻ y in S, F y) := htailEq
    _ ≤ ENNReal.ofReal (rho ^ (2 * s)) *
        (ENNReal.ofReal (rho ^ (-q)) * (∫⁻ y in S, ENNReal.ofReal |f y|)) :=
      mul_le_mul_of_nonneg_left hkernel (by simp)
    _ = ENNReal.ofReal (rho ^ (-(d : ℝ))) *
        (∫⁻ y in S, ENNReal.ofReal |f y|) := by
      rw [← mul_assoc, hcoef]
    _ ≤ ENNReal.ofReal (rho ^ (-(d : ℝ))) *
        (∫⁻ y in ball x₀ R, ENNReal.ofReal |f y|) :=
      mul_le_mul_of_nonneg_left (lintegral_mono_set Set.inter_subset_right) bot_le
    _ ≤ ENNReal.ofReal (rho ^ (-(d : ℝ))) *
        (eLpNorm f 2 μR * eLpNorm one 2 μR) :=
      mul_le_mul_of_nonneg_left hmass (by simp)
    _ = ENNReal.ofReal C * eLpNorm f 2 μR := by
      rw [hCeq]
      ac_rfl

/-- Compact support controls the actual ordinary tail by the local L² norm.
The constant is fixed by the geometric data before the function is chosen. -/
theorem compact_support_tail_l2_bound_exists (hd : 0 < d) (s R rho : ℝ)
    (hs : 0 < s) (hR : 0 < R) (hrho : 0 < rho) (x₀ : Space d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : Space d → ℝ,
      MemLp f 2 (volume.restrict (ball x₀ R)) →
      f =ᵐ[volume.restrict (ball x₀ R)ᶜ] 0 →
      tail s rho x₀ (fun z => f z.2) 0 ≤
        ENNReal.ofReal C * eLpNorm f 2 (volume.restrict (ball x₀ R)) := by
  refine ⟨rho ^ (-(d : ℝ)) *
    (eLpNorm (fun _ : Space d => (1 : ℝ)) 2 (volume.restrict (ball x₀ R))).toReal,
    mul_nonneg (Real.rpow_nonneg hrho.le _) ENNReal.toReal_nonneg, ?_⟩
  exact compact_support_tail_l2_bound hd s R rho hs hR hrho x₀

/-- The ordinary tail of a spatially supported correction has the explicit
scale `r^(-d) R^(d/2)` for each section with a finite L² norm. -/
theorem compact_support_tail_le_radius_l2
    (hd : 0 < d) {s r R : ℝ} (hs : 0 < s) (hr : 0 < r) (hR : 0 < R)
    (x₀ : Space d) (u : SpaceTime d → ℝ) (t L : ℝ)
    (hZero : (fun x => u (t, x)) =ᵐ[volume.restrict (ball x₀ R)ᶜ] 0)
    (hNorm : eLpNorm (fun x => u (t, x)) 2 (volume.restrict (ball x₀ R)) ≤ ENNReal.ofReal L) :
    tail s r x₀ u t ≤ ENNReal.ofReal (r ^ (-(d : ℝ)) *
      (((volume : Measure (Space d)).real (ball 0 1)) ^ (1 / 2 : ℝ) * R ^ ((d : ℝ) / 2)) * L) := by
  let μ := (volume : Measure (Space d)).restrict (ball x₀ R)
  let V := (volume : Measure (Space d)).real (ball 0 1)
  have hInt : MemLp (fun x => u (t, x)) 2 μ :=
    (memLp_iff_eLpNorm_of_ne_zero (p := 2) (by norm_num)).2
      (hNorm.trans_lt ENNReal.ofReal_lt_top)
  have hOne : (eLpNorm (fun _ : Space d => (1 : ℝ)) 2 μ).toReal =
      V ^ (1 / 2 : ℝ) * R ^ ((d : ℝ) / 2) := by
    rw [eLpNorm_const' (1 : ℝ) (by norm_num) (by norm_num)]
    rw [eNorm_one, one_mul, show (2 : ℝ≥0∞).toReal = 2 by norm_num,
      ← ENNReal.toReal_rpow]
    change (μ.real univ) ^ (1 / 2 : ℝ) = _
    rw [measureReal_restrict_apply_univ, ball_volume_real_eq_radius_pow hd x₀ hR,
      Real.mul_rpow (pow_nonneg hR.le _) (unit_ball_volume_real_pos hd).le,
      ← Real.rpow_natCast R d, ← Real.rpow_mul hR.le]
    rw [show (d : ℝ) * (1 / 2 : ℝ) = (d : ℝ) / 2 by ring, mul_comm]
  have h := compact_support_tail_l2_bound hd s R r hs hR hr x₀
    (fun x => u (t, x)) hInt hZero
  change tail s r x₀ u t ≤ ENNReal.ofReal (r ^ (-(d : ℝ)) *
    (eLpNorm (fun _ : Space d => (1 : ℝ)) 2 μ).toReal) *
    eLpNorm (fun x => u (t, x)) 2 μ at h
  rw [hOne] at h
  refine h.trans ((mul_le_mul' le_rfl hNorm).trans_eq ?_)
  rw [← ENNReal.ofReal_mul (by positivity)]

/-- On any measurable time set, joint a.e. strong measurability, zero exterior
support, and an a.e. spatial L² bound give an actual finite extended
`L∞`-in-time tail norm. The geometric constant is chosen before the time set,
function, and L² bound. -/
theorem compact_support_tailTimeNorm_l2_bound_exists (hd : 0 < d) (s R rho : ℝ)
    (hs : 0 < s) (hR : 0 < R) (hrho : 0 < rho) (x₀ : Space d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (I : Set ℝ), MeasurableSet I →
      ∀ (w : SpaceTime d → ℝ) (L : ℝ), 0 ≤ L →
        AEStronglyMeasurable w
          (volume.restrict (I ×ˢ (Set.univ : Set (Space d)))) →
        w =ᵐ[volume.restrict (I ×ˢ (ball x₀ R)ᶜ)] 0 →
        (∀ᵐ t ∂(volume : Measure ℝ).restrict I,
          eLpNorm (fun y => w (t, y)) 2 (volume.restrict (ball x₀ R)) ≤
            ENNReal.ofReal L) →
        (∀ᵐ t ∂(volume : Measure ℝ).restrict I,
          tail s rho x₀ w t ≤ ENNReal.ofReal (C * L)) ∧
        tailTimeNorm ∞ I s rho x₀ w < ∞ ∧
          tailTimeNorm ∞ I s rho x₀ w ≤ ENNReal.ofReal (C * L) := by
  obtain ⟨C, hC, hspatial⟩ :=
    compact_support_tail_l2_bound_exists hd s R rho hs hR hrho x₀
  refine ⟨C, hC, ?_⟩
  intro I _hI w L hL hw hzero hL2
  let μI : Measure ℝ := (volume : Measure ℝ).restrict I
  let wM : SpaceTime d → ℝ := hw.mk w
  have hwM : Measurable wM := hw.measurable_mk
  have hrepSlices : ∀ᵐ t ∂μI,
      (fun y : Space d => w (t, y)) =ᵐ[volume]
        (fun y => wM (t, y)) := by
    simpa only [μI, Measure.restrict_univ, Filter.EventuallyEq] using
      ae_slices_of_ae_spacetime_restrict
        (I := I) (D := (Set.univ : Set (Space d))) hw.ae_eq_mk
  have hzeroSlices : ∀ᵐ t ∂μI,
      (fun y : Space d => w (t, y)) =ᵐ[volume.restrict (ball x₀ R)ᶜ] 0 :=
    ae_slices_of_ae_spacetime_restrict
      (I := I) (D := (ball x₀ R)ᶜ) hzero
  have htailBound : ∀ᵐ t ∂μI,
      tail s rho x₀ w t ≤ ENNReal.ofReal (C * L) := by
    filter_upwards [hzeroSlices, hL2] with t hzt hnorm
    have hnormFinite : eLpNorm (fun y : Space d => w (t, y)) 2
        (volume.restrict (ball x₀ R)) < ∞ :=
      lt_of_le_of_lt hnorm ENNReal.ofReal_lt_top
    have hmem : MemLp (fun y : Space d => w (t, y)) 2
        (volume.restrict (ball x₀ R)) :=
      (memLp_iff_eLpNorm_of_ne_zero (p := 2) (by norm_num)).2 hnormFinite
    have hpoint := hspatial (fun y : Space d => w (t, y)) hmem hzt
    have hpoint' : tail s rho x₀ w t ≤
        ENNReal.ofReal C * eLpNorm (fun y : Space d => w (t, y)) 2
          (volume.restrict (ball x₀ R)) := by
      simpa only [tail] using hpoint
    calc
      tail s rho x₀ w t ≤ ENNReal.ofReal C *
          eLpNorm (fun y : Space d => w (t, y)) 2
            (volume.restrict (ball x₀ R)) := hpoint'
      _ ≤ ENNReal.ofReal C * ENNReal.ofReal L :=
        mul_le_mul_of_nonneg_left hnorm (by simp)
      _ = ENNReal.ofReal (C * L) := (ENNReal.ofReal_mul hC).symm
  have htailModelMeas : Measurable (fun t => tail s rho x₀ wM t) :=
    measurable_tail_time s rho x₀ hwM
  have htailEq : (fun t => tail s rho x₀ w t) =ᵐ[μI]
      (fun t => tail s rho x₀ wM t) := by
    filter_upwards [hrepSlices] with t ht
    exact tail_congr_ae s rho x₀ t ht
  have htailAEStronglyMeasurable : AEStronglyMeasurable
      (fun t => tail s rho x₀ w t) μI :=
    htailModelMeas.aestronglyMeasurable.restrict.congr htailEq.symm
  have htailEssSup : eLpNormEssSup (fun t => tail s rho x₀ w t) μI ≤
      ENNReal.ofReal (C * L) := by
    apply eLpNormEssSup_le_of_ae_eNorm_bound
    filter_upwards [htailBound] with t ht
    simpa only [eNorm_eq_self] using ht
  have htop : eLpNorm (fun t => tail s rho x₀ w t) ∞ μI =
      eLpNormEssSup (fun t => tail s rho x₀ w t) μI :=
    eLpNorm_exponent_top htailAEStronglyMeasurable
  refine ⟨htailBound, ?_, ?_⟩
  · change eLpNorm (fun t => tail s rho x₀ w t) ∞ μI < ∞
    rw [htop]
    exact htailEssSup.trans_lt ENNReal.ofReal_lt_top
  · change eLpNorm (fun t => tail s rho x₀ w t) ∞ μI ≤
      ENNReal.ofReal (C * L)
    rw [htop]
    exact htailEssSup

/-- A uniform bound on the actual spatial L² sections gives an extended
joint L¹ bound. No joint integrability or mixed-norm identity is assumed.
The formula also allows infinite measures; finite geometric data make it finite. -/
theorem joint_eLpNorm_one_le_of_ae_spatial_two_bound
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [SFinite μ] [SFinite ν]
    (w : α × β → ℝ) (hw : AEStronglyMeasurable w (μ.prod ν))
    (L : ℝ≥0∞)
    (hL : ∀ᵐ t ∂μ, eLpNorm (fun x => w (t, x)) 2 ν ≤ L) :
    eLpNorm w 1 (μ.prod ν) ≤
      μ univ * (L * (ν univ) ^ (1 / 2 : ℝ)) := by
  have hsections := hw.prodMk_left
  calc
    eLpNorm w 1 (μ.prod ν) = ∫⁻ t, ∫⁻ x, ‖w (t, x)‖ₑ ∂ν ∂μ := by
      rw [eLpNorm_one_eq_lintegral_eNorm hw,
        lintegral_prod _ hw.eNorm]
    _ ≤ ∫⁻ _t : α, L * (ν univ) ^ (1 / 2 : ℝ) ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [hsections, hL] with t hmeas hbound
      rw [← eLpNorm_one_eq_lintegral_eNorm hmeas]
      have hembed := eLpNorm_le_eLpNorm_mul_rpow_measure_univ
        (p := 1) (q := 2) (by norm_num) hmeas
      have hembed' : eLpNorm (fun x => w (t, x)) 1 ν ≤
          eLpNorm (fun x => w (t, x)) 2 ν * (ν univ) ^ (1 / 2 : ℝ) := by
        convert hembed using 1
        norm_num
      exact hembed'.trans (mul_le_mul_of_nonneg_right hbound bot_le)
    _ = μ univ * (L * (ν univ) ^ (1 / 2 : ℝ)) := by
      rw [lintegral_const]
      exact mul_comm _ _

end MathLeanDirichletHeatKernelBounds.Internal
