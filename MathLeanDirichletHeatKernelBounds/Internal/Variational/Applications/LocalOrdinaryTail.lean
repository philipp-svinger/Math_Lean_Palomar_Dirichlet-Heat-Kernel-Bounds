/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Interior.BufferedTailTimeNorm
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.Tails

/-! Local boundedness and the original extended infinity tail control actual
ordinary tails at every buffered center, with the literal radial coefficient. -/

@[expose] public section
noncomputable section
namespace MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications
open MeasureTheory Set Metric Filter
open MathLeanDirichletHeatKernelBounds.Internal
open MathLeanDirichletHeatKernelBounds.Internal.Interior
open scoped ENNReal

private theorem naturalReplacement_tail_kernel_le {d : ℕ} {s R : ℝ}
    (hs : 0 < s) (hR : 0 < R) (x0 y0 z : Space d)
    (hcenter : dist y0 x0 ≤ R / 4) (hz : z ∈ (ball x0 (R / 2))ᶜ)
    (a : ℝ) (ha : 0 ≤ a) :
    ENNReal.ofReal (a / ‖z - y0‖ ^ ((d : ℝ) + 2 * s)) ≤
      ENNReal.ofReal ((2 : ℝ) ^ ((d : ℝ) + 2 * s)) *
        ENNReal.ofReal (a / ‖z - x0‖ ^ ((d : ℝ) + 2 * s)) := by
  let p : ℝ := (d : ℝ) + 2 * s
  have hp : 0 ≤ p := add_nonneg (Nat.cast_nonneg d) (by positivity)
  have hzR : R / 2 ≤ ‖z - x0‖ := by
    exact le_of_not_gt (by simpa only [mem_compl_iff, mem_ball, dist_eq_norm] using hz)
  have hbuf : ‖y0 - x0‖ ≤ ‖z - x0‖ / 2 := by
    rw [dist_eq_norm] at hcenter
    linarith only [hcenter, hzR]
  have hgeom := (separated_norm_comparison hbuf).1
  rw [norm_sub_rev y0 z] at hgeom
  have hx : 0 < ‖z - x0‖ := lt_of_lt_of_le (by linarith only [hR]) hzR
  have hy : 0 < ‖z - y0‖ := lt_of_lt_of_le (half_pos hx) hgeom
  have hxpow : 0 < ‖z - x0‖ ^ p := Real.rpow_pos_of_pos hx _
  have hypow : 0 < ‖z - y0‖ ^ p := Real.rpow_pos_of_pos hy _
  have hpow : ‖z - x0‖ ^ p ≤ (2 : ℝ) ^ p * ‖z - y0‖ ^ p := by
    calc
      _ ≤ (2 * ‖z - y0‖) ^ p :=
        Real.rpow_le_rpow (norm_nonneg _) (by linarith only [hgeom]) hp
      _ = _ := Real.mul_rpow (by norm_num) (norm_nonneg _)
  have hreal : a / ‖z - y0‖ ^ p ≤ (2 : ℝ) ^ p * (a / ‖z - x0‖ ^ p) := by
    apply (div_le_iff₀ hypow).2
    calc
      a = (a * ‖z - x0‖ ^ p) / ‖z - x0‖ ^ p := by
        rw [mul_div_cancel_right₀ _ hxpow.ne']
      _ ≤ (a * ((2 : ℝ) ^ p * ‖z - y0‖ ^ p)) / ‖z - x0‖ ^ p :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow ha) hxpow.le
      _ = ((2 : ℝ) ^ p * (a / ‖z - x0‖ ^ p)) * ‖z - y0‖ ^ p := by ring
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _)]
  exact ENNReal.ofReal_le_ofReal hreal

/-- Split at the half-radius ball: only its local bound is needed.
The far complement is compared with the original tail, without bounding u there. -/
private theorem naturalReplacement_ordinaryTail_buffered_center_le {d : ℕ} (hd : 0 < d)
    {s : ℝ} (hs : 0 < s) {R : ℝ} (hR : 0 < R)
    (x0 y0 : Space d) (hcenter : dist y0 x0 ≤ R / 4)
    {r : ℝ} (hr : 0 < r) (hrR : r ≤ R / 2)
    (A : ℝ) (hA : 0 ≤ A) (u : SpaceTime d → ℝ) (t : ℝ)
    (hbound : ∀ᵐ z ∂(volume : Measure (Space d)).restrict (ball x0 (R / 2)),
      |u (t, z)| ≤ A) :
    tail s r y0 u t ≤
      ENNReal.ofReal
        (((d : ℝ) * (volume : Measure (Space d)).real (ball 0 1) / (2 * s)) * A) +
      ENNReal.ofReal ((2 : ℝ) ^ ((d : ℝ) + 2 * s)) * tail s (R / 2) x0 u t := by
  let E : Set (Space d) := (ball y0 r)ᶜ
  let B : Set (Space d) := ball x0 (R / 2)
  let F : Space d → ℝ≥0∞ := fun z =>
    ENNReal.ofReal (|u (t, z)| / ‖z - y0‖ ^ ((d : ℝ) + 2 * s))
  let G : Space d → ℝ≥0∞ := fun z =>
    ENNReal.ofReal (A / ‖z - y0‖ ^ ((d : ℝ) + 2 * s))
  let H : Space d → ℝ≥0∞ := fun z =>
    ENNReal.ofReal (|u (t, z)| / ‖z - x0‖ ^ ((d : ℝ) + 2 * s))
  let K : ℝ≥0∞ := ENNReal.ofReal ((2 : ℝ) ^ ((d : ℝ) + 2 * s))
  let q : ℝ≥0∞ := ENNReal.ofReal (r ^ (2 * s))
  have hB : MeasurableSet B := measurableSet_ball
  have hnearSub : E ∩ B ⊆ ball x0 (R / 2) := inter_subset_right
  have hnearBound := ae_restrict_of_ae_restrict_of_subset hnearSub hbound
  have hnear : (∫⁻ z in E ∩ B, F z) ≤ ∫⁻ z in E, G z := by
    calc
      _ ≤ ∫⁻ z in E ∩ B, G z := by
        apply lintegral_mono_ae
        filter_upwards [hnearBound] with z hz
        exact ENNReal.ofReal_le_ofReal
          (div_le_div_of_nonneg_right hz (Real.rpow_nonneg (norm_nonneg _) _))
      _ ≤ _ := lintegral_mono_set inter_subset_left
  have hnearScaled : q * (∫⁻ z in E ∩ B, F z) ≤
      ENNReal.ofReal
        (((d : ℝ) * (volume : Measure (Space d)).real (ball 0 1) / (2 * s)) * A) := by
    calc
      _ ≤ q * (∫⁻ z in E, G z) := mul_le_mul_of_nonneg_left hnear bot_le
      _ = tail s r y0 (fun _ : SpaceTime d => A) t := by
        simp only [tail, q, E, G, abs_of_nonneg hA]
      _ = _ := ordinaryTail_constant_eq hd hs hr y0 A hA t
  have hfar : (∫⁻ z in E \ B, F z) ≤ K * (∫⁻ z in Bᶜ, H z) := by
    calc
      _ ≤ ∫⁻ z in E \ B, K * H z := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem (measurableSet_ball.compl.diff hB)] with z hz
        exact naturalReplacement_tail_kernel_le hs hR x0 y0 z hcenter hz.2
          |u (t, z)| (abs_nonneg _)
      _ = K * (∫⁻ z in E \ B, H z) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (lintegral_mono_set (fun _ hz => hz.2)) bot_le
  have hq : q ≤ ENNReal.ofReal ((R / 2) ^ (2 * s)) :=
    ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow hr.le hrR (by positivity))
  have hfarScaled : q * (∫⁻ z in E \ B, F z) ≤ K * tail s (R / 2) x0 u t := by
    calc
      _ ≤ q * (K * (∫⁻ z in Bᶜ, H z)) := mul_le_mul_of_nonneg_left hfar bot_le
      _ = K * (q * (∫⁻ z in Bᶜ, H z)) := by ac_rfl
      _ ≤ K * (ENNReal.ofReal ((R / 2) ^ (2 * s)) * (∫⁻ z in Bᶜ, H z)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hq bot_le) bot_le
      _ = _ := rfl
  have hsplit := lintegral_inter_add_sdiff
    (μ := (volume : Measure (Space d))) F E hB
  change q * (∫⁻ z in E, F z) ≤ _
  rw [← hsplit, mul_add]
  exact add_le_add hnearScaled hfarScaled

/-- The actual radius-r tail belongs to time L² using only the local B1
bound and the original extended infinity-tail at (1,0). Finiteness is established
in ENNReal before passing to real values. -/
theorem local_ordinaryTail_time_bound_memLp_two_of_original_infinityTail
    {d : ℕ} (hd : 0 < d) {s : ℝ} (hs : 0 < s)
    (a b : ℝ) (x₀ : Space d) (hx₀ : x₀ ∈ ball (0 : Space d) (1 / 2))
    (r : ℝ) (hr : 0 < r) (hr1 : r ≤ 1) (M : ℝ) (hM : 0 ≤ M)
    (u : SpaceTime d → ℝ)
    (hu : AEStronglyMeasurable u (volume.restrict (Ioo a b ×ˢ univ)))
    (hlocal : ∀ᵐ z ∂volume.restrict (Ioo a b ×ˢ ball (0 : Space d) 1), |u z| ≤ M)
    (hfinite : tailTimeNorm ∞ (Ioo a b) s 1 (0 : Space d) u < ∞) :
    (∀ᵐ t ∂volume.restrict (Ioo a b), tail s r x₀ u t ≤
      ENNReal.ofReal (((d : ℝ) * (volume : Measure (Space d)).real
        (ball (0 : Space d) 1) / (2 * s)) * M +
        (2 : ℝ) ^ ((d : ℝ) + 2 * s) *
          (tailTimeNorm ∞ (Ioo a b) s 1 (0 : Space d) u).toReal)) ∧
    (∀ᵐ t ∂volume.restrict (Ioo a b), tail s r x₀ u t < ∞) ∧
    MemLp (fun t => (tail s r x₀ u t).toReal) 2 (volume.restrict (Ioo a b)) := by
  let I := Ioo a b
  let μI : Measure ℝ := volume.restrict I
  let C : ℝ := (d : ℝ) * (volume : Measure (Space d)).real (ball 0 1) / (2 * s)
  let K : ℝ := (2 : ℝ) ^ ((d : ℝ) + 2 * s)
  let S : ℝ := (tailTimeNorm ∞ I s 1 (0 : Space d) u).toReal
  let B : ℝ := C * M + K * S
  have hC : 0 ≤ C := (tail_radial_coefficient_pos hd hs).le
  have hK : 0 ≤ K := Real.rpow_nonneg (by norm_num) _
  have hS : 0 ≤ S := ENNReal.toReal_nonneg
  have hB : 0 ≤ B := add_nonneg (mul_nonneg hC hM) (mul_nonneg hK hS)
  have hcenter : dist x₀ (0 : Space d) ≤ (2 : ℝ) / 4 := by
    simpa only [show (2 : ℝ) / 4 = 1 / 2 by norm_num] using (mem_ball.mp hx₀).le
  have hboundSlices := ae_slices_of_ae_spacetime_restrict hlocal
  have hbase := (ordinaryTail_ae_le_of_tailTimeNorm_top_lt_top
    I s 1 (0 : Space d) u hu hfinite).2
  have htailBound : ∀ᵐ t ∂μI, tail s r x₀ u t ≤ ENNReal.ofReal B := by
    filter_upwards [hboundSlices, hbase] with t ht hb
    have hsplit := naturalReplacement_ordinaryTail_buffered_center_le hd hs
      (by norm_num : (0 : ℝ) < 2) (0 : Space d) x₀ hcenter hr
      (by simpa only [show (2 : ℝ) / 2 = 1 by norm_num] using hr1) M hM u t
      (by simpa only [show (2 : ℝ) / 2 = 1 by norm_num] using ht)
    have hsplit' : tail s r x₀ u t ≤
        ENNReal.ofReal (C * M) + ENNReal.ofReal K * tail s 1 (0 : Space d) u t := by
      simpa only [show (2 : ℝ) / 2 = 1 by norm_num] using hsplit
    calc
      _ ≤ ENNReal.ofReal (C * M) + ENNReal.ofReal K * tail s 1 (0 : Space d) u t := hsplit'
      _ ≤ ENNReal.ofReal (C * M) + ENNReal.ofReal K * ENNReal.ofReal S :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hb bot_le)
      _ = ENNReal.ofReal B := by
        rw [← ENNReal.ofReal_mul hK, ← ENNReal.ofReal_add (mul_nonneg hC hM) (mul_nonneg hK hS)]
  have htailFinite : ∀ᵐ t ∂μI, tail s r x₀ u t < ∞ := by
    filter_upwards [htailBound] with t ht
    exact ht.trans_lt ENNReal.ofReal_lt_top
  let v : SpaceTime d → ℝ := hu.mk u
  have hvm : Measurable v := hu.measurable_mk
  have hrep : ∀ᵐ t ∂μI,
      (fun y : Space d => u (t, y)) =ᵐ[volume] (fun y => v (t, y)) := by
    simpa only [I, μI, Measure.restrict_univ, Filter.EventuallyEq] using
      (ae_slices_of_ae_spacetime_restrict hu.ae_eq_mk)
  have htailEq : (fun t => tail s r x₀ u t) =ᵐ[μI] (fun t => tail s r x₀ v t) := by
    filter_upwards [hrep] with t ht
    exact tail_congr_ae s r x₀ t ht
  have htailRealMeas : AEStronglyMeasurable (fun t => (tail s r x₀ u t).toReal) μI := by
    apply ((ENNReal.measurable_toReal.comp (measurable_tail_time s r x₀
      hvm)).aestronglyMeasurable.restrict).congr
    filter_upwards [htailEq] with t ht
    exact congrArg ENNReal.toReal ht.symm
  have htailNorm : ∀ᵐ t ∂μI, ‖(tail s r x₀ u t).toReal‖ ≤ B := by
    filter_upwards [htailBound, htailFinite] with t ht htfin
    rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
    have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top ht
    simpa only [ENNReal.toReal_ofReal hB] using hreal
  have : IsFiniteMeasure μI := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  exact ⟨htailBound, htailFinite, MemLp.of_bound htailRealMeas B htailNorm⟩


end MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications
