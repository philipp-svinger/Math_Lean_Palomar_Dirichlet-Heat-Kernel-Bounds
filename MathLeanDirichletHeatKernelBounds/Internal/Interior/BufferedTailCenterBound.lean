/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.Tails
import MathLeanDirichletHeatKernelBounds.Internal.Interior.TruncatedTailBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! A uniform bound for ordinary tails at buffered centers. The estimate uses extended integrals
and allows infinite tails. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open MeasureTheory Set Metric
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ENNReal

private theorem buffered_tail_kernel_le {d : ℕ} {s R : ℝ}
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

/-- A local AE bound on the original ball controls ordinary tails at every
quarter-buffered center and every positive radius at most half the original
radius. The two coefficients depend only on dimension and fractional order. -/
theorem ordinaryTail_buffered_center_le {d : ℕ} (hd : 0 < d)
    {s : ℝ} (hs : 0 < s) {R : ℝ} (hR : 0 < R)
    (x0 y0 : Space d) (hcenter : dist y0 x0 ≤ R / 4)
    {r : ℝ} (hr : 0 < r) (hrR : r ≤ R / 2)
    (A : ℝ) (hA : 0 ≤ A) (u : SpaceTime d → ℝ) (t : ℝ)
    (hbound : ∀ᵐ z ∂(volume : Measure (Space d)).restrict (ball x0 R),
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
  have hnearSub : E ∩ B ⊆ ball x0 R := by
    intro z hz
    exact ball_subset_ball (by linarith only [hR] : R / 2 ≤ R) hz.2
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
        exact buffered_tail_kernel_le hs hR x0 y0 z hcenter hz.2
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

/-- The same explicit coefficient is chosen before all radii, centers, amplitudes
and functions. One full-measure time set works simultaneously for every buffered
center and admissible radius; only a local spacetime AE bound is used. -/
theorem ordinaryTail_buffered_center_le_ae_time_exists
    {d : ℕ} (hd : 0 < d) {s : ℝ} (hs : 0 < s) :
    ∃ C : ℝ, 0 < C ∧
      C = (d : ℝ) * (volume : Measure (Space d)).real (ball 0 1) / (2 * s) ∧
      ∀ (R : ℝ), 0 < R → ∀ (x0 : Space d) (A : ℝ), 0 ≤ A →
        ∀ (I : Set ℝ) (u : SpaceTime d → ℝ),
          (∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict (I ×ˢ ball x0 R),
            |u z| ≤ A) →
          ∀ᵐ t ∂(volume : Measure ℝ).restrict I,
            ∀ (y0 : Space d), dist y0 x0 ≤ R / 4 →
              ∀ (r : ℝ), 0 < r → r ≤ R / 2 →
                tail s r y0 u t ≤ ENNReal.ofReal (C * A) +
                  ENNReal.ofReal ((2 : ℝ) ^ ((d : ℝ) + 2 * s)) *
                    tail s (R / 2) x0 u t := by
  let C : ℝ := (d : ℝ) * (volume : Measure (Space d)).real (ball 0 1) / (2 * s)
  have hC : 0 < C :=
    div_pos (mul_pos (Nat.cast_pos.mpr hd) (unit_ball_volume_real_pos hd))
      (mul_pos (by norm_num) hs)
  refine ⟨C, hC, rfl, ?_⟩
  intro R hR x0 A hA I u hbound
  have hslices := ae_slices_of_ae_spacetime_restrict hbound
  filter_upwards [hslices] with t ht
  intro y0 hy0 r hr hrR
  exact ordinaryTail_buffered_center_le hd hs hR x0 y0 hy0 hr hrR A hA u t ht

end MathLeanDirichletHeatKernelBounds.Internal.Interior
