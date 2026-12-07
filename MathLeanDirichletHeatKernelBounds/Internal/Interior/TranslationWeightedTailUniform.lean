/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Interior.TranslationSignedPowerBalance
import MathLeanDirichletHeatKernelBounds.Internal.Interior.BufferedTailTimeNorm
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.EnergyTailScaling
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Uniform actual weighted tails of spatial finite differences.

The original local AE bound and the original finite extended infinity-tail
produce the estimate. The constant precedes the kernel, solution and shift.
No sign, global L², ellipticity, or translated regularity assumption is used.
This supplies tail data for the exterior terms in Byun2023-main.tex:1312--1340;
it does not assert the coercivity estimate or a Hölder conclusion.
-/

public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open MeasureTheory Set Metric Filter
open MathLeanDirichletHeatKernelBounds.Internal
open MathLeanDirichletHeatKernelBounds.Internal.Variational
open scoped ENNReal

/-- Splitting at the unit ball converts a local AE bound and the actual
radius-one tail to a weighted-tail bound. No spatial measurability is needed. -/
private theorem weightedTailNorm_le_local_bound_add_tail_one
    {d : ℕ} {s : ℝ} (hs : 0 < s) (v : SpaceTime d → ℝ) (t M : ℝ)
    (hM : 0 ≤ M)
    (hlocal : ∀ᵐ x ∂(volume : Measure (Space d)).restrict (ball 0 1),
      |v (t, x)| ≤ M) :
    weightedTailNorm s (fun x => v (t, x)) ≤
      ENNReal.ofReal (M * (volume : Measure (Space d)).real (ball 0 1)) +
        tail s 1 0 v t := by
  let B : Set (Space d) := ball 0 1
  let m : ℝ := (d : ℝ) + 2 * s
  let F : Space d → ℝ≥0∞ := fun x =>
    ENNReal.ofReal (|v (t, x)| / (1 + ‖x‖) ^ m)
  have hm : 0 ≤ m := add_nonneg (Nat.cast_nonneg d) (by positivity)
  have hnear : (∫⁻ x in B, F x) ≤
      ENNReal.ofReal (M * (volume : Measure (Space d)).real B) := by
    calc
      _ ≤ ∫⁻ _x in B, ENNReal.ofReal M := by
        apply lintegral_mono_ae
        filter_upwards [hlocal] with x hx
        have hden : 1 ≤ (1 + ‖x‖) ^ m :=
          Real.one_le_rpow (by linarith only [norm_nonneg x]) hm
        have hfrac : |v (t, x)| / (1 + ‖x‖) ^ m ≤ M := by
          apply (div_le_iff₀ (lt_of_lt_of_le zero_lt_one hden)).2
          exact hx.trans (le_mul_of_one_le_right hM hden)
        exact ENNReal.ofReal_le_ofReal hfrac
      _ = ENNReal.ofReal M * (volume : Measure (Space d)) B := by simp
      _ = _ := by
        rw [ENNReal.ofReal_mul hM,
          ofReal_measureReal (measure_ball_lt_top.ne)]
  have hfar : (∫⁻ x in Bᶜ, F x) ≤ tail s 1 0 v t := by
    have hpoint (x : Space d) (hx : x ∈ Bᶜ) :
        F x ≤ ENNReal.ofReal (|v (t, x)| / ‖x‖ ^ m) := by
      have hxnorm : 1 ≤ ‖x‖ := by
        exact le_of_not_gt (by simpa only [B, Set.mem_compl_iff, mem_ball, dist_zero_right] using
          hx)
      have hpow : ‖x‖ ^ m ≤ (1 + ‖x‖) ^ m :=
        Real.rpow_le_rpow (norm_nonneg x) (by linarith) hm
      have hnormpow : 0 < ‖x‖ ^ m :=
        Real.rpow_pos_of_pos (zero_lt_one.trans_le hxnorm) _
      have hden : 0 < (1 + ‖x‖) ^ m :=
        Real.rpow_pos_of_pos (by positivity) _
      apply ENNReal.ofReal_le_ofReal
      apply (div_le_div_iff₀ hden hnormpow).2
      exact mul_le_mul_of_nonneg_left hpow (abs_nonneg _)
    calc
      _ ≤ ∫⁻ x in Bᶜ, ENNReal.ofReal (|v (t, x)| / ‖x‖ ^ m) := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem (measurableSet_ball.compl)] with x hx
        exact hpoint x hx
      _ = _ := by simp only [tail, Real.one_rpow, ENNReal.ofReal_one,
        one_mul, sub_zero, B, m]
  calc
    weightedTailNorm s (fun x => v (t, x)) =
        (∫⁻ x in B, F x) + ∫⁻ x in Bᶜ, F x :=
      (lintegral_add_compl F measurableSet_ball).symm
    _ ≤ _ := add_le_add hnear hfar

/-- The affine tail identity transported through an actual AE section.
This avoids asking for a measurable original representative. -/
private theorem tail_one_translation_of_section_eq
    {d : ℕ} (hd : 0 < d) {s : ℝ} (hs : 0 < s)
    (u : SpaceTime d → ℝ) (t : ℝ) (h : Space d)
    (v : Space d → ℝ) (hv : Measurable v)
    (heq : (fun x => u (t, x)) =ᵐ[volume] v) :
    tail s 1 0 (fun z => u (z.1, z.2 + h)) t = tail s 1 h u t := by
  let V : SpaceTime d → ℝ := fun z => v z.2
  have hV : Measurable V := hv.comp measurable_snd
  have hshift : (fun x => u (t, x + h)) =ᵐ[volume] (fun x => v (x + h)) :=
    (measurePreserving_add_right (volume : Measure (Space d)) h).quasiMeasurePreserving.ae heq
  have haff := tail_spatialAffine hd s hs V hV 0 h 1 zero_lt_one
    (LinearIsometryEquiv.refl ℝ (Space d)) t 0 1 zero_lt_one
  have haff' : tail s 1 0 (fun z => v (z.2 + h)) t = tail s 1 h V t := by
    simpa [V, timeAffine_apply, spatialAffine_apply, Real.one_rpow, add_comm] using haff
  exact (tail_congr_ae s 1 0 t hshift).trans
    (haff'.trans (tail_congr_ae s 1 h t heq).symm)

/-- Actual uniform weighted-tail control for the finite difference of the
original unforced weak solution. Extended finiteness is assumed for the
original tail before its real value is used. All conclusions concern the
original open time interval, and include the zero shift. -/
theorem publicWeak_translation_weightedTail_uniform_exists
    {d : ℕ} (hd : 0 < d) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (K : Kernel d) (u : SpaceTime d → ℝ),
        IsWeakSolution s K (Ioo (-1 : ℝ) 0) (ball 0 2) u 0 →
        (∀ (t : ℝ) (x y a : Space d), K t (x + a) (y + a) = K t x y) →
        tailTimeNorm ∞ (Ioo (-1 : ℝ) 0) s 1 0 u < ∞ →
        (∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict
          (Ioo (-1 : ℝ) 0 ×ˢ ball (0 : Space d) 2), |u z| ≤ 1) →
        ∀ (h : Space d), ‖h‖ ≤ (1 : ℝ) / 8 →
          let w : SpaceTime d → ℝ := fun z => u (z.1, z.2 + h) - u z
          let M : ℝ := C * (1 + (tailTimeNorm ∞ (Ioo (-1 : ℝ) 0) s 1 0 u).toReal)
          (∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioo (-1 : ℝ) 0),
            weightedTailNorm s (fun x => w (t, x)) ≤ ENNReal.ofReal M) ∧
          eLpNorm (fun t => weightedTailNorm s (fun x => w (t, x))) ∞
            ((volume : Measure ℝ).restrict (Ioo (-1 : ℝ) 0)) ≤ ENNReal.ofReal M ∧
          eLpNorm (fun t => weightedTailNorm s (fun x => w (t, x))) ∞
            ((volume : Measure ℝ).restrict (Ioo (-1 : ℝ) 0)) < ∞ ∧
          (∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioo (-1 : ℝ) 0),
            weightedTailNorm s (fun x => w (t, x)) < ∞) := by
  let V : ℝ := (volume : Measure (Space d)).real (ball 0 1)
  let B : ℝ := (d : ℝ) * V / (2 * s)
  let A : ℝ := (2 : ℝ) ^ ((d : ℝ) + 2 * s)
  let C : ℝ := 2 * V + B + A + 2
  have hV : 0 ≤ V := measureReal_nonneg
  have hB : 0 ≤ B := (tail_radial_coefficient_pos hd hs0).le
  have hA : 0 ≤ A := Real.rpow_nonneg (by norm_num) _
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro K u hu htrans htail hlocal h hh
  let I : Set ℝ := Ioo (-1 : ℝ) 0
  let w : SpaceTime d → ℝ := fun z => u (z.1, z.2 + h) - u z
  let S : ℝ := (tailTimeNorm ∞ I s 1 0 u).toReal
  let M : ℝ := C * (1 + S)
  have hum := hu.2.2.2.1
  obtain ⟨_, _, hwlocal⟩ := publicWeak_translation_difference_tail hd hs0 hs1
    hu htrans htail hlocal h hh
  obtain ⟨hS, hbase⟩ := ordinaryTail_ae_le_of_tailTimeNorm_top_lt_top I s 1 0 u hum htail
  obtain ⟨B', _, hBeq, hcenters⟩ := ordinaryTail_buffered_center_le_ae_time_exists hd hs0
  have hcenterTime := hcenters 2 (by norm_num) 0 1 (by norm_num) I u hlocal
  have hcenter : dist h (0 : Space d) ≤ (2 : ℝ) / 4 := by
    rw [dist_zero_right]
    linarith only [hh]
  have hUm := hum.aemeasurable
  let U : SpaceTime d → ℝ := hUm.mk u
  have hU : Measurable U := hUm.measurable_mk
  have hsections : ∀ᵐ t ∂(volume : Measure ℝ).restrict I,
      (fun x => u (t, x)) =ᵐ[volume] (fun x => U (t, x)) := by
    simpa only [Measure.restrict_univ, Filter.EventuallyEq] using
      (ae_slices_of_ae_spacetime_restrict (D := univ) hUm.ae_eq_mk)
  have hbound : ∀ᵐ t ∂(volume : Measure ℝ).restrict I,
      weightedTailNorm s (fun x => w (t, x)) ≤ ENNReal.ofReal M := by
    filter_upwards [hsections, hcenterTime, hbase, hwlocal] with t ht hc hb hwloc
    have hshiftEq : (fun x => u (t, x + h)) =ᵐ[volume] (fun x => U (t, x + h)) :=
      (measurePreserving_add_right (volume : Measure (Space d)) h).quasiMeasurePreserving.ae ht
    have hus : AEMeasurable (fun x => u (t, x + h)) volume :=
      ((hU.comp (measurable_const.prodMk (measurable_id.add_const h))).aemeasurable).congr
        hshiftEq.symm
    have huu : AEMeasurable (fun x => u (t, x)) volume :=
      ((hU.comp (measurable_const.prodMk measurable_id)).aemeasurable).congr ht.symm
    have htriangle := tail_add_le_ae s 1 0
      (u := fun z => u (z.1, z.2 + h)) (v := fun z => -u z) t hus huu.neg
    have hneg : tail s 1 0 (fun z => -u z) t = tail s 1 0 u t := by
      simpa only [neg_one_mul, abs_neg, abs_one, ENNReal.ofReal_one, one_mul] using
        tail_smul s 1 (-1) 0 u t
    have hshift := tail_one_translation_of_section_eq hd hs0 u t h
      (fun x => U (t, x)) (hU.comp (measurable_const.prodMk measurable_id)) ht
    have hch := hc h hcenter 1 zero_lt_one (by norm_num)
    rw [hBeq] at hch
    have hch' : tail s 1 h u t ≤ ENNReal.ofReal B + ENNReal.ofReal A * tail s 1 0 u t := by
      simpa only [mul_one, show (2 : ℝ) / 2 = 1 by norm_num] using hch
    have htw : tail s 1 0 w t ≤ ENNReal.ofReal B +
        ENNReal.ofReal A * ENNReal.ofReal S + ENNReal.ofReal S := by
      calc
        _ ≤ tail s 1 0 (fun z => u (z.1, z.2 + h)) t +
            tail s 1 0 (fun z => -u z) t := by
          simpa only [w, sub_eq_add_neg] using htriangle
        _ = tail s 1 h u t + tail s 1 0 u t := by rw [hshift, hneg]
        _ ≤ _ := add_le_add
          (hch'.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hb bot_le))) hb
    have hnear := weightedTailNorm_le_local_bound_add_tail_one hs0 w t 2
      (by norm_num) hwloc
    have hreal : 2 * V + (B + A * S + S) ≤ M := by
      have h0 : 0 ≤ 2 * V + B := add_nonneg (mul_nonneg (by norm_num) hV) hB
      have h1 : 0 ≤ (2 * V + B + 1) * S :=
        mul_nonneg (by linarith only [h0]) hS
      dsimp [M, C]
      nlinarith only [hA, h1]
    calc
      weightedTailNorm s (fun x => w (t, x)) ≤ ENNReal.ofReal (2 * V) +
          (ENNReal.ofReal B + ENNReal.ofReal A * ENNReal.ofReal S + ENNReal.ofReal S) :=
        hnear.trans (add_le_add le_rfl htw)
      _ = ENNReal.ofReal (2 * V + (B + A * S + S)) := by
        rw [← ENNReal.ofReal_mul hA,
          ← ENNReal.ofReal_add hB (mul_nonneg hA hS),
          ← ENNReal.ofReal_add (add_nonneg hB (mul_nonneg hA hS)) hS,
          ← ENNReal.ofReal_add (mul_nonneg (by norm_num) hV)
            (add_nonneg (add_nonneg hB (mul_nonneg hA hS)) hS)]
      _ ≤ ENNReal.ofReal M := ENNReal.ofReal_le_ofReal hreal
  let W : SpaceTime d → ℝ := fun z => U (z.1, z.2 + h) - U z
  have hW : Measurable W :=
    (hU.comp (measurable_fst.prodMk (measurable_snd.add_const h))).sub hU
  have hWeq : (fun t => weightedTailNorm s (fun x => w (t, x))) =ᵐ[
      (volume : Measure ℝ).restrict I]
      (fun t => weightedTailNorm s (fun x => W (t, x))) := by
    filter_upwards [hsections] with t ht
    have hshift :=
      (measurePreserving_add_right (volume : Measure (Space d)) h).quasiMeasurePreserving.ae ht
    apply weightedTailNorm_congr_ae s
    filter_upwards [hshift, ht] with x hx hy
    change u (t, x + h) - u (t, x) = U (t, x + h) - U (t, x)
    rw [hx, hy]
  have hweightedMeas : AEMeasurable
      (fun t => weightedTailNorm s (fun x => w (t, x)))
      ((volume : Measure ℝ).restrict I) :=
    (((measurable_weightedTailNorm_time s hW).aemeasurable).mono_measure
      Measure.restrict_le_self).congr hWeq.symm
  have hnorm : eLpNorm (fun t => weightedTailNorm s (fun x => w (t, x))) ∞
      ((volume : Measure ℝ).restrict I) ≤ ENNReal.ofReal M := by
    rw [eLpNorm_exponent_top hweightedMeas.aestronglyMeasurable]
    apply eLpNormEssSup_le_of_ae_eNorm_bound
    filter_upwards [hbound] with t ht
    simpa only [eNorm_eq_self] using ht
  exact ⟨hbound, hnorm, hnorm.trans_lt ENNReal.ofReal_lt_top,
    hbound.mono fun _ ht => ht.trans_lt ENNReal.ofReal_lt_top⟩

end MathLeanDirichletHeatKernelBounds.Internal.Interior
