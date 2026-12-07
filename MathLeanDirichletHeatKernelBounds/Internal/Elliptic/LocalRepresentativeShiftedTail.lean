/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.LocalPowerPhysicalTail
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.SubcriticalGrowthWeightedTail
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.EnergyTailScaling
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Shifted physical tail decay from an actual local Hölder representative.
The raw exterior profile is preserved up to global AE equality. -/

@[expose] public section
noncomputable section
namespace MathLeanDirichletHeatKernelBounds.Internal

open MeasureTheory Set Metric
open scoped ENNReal

private theorem lrs_add_in_double_ball {d : ℕ} (x y : Space d)
    (hx : ‖x‖ < 1) (hy : ‖y‖ < 1 / 4) : x + y ∈ ball (0 : Space d) 2 := by
  rw [mem_ball, dist_zero_right]
  exact (norm_add_le x y).trans_lt (by linarith)

private theorem lrs_absorb (A M N B W : ℝ)
    (hA : 0 ≤ A) (hM : 0 ≤ M) (hN : 0 ≤ N) (hB : 0 ≤ B) (hW : 0 ≤ W) :
    A + B * N + M * W ≤ (1 + B + W) * (A + M + N) := by
  have hAs : A ≤ A + M + N := by linarith
  have hMs : M ≤ A + M + N := by linarith
  have hNs : N ≤ A + M + N := by linarith
  calc
    A + B * N + M * W ≤
        (A + M + N) + B * (A + M + N) + W * (A + M + N) :=
      add_le_add (add_le_add hAs (mul_le_mul_of_nonneg_left hNs hB))
        (by simpa only [mul_comm M W] using mul_le_mul_of_nonneg_left hMs hW)
    _ = (1 + B + W) * (A + M + N) := by ring

/-- Local pointwise Hölder data for a genuine representative imply shifted
physical-tail decay of the original raw profile, preserving its exterior data. -/
theorem local_representative_shifted_physical_tail_bound_exists
    {d : ℕ} (hd : 0 < d) {s beta : ℝ}
    (hs : 0 < s) (hbeta0 : 0 ≤ beta) (hbeta : beta < 2 * s) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (u v : Space d → ℝ), AEMeasurable u (volume : Measure (Space d)) →
        weightedTailNorm s u < ∞ → Measurable v →
        u =ᵐ[volume.restrict (ball (0 : Space d) 2)] v →
      ∀ A M : ℝ, 0 ≤ A → 0 ≤ M →
        (∀ x ∈ ball (0 : Space d) 2, |v x| ≤ M) →
        (∀ x ∈ ball (0 : Space d) 2, ∀ y ∈ ball (0 : Space d) 2,
          |v x - v y| ≤ A * ‖x - y‖ ^ beta) →
      ∀ x0 ∈ ball (0 : Space d) 1, ∀ r : ℝ, 0 < r → r ≤ 1 / 64 →
        tail s r x0 (fun z : SpaceTime d => u z.2 - v x0) 0 < ∞ ∧
        (tail s r x0 (fun z : SpaceTime d => u z.2 - v x0) 0).toReal ≤
          C * (A + M + (weightedTailNorm s u).toReal) * r ^ beta := by
  classical
  let W1 : ℝ≥0∞ := weightedTailNorm s (fun _ : Space d => (1 : ℝ))
  have hW1 : W1 < ∞ := by
    apply weightedTailNorm_lt_top_of_ae_subcritical_growth hd s 0 1 hs
      (by norm_num) (mul_pos (by norm_num) hs) (by norm_num)
      (measurable_const.aemeasurable)
    filter_upwards [] with x
    simp only [abs_one, Real.rpow_zero, mul_one, le_refl]
  let B : ℝ := (3 : ℝ) ^ ((d : ℝ) + 2 * s)
  have hB : 0 < B := Real.rpow_pos_of_pos (by norm_num) _
  have hWreal : 0 ≤ W1.toReal := ENNReal.toReal_nonneg
  have powerFactory := local_power_growth_physical_tail_bound_exists hd hs hbeta0 hbeta
  refine powerFactory.elim ?_
  intro Cp powerData
  let C : ℝ := Cp * (1 + B + W1.toReal)
  have hC : 0 < C := mul_pos powerData.1
    (add_pos_of_pos_of_nonneg (add_pos zero_lt_one hB) hWreal)
  refine ⟨C, hC, ?_⟩
  intro u v hu hun hv huv A M hA hM hheight hholder
  let u0 : Space d → ℝ := hu.mk u
  let w : Space d → ℝ := (ball (0 : Space d) 2).piecewise v u0
  have hw : Measurable w := hv.piecewise measurableSet_ball hu.measurable_mk
  have hwlocal (y : Space d) (hy : y ∈ ball (0 : Space d) 2) : w y = v y := by
    simp only [w, Set.piecewise, ite_eq_left hy]
  have hweq : w =ᵐ[volume] u := by
    filter_upwards [ae_imp_of_ae_restrict huv, hu.ae_eq_mk] with y hrep hy0
    by_cases hy : y ∈ ball (0 : Space d) 2
    · simpa only [w, Set.piecewise, ite_eq_left hy] using (hrep hy).symm
    · simpa only [w, Set.piecewise, ite_eq_right hy] using hy0.symm
  have hwNorm : weightedTailNorm s w = weightedTailNorm s u :=
    weightedTailNorm_congr_ae s hweq
  intro x0 hx0 r hr hrsmall
  have hxnorm : ‖x0‖ < 1 := by simpa only [mem_ball, dist_zero_right] using hx0
  have hx2 : x0 ∈ ball (0 : Space d) 2 := by
    rw [mem_ball, dist_zero_right]
    exact hxnorm.trans (by norm_num)
  have hc : |v x0| ≤ M := hheight x0 hx2
  let O := LinearIsometryEquiv.refl ℝ (Space d)
  let S := spatialAffine x0 1 (by norm_num : (0 : ℝ) < 1) O
  have hS (y : Space d) : S y = x0 + y := by
    change x0 + (1 : ℝ) • y = x0 + y
    rw [one_smul]
  have hSzero : S (0 : Space d) = x0 := by rw [hS, add_zero]
  have hwS : Measurable (fun y => w (S y)) := hw.comp S.continuous.measurable
  let q : Space d → ℝ := fun y => w (S y) - v x0
  have hlocal : ∀ y ∈ ball (0 : Space d) (1 / 4), |q y| ≤ A * ‖y‖ ^ beta := by
    intro y hy
    have hynorm : ‖y‖ < 1 / 4 := by simpa only [mem_ball, dist_zero_right] using hy
    have hxy := lrs_add_in_double_ball x0 y hxnorm hynorm
    change |w (S y) - v x0| ≤ _
    rw [hS, hwlocal (x0 + y) hxy]
    simpa only [add_sub_cancel_left] using hholder (x0 + y) hxy x0 hx2
  have hN : 0 ≤ (d : ℝ) + 2 * s :=
    add_nonneg (Nat.cast_nonneg _) (mul_nonneg (by norm_num) hs.le)
  have hfactor : (1 + ‖x0‖ + 1) ^ ((d : ℝ) + 2 * s) ≤ B :=
    Real.rpow_le_rpow (by linarith [norm_nonneg x0]) (by linarith) hN
  have htranslate : weightedTailNorm s (fun y => w (S y)) ≤
      ENNReal.ofReal B * weightedTailNorm s u := by
    have ht := weightedTailNorm_spatialAffine_le hd s hs w hw x0 1 (by norm_num) O
    simp only [one_pow, inv_one, ENNReal.ofReal_one, one_mul] at ht
    rw [hwNorm] at ht
    exact ht.trans (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hfactor) bot_le)
  have hconstantNorm : weightedTailNorm s (fun _ : Space d => -v x0) =
      ENNReal.ofReal |v x0| * W1 := by
    simpa only [mul_one, abs_neg] using weightedTailNorm_smul s (-v x0) (fun _ : Space d => 1)
  have htriangle : weightedTailNorm s q ≤
      weightedTailNorm s (fun y => w (S y)) + ENNReal.ofReal |v x0| * W1 := by
    have ht := weightedTailNorm_add_le s hwS (w := fun _ : Space d => -v x0)
    simpa only [q, sub_eq_add_neg, hconstantNorm] using ht
  have hbound : weightedTailNorm s q ≤
      ENNReal.ofReal B * weightedTailNorm s u + ENNReal.ofReal M * W1 :=
    htriangle.trans (add_le_add htranslate
      (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hc) bot_le))
  have hBN : ENNReal.ofReal B * weightedTailNorm s u < ∞ :=
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top hun
  have hMW : ENNReal.ofReal M * W1 < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hW1
  have hsum : ENNReal.ofReal B * weightedTailNorm s u + ENNReal.ofReal M * W1 < ∞ :=
    ENNReal.add_lt_top.2 ⟨hBN, hMW⟩
  have hqfinite : weightedTailNorm s q < ∞ := lt_of_le_of_lt hbound hsum
  have hqreal : (weightedTailNorm s q).toReal ≤
      B * (weightedTailNorm s u).toReal + M * W1.toReal := by
    have ht := ENNReal.toReal_mono hsum.ne hbound
    simpa only [ENNReal.toReal_add hBN.ne hMW.ne, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hB.le, ENNReal.toReal_ofReal hM] using ht
  have hcenter : ‖(0 : Space d)‖ ≤ 8 * r := by
    simpa only [norm_zero] using mul_nonneg (by norm_num : (0 : ℝ) ≤ 8) hr.le
  have htailData := powerData.2 q A hA hqfinite hlocal r hr hrsmall (0 : Space d) hcenter
  have hmodelTail : tail s r (0 : Space d) (fun z : SpaceTime d => q z.2) 0 =
      tail s r x0 (fun z : SpaceTime d => w z.2 - v x0) 0 := by
    have ht := tail_spatialAffine hd s hs (fun z : SpaceTime d => w z.2 - v x0)
      ((hw.comp measurable_snd).sub measurable_const) 0 x0 1 (by norm_num) O
      0 (0 : Space d) r hr
    have htime : timeAffine 0 1 s (by norm_num : (0 : ℝ) < 1) 0 = 0 := by
      simp only [timeAffine_apply, Real.one_rpow, mul_zero, add_zero]
    rw [htime] at ht
    change tail s r (0 : Space d) (fun z : SpaceTime d => q z.2) 0 =
      tail s (1 * r) (S (0 : Space d)) (fun z : SpaceTime d => w z.2 - v x0) 0 at ht
    simpa only [one_mul, hSzero] using ht
  have hrawTail : tail s r x0 (fun z : SpaceTime d => w z.2 - v x0) 0 =
      tail s r x0 (fun z : SpaceTime d => u z.2 - v x0) 0 := by
    apply tail_congr_ae s r x0 0
    filter_upwards [hweq] with y hy
    rw [hy]
  have htailEq := hmodelTail.trans hrawTail
  rw [htailEq] at htailData
  refine ⟨htailData.1, htailData.2.trans ?_⟩
  have habsorb : A + (weightedTailNorm s q).toReal ≤
      (1 + B + W1.toReal) * (A + M + (weightedTailNorm s u).toReal) := by
    calc
      _ ≤ A + (B * (weightedTailNorm s u).toReal + M * W1.toReal) :=
        add_le_add le_rfl hqreal
      _ = A + B * (weightedTailNorm s u).toReal + M * W1.toReal := by ring
      _ ≤ _ := lrs_absorb A M (weightedTailNorm s u).toReal B W1.toReal
        hA hM ENNReal.toReal_nonneg hB.le hWreal
  calc
    Cp * (A + (weightedTailNorm s q).toReal) * r ^ beta ≤
        Cp * ((1 + B + W1.toReal) * (A + M + (weightedTailNorm s u).toReal)) * r ^ beta :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left habsorb powerData.1.le)
        (Real.rpow_nonneg hr.le beta)
    _ = C * (A + M + (weightedTailNorm s u).toReal) * r ^ beta := by
      dsimp only [C]
      ring

end MathLeanDirichletHeatKernelBounds.Internal
