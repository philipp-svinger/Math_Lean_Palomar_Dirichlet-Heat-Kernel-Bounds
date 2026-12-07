/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.FixedBallCutoffPublic
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.WeightedTailFromLocalHeight
import MathLeanDirichletHeatKernelBounds.Internal.Interior.ActualLpInterpolation
import MathLeanDirichletHeatKernelBounds.Internal.Interior.PhysicalL1LocalBound

/-! The bounded localized homogeneous comparison is obtained from the
original parabolic L¹ data and its ordinary tail. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Metric Set
open scoped ENNReal

/-- The local L¹ estimate and ordinary tail give a bounded cutoff of the
actual unit homogeneous solution. Both its height and its new source are
controlled by the same original data. -/
theorem parabolic_homogeneous_unit_l1_cutoff_exists
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ} (hs : 0 < s) (hs₁ : s < 1)
    (hds : 2 * s < (d : ℝ)) (hlower : 0 < lower) (hupper : lower ≤ upper) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (D : Set (Space d)), IsOpen D →
      ∀ (K : Space d → Space d → ℝ≥0∞),
        IsEllipticKernel s lower upper (fun _ : ℝ => K) →
      ∀ (u : SpaceTime d → ℝ) (T : ℝ), 0 ≤ T →
      let I := Ioo (-1 : ℝ) 0
      let J := backwardInterval s 0 (1 / 2)
      let B := ball (0 : Space d) 1
      let U := ball (0 : Space d) (1 / 2)
      let E := D ∩ ball (0 : Space d) (1 / 4)
      let M := (eLpNorm u 1 (volume.restrict (I ×ˢ B))).toReal
      let w := ((univ : Set ℝ) ×ˢ U).indicator u
      let f (z : SpaceTime d) := ∫ y in Uᶜ, u (z.1, y) * (K z.2 y).toReal
      IsWeakSolution s (fun _ => K) I (D ∩ B) u 0 →
      u =ᵐ[volume.restrict (I ×ˢ (B \ D))] 0 →
      (∀ᵐ t ∂volume.restrict I, tail s (1 / 2) (0 : Space d) u t ≤ ENNReal.ofReal T) →
        IsWeakSolution s (fun _ => K) J E w f ∧
        (∀ᵐ z ∂volume.restrict (J ×ˢ univ), |w z| ≤ C * (M + T)) ∧
        (∀ᵐ z ∂volume.restrict (J ×ˢ E), |f z| ≤ C * (M + T)) ∧
        w =ᵐ[volume.restrict (J ×ˢ (U \ D))] 0 := by
  have hgap : 2 * s * invExponent ∞ + (d : ℝ) * invExponent ∞ < 2 * s := by
    simpa only [invExponent_top, mul_zero, add_zero] using (mul_pos (by norm_num : (0 : ℝ) < 2) hs)
  obtain ⟨C₀, hC₀, hLocal⟩ := Interior.publicWeak_physical_L1_local_bound
    hd hs hs₁ hds ∞ ∞ 1 1 (by simp) (by simp) hgap lower upper hlower hupper
  obtain ⟨C₁, hC₁, hCutoff⟩ := Variational.publicWeak_fixed_ball_cutoff_exists
    hd hs hlower hupper (show (1 / 4 : ℝ) < 1 / 2 by norm_num)
  let V := (volume : Measure (Space d)).real (ball 0 (1 / 2))
  let Kt := (1 / 2 : ℝ) ^ (-2 * s)
  let B := C₀ * V + Kt
  let C := C₀ + C₁ * B
  have hV : 0 ≤ V := ENNReal.toReal_nonneg
  have hKt : 0 ≤ Kt := by dsimp [Kt]; positivity
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hC₀pos := zero_lt_one.trans_le hC₀
  have hC : 0 < C := add_pos_of_pos_of_nonneg hC₀pos (mul_nonneg hC₁.le hB)
  refine ⟨C, hC, ?_⟩
  intro D hD K hK u T hT I J B₁ U E M w f hu hzero hOrdinary
  have hM : 0 ≤ M := ENNReal.toReal_nonneg
  have hIone : backwardInterval s 0 1 = I := by simp [backwardInterval, I]
  have hJ : J = Ioo (-((1 / 2 : ℝ) ^ (2 * s))) 0 := by
    simp only [J, backwardInterval, zero_sub]
  have hJI : J ⊆ I := by
    rw [hJ]
    exact Ioo_subset_Ioo_left (neg_le_neg (Real.rpow_le_one
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) (by positivity)))
  have hU : U ⊆ B₁ := ball_subset_ball (by norm_num)
  have hE : E ⊆ D ∩ B₁ := inter_subset_inter_right _ (ball_subset_ball (by norm_num))
  have hLoc := hLocal D hD (fun _ => K) hK 0 0 1 one_pos u 0
    (hIone.symm ▸ hu) (hIone.symm ▸ hzero) T hT
    (by simp [mixedLpNorm]) (by simpa only [one_div, hIone] using hOrdinary)
  have hLoc' : eLpNorm u ∞ (volume.restrict (J ×ˢ U)) ≤ ENNReal.ofReal (C₀ * (M + T)) := by
    have hzeroNorm : (mixedLpNorm ∞ ∞ I (D ∩ B₁) (0 : SpaceTime d → ℝ)) = 0 := by
      simp [mixedLpNorm, show (fun _ : Space d => (0 : ℝ)) = 0 from rfl]
    simpa only [centeredCylinder, univ_inter, one_div, hIone, Real.one_rpow, one_mul,
      hzeroNorm, ENNReal.toReal_zero, add_zero, J, U, M, B₁] using hLoc
  have hLocFin := hLoc'.trans_lt ENNReal.ofReal_lt_top
  have hHeight : ∀ᵐ z ∂volume.restrict (J ×ˢ U), |u z| ≤ C₀ * (M + T) := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hLoc'
    rw [ENNReal.toReal_ofReal (mul_nonneg hC₀pos.le (add_nonneg hM hT))] at h
    exact (Interior.ae_abs_le_eLpNorm_top_toReal _ u hLocFin).mono fun _ hz => hz.trans h
  have hTail : ∀ᵐ t ∂volume.restrict J, weightedTailNorm s (fun y => u (t, y)) ≤
      ENNReal.ofReal (B * (M + T)) := by
    have hOrdinary' := ae_restrict_of_ae_restrict_of_subset hJI hOrdinary
    filter_upwards [ae_slices_of_ae_spacetime_restrict hHeight, hOrdinary'] with t ht ho
    have h := weightedTailNorm_le_local_height_add_ordinaryTail hs
      (by norm_num : (0 : ℝ) < 1 / 2) (mul_nonneg hC₀pos.le (add_nonneg hM hT)) u t ht
    refine h.trans (le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ho bot_le)) ?_)
    rw [← ENNReal.ofReal_toReal (measure_ball_lt_top (μ := (volume : Measure (Space d)))
      (x := 0) (r := 1 / 2)).ne, ← ENNReal.ofReal_mul (mul_nonneg hC₀pos.le (add_nonneg hM hT)),
      ← ENNReal.ofReal_mul hKt, ← ENNReal.ofReal_add (by positivity) (mul_nonneg hKt hT)]
    apply ENNReal.ofReal_le_ofReal
    change C₀ * (M + T) * V + Kt * T ≤ B * (M + T)
    dsimp only [B]
    nlinarith only [mul_nonneg hKt hM]
  have huJ := IsWeakSolution.restrict s (fun _ => K) I J (D ∩ B₁) E u 0 hu
    isOpen_Ioo hJI (hD.inter isOpen_ball) hE
  obtain ⟨hw, hwBound, hfBound⟩ := hCutoff (-((1 / 2 : ℝ) ^ (2 * s))) 0 E
    inter_subset_right (fun _ => K) hK u 0 (hJ ▸ huJ) (C₀ * (M + T)) (B * (M + T)) 0
    (by positivity) (by positivity) le_rfl (hJ ▸ hHeight) (hJ ▸ hTail)
    (Eventually.of_forall fun _ => by simp)
  rw [← hJ] at hw hwBound hfBound
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [Pi.zero_apply, zero_add] using hw
  · have hC' : C₀ ≤ C := le_add_of_nonneg_right (mul_nonneg hC₁.le hB)
    exact hwBound.mono fun _ hz => hz.trans (mul_le_mul_of_nonneg_right hC' (add_nonneg hM hT))
  · have hC' : C₁ * B ≤ C := le_add_of_nonneg_left hC₀pos.le
    filter_upwards [hfBound] with z hz
    exact (show |f z| ≤ (C₁ * B) * (M + T) by
      simpa only [Pi.zero_apply, zero_add, mul_assoc] using hz).trans
      (mul_le_mul_of_nonneg_right hC' (add_nonneg hM hT))
  · have hSub : J ×ˢ (U \ D) ⊆ I ×ˢ (B₁ \ D) :=
      prod_mono hJI (sdiff_subset_sdiff_left hU)
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hSub hzero,
      ae_restrict_mem (measurableSet_Ioo.prod (measurableSet_ball.diff hD.measurableSet) :
        MeasurableSet (J ×ˢ (U \ D)))] with z hz hzD
    change ((univ : Set ℝ) ×ˢ U).indicator u z = 0
    rw [indicator_of_mem (show z ∈ (univ : Set ℝ) ×ˢ U from ⟨mem_univ _, hzD.2.1⟩)]
    exact hz

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic
