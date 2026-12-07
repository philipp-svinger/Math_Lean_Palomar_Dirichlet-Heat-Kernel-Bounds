/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Interior.BoundedSourcePhysicalHolder
import MathLeanDirichletHeatKernelBounds.Internal.Interior.PhysicalL1LocalBound
import MathLeanDirichletHeatKernelBounds.Internal.Interior.ActualLpInterpolation
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.MeasureBasics
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications.FrozenLocalDataTails

/-! Higher interior regularity of a homogeneous comparison with physical L¹ data. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open Filter MeasureTheory Metric Set
open scoped ENNReal

/-- The actual signed homogeneous solution has a higher Hölder representative
through the terminal time, with the original physical L¹ mass and tail. -/
theorem publicWeak_homogeneous_l1_higher_holder_closedTop_exists
    {d : ℕ} {s lower upper α : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (hα : 0 < α) (hαmax : α < min (2 * s) 1) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (K₀ : Space d → Space d → ℝ≥0∞),
        IsEllipticKernel s lower upper (fun _ : ℝ => K₀) →
        (∀ x y a, K₀ (x + a) (y + a) = K₀ x y) →
      ∀ (t₀ : ℝ) (x₀ : Space d) (R : ℝ), 0 < R →
      ∀ (u : SpaceTime d → ℝ) (T : ℝ), 0 ≤ T →
        let I := backwardInterval s t₀ R
        let D := ball x₀ R
        let A := R ^ (-(d : ℝ) - 2 * s) * (eLpNorm u 1 (volume.restrict (I ×ˢ D))).toReal + T
        IsWeakSolution s (fun _ => K₀) I D u 0 →
        (∀ᵐ t ∂(volume : Measure ℝ).restrict I, tail s (R / 2) x₀ u t ≤ ENNReal.ofReal T) →
        let S := Ioc (t₀ - (1 / 2) * (R / 4) ^ (2 * s)) t₀ ×ˢ ball x₀ (R / 8)
        ∃ v : SpaceTime d → ℝ, ContinuousOn v S ∧ u =ᵐ[volume.restrict S] v ∧
          (∀ z ∈ S, |v z| ≤ C * A) ∧
          ∀ z ∈ S, ∀ w ∈ S,
            |v z - v w| ≤ C * A *
              ((‖z.2 - w.2‖ / R) ^ α + (|z.1 - w.1| / R ^ (2 * s)) ^ (α / (2 * s))) := by
  have hTwoS : 0 < 2 * s := by positivity
  have hd : 0 < d := by exact_mod_cast hTwoS.trans hds
  have hgap : 2 * s * invExponent ∞ + (d : ℝ) * invExponent ∞ < 2 * s := by
    simpa only [invExponent_top, mul_zero, add_zero] using hTwoS
  obtain ⟨C₀, hC₀, hLocal⟩ := publicWeak_physical_L1_local_bound
    hd hs hs₁ hds ∞ ∞ 1 1 (by simp) (by simp) hgap lower upper hlower hupper
  obtain ⟨C₁, hC₁, hHigher⟩ := publicWeak_bounded_source_physical_holder_closedTop_exists
    (d := d) hs hs₁ hds hlower hupper hα hαmax
  let V := (volume : Measure (Space d)).real (ball 0 1)
  let B := (2 : ℝ) ^ d * V * C₀
  let C := C₁ * (C₀ + 1 + B) * (4 : ℝ) ^ α
  have hV : 0 ≤ V := ENNReal.toReal_nonneg
  have hC₀' : 0 < C₀ := zero_lt_one.trans_le hC₀
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro K₀ hK hTrans t₀ x₀ R hR u T hT I D A hu hTail S
  let J := backwardInterval s t₀ (R / 2)
  let U := ball x₀ (R / 2)
  let P := backwardInterval s t₀ (R / 4)
  let M := C₀ * A
  let N := T + B * A
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hAt : T ≤ A := by dsimp only [A]; exact le_add_of_nonneg_left (by positivity)
  have hM : 0 ≤ M := mul_nonneg hC₀'.le hA
  have hN : 0 ≤ N := by dsimp only [N]; positivity
  have h J₁ J₂ (hr : 0 ≤ J₁) (hle : J₁ ≤ J₂) :
      backwardInterval s t₀ J₁ ⊆ backwardInterval s t₀ J₂ :=
    Ioo_subset_Ioo_left (sub_le_sub_left (Real.rpow_le_rpow hr hle hTwoS.le) _)
  have hPI : P ⊆ I := h (R / 4) R (by positivity) (by linarith)
  have hPJ : P ⊆ J := h (R / 4) (R / 2) (by positivity) (by linarith)
  have hUD : U ⊆ D := ball_subset_ball (by linarith)
  have hzero : u =ᵐ[volume.restrict (I ×ˢ (D \ (univ : Set (Space d))))] 0 := by
    simp only [sdiff_univ, prod_empty, Measure.restrict_empty, ae_zero]
    exact Filter.eventually_bot
  have hzeroNorm : mixedLpNorm ∞ ∞ I D (0 : SpaceTime d → ℝ) = 0 := by
    simp [mixedLpNorm, show (fun _ : Space d => (0 : ℝ)) = 0 from rfl]
  have hLoc := hLocal univ isOpen_univ (fun _ => K₀) hK t₀ x₀ R hR u 0
    (by simpa only [univ_inter] using hu) hzero T hT
    (by rw [univ_inter]; exact hzeroNorm.trans_lt (by simp)) hTail
  have hLoc' : eLpNorm u ∞ (volume.restrict (J ×ˢ U)) ≤ ENNReal.ofReal M := by
    simpa only [centeredCylinder, univ_inter, J, U, D, I, A, M,
      show mixedLpNorm ∞ ∞ (backwardInterval s t₀ R) (ball x₀ R)
          (0 : SpaceTime d → ℝ) = 0 from hzeroNorm,
      hzeroNorm, ENNReal.toReal_zero, mul_zero, add_zero] using hLoc
  have hHeight : ∀ᵐ z ∂volume.restrict (J ×ˢ U), |u z| ≤ M := by
    have ht := ENNReal.toReal_mono ENNReal.ofReal_ne_top hLoc'
    rw [ENNReal.toReal_ofReal hM] at ht
    exact (ae_abs_le_eLpNorm_top_toReal _ u (hLoc'.trans_lt ENNReal.ofReal_lt_top)).mono
      fun _ hz => hz.trans ht
  have hTail' : ∀ᵐ t ∂(volume : Measure ℝ).restrict P,
      tail s (R / 4) x₀ u t ≤ ENNReal.ofReal N := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hPJ (ae_slices_of_ae_spacetime_restrict
      hHeight),
      ae_restrict_of_ae_restrict_of_subset hPI hTail] with t ht ho
    have hh := Variational.Applications.tail_le_parent_tail_add_local_height hd hs
      (show 0 < R / 4 by positivity) (show 0 < R / 2 by positivity)
      (show R / 4 ≤ R / 2 by linarith) x₀ u t M hM ht
    have hratio : R / 2 / (R / 4) = 2 := by field_simp [hR.ne']; ring
    rw [hratio] at hh
    refine hh.trans ((add_le_add ho le_rfl).trans ?_)
    rw [← ENNReal.ofReal_add hT (by positivity)]
    rw [show T + (2 : ℝ) ^ d * V * M = N by dsimp only [N, B, M]; ring]
  have hu' := IsWeakSolution.restrict s (fun _ => K₀) I P D U u 0 hu
    isOpen_Ioo hPI isOpen_ball hUD
  have hScale : 2 * (R / 4) = R / 2 := by ring
  have hCap : R / 4 / 2 = R / 8 := by ring
  obtain ⟨v, hv, hRep, hBound, hPair⟩ :=
    hHigher K₀ hK hTrans t₀ x₀ (R / 4) (by positivity) u 0 M N 0 hM hN le_rfl
      (by rw [hScale]; exact hu')
      (by
        rw [hScale]
        exact ae_restrict_of_ae_restrict_of_subset (prod_mono hPJ Subset.rfl) hHeight)
      hTail' (Eventually.of_forall fun _ => by simp)
  rw [hCap] at hv hRep hBound hPair
  have hData : M + N ≤ (C₀ + 1 + B) * A := by
    dsimp only [M, N]
    rw [add_mul, add_mul, one_mul]
    linarith only [hAt]
  have hFour : 1 ≤ (4 : ℝ) ^ α := Real.one_le_rpow (by norm_num) hα.le
  have hCost : C₁ * (M + N) * (4 : ℝ) ^ α ≤ C * A := by
    calc
      _ ≤ C₁ * ((C₀ + 1 + B) * A) * (4 : ℝ) ^ α :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hData hC₁.le) (by positivity)
      _ = _ := by dsimp only [C]; ring
  refine ⟨v, hv, hRep, ?_, ?_⟩
  · intro z hz
    have hb := hBound z hz
    simp only [mul_zero, add_zero] at hb
    exact hb.trans ((le_mul_of_one_le_right (by positivity) hFour).trans hCost)
  · intro z hz w hw
    let p := (‖z.2 - w.2‖ / R) ^ α
    let q := (|z.1 - w.1| / R ^ (2 * s)) ^ (α / (2 * s))
    have hp : (‖z.2 - w.2‖ / (R / 4)) ^ α = (4 : ℝ) ^ α * p := by
      rw [show ‖z.2 - w.2‖ / (R / 4) = 4 * (‖z.2 - w.2‖ / R) by ring,
        Real.mul_rpow (by norm_num) (by positivity)]
    have hq : (|z.1 - w.1| / (R / 4) ^ (2 * s)) ^ (α / (2 * s)) =
        (4 : ℝ) ^ α * q := by
      rw [Real.div_rpow hR.le (by norm_num : (0 : ℝ) ≤ 4),
        show |z.1 - w.1| / (R ^ (2 * s) / (4 : ℝ) ^ (2 * s)) =
            (4 : ℝ) ^ (2 * s) * (|z.1 - w.1| / R ^ (2 * s)) by
          rw [div_div_eq_mul_div, mul_div_assoc]; ring,
        Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4),
        show 2 * s * (α / (2 * s)) = α by field_simp [hTwoS.ne']]
    have hb := hPair z hz w hw
    rw [hp, hq] at hb
    simp only [mul_zero, add_zero, ← mul_add, ← mul_assoc] at hb
    exact hb.trans (mul_le_mul_of_nonneg_right hCost (by dsimp only [p, q]; positivity))

end MathLeanDirichletHeatKernelBounds.Internal.Interior
