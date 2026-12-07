/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Interface.Definitions
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Moving the center of the positive exterior integral in the reflected Harnack estimate. -/

public section
namespace MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

open MeasureTheory Metric Set
open scoped ENNReal

/-- An exterior strip at one center controls the common, more distant exterior at a
nearby center. The constant depends only on the exponent of the kernel weight. -/
theorem positive_exterior_strip_integral_le_of_center_dist {d : ℕ}
    {m e r : ℝ} (hm : 0 ≤ m) (hr : 0 < r)
    (y z : Space d) (hroom : r + dist y z ≤ e)
    (J : Set ℝ) (hJ : MeasurableSet J) (w : SpaceTime d → ℝ)
    (hw : ∀ t ∈ J, ∀ x, 0 ≤ w (t, x))
    (hin : IntegrableOn (fun p : SpaceTime d => w p / ‖p.2 - z‖ ^ m)
      (J ×ˢ (ball z r)ᶜ)) :
    IntegrableOn (fun p : SpaceTime d => w p / ‖p.2 - y‖ ^ m) (J ×ˢ (ball y e)ᶜ) ∧
      (∫ p : SpaceTime d in J ×ˢ (ball y e)ᶜ, w p / ‖p.2 - y‖ ^ m) ≤
        (2 : ℝ) ^ m * ∫ p : SpaceTime d in J ×ˢ (ball z r)ᶜ, w p / ‖p.2 - z‖ ^ m := by
  have hshift : dist y z ≤ e := by linarith
  let A := J ×ˢ (ball y e)ᶜ
  let B := J ×ˢ (ball z r)ᶜ
  let f (p : SpaceTime d) := w p / ‖p.2 - y‖ ^ m
  let g (p : SpaceTime d) := w p / ‖p.2 - z‖ ^ m
  have hA : MeasurableSet A := hJ.prod measurableSet_ball.compl
  have hB : MeasurableSet B := hJ.prod measurableSet_ball.compl
  have hgeom (p : SpaceTime d) (hp : p ∈ A) :
      r ≤ ‖p.2 - z‖ ∧ 0 < ‖p.2 - y‖ ∧ ‖p.2 - z‖ ≤ 2 * ‖p.2 - y‖ := by
    have he : e ≤ dist p.2 y := le_of_not_gt hp.2
    have h1 := dist_triangle p.2 z y
    have h2 := dist_triangle p.2 y z
    rw [dist_comm z y] at h1
    rw [← dist_eq_norm, ← dist_eq_norm]
    exact ⟨by linarith, by linarith [dist_nonneg (x := y) (y := z)], by linarith⟩
  have hsub : A ⊆ B := by
    intro p hp
    refine ⟨hp.1, ?_⟩
    change ¬ dist p.2 z < r
    rw [dist_eq_norm]
    exact not_lt_of_ge (hgeom p hp).1
  have hg : IntegrableOn g A := hin.mono_set hsub
  have hk : 0 ≤ (2 : ℝ) ^ m := Real.rpow_nonneg (by norm_num) _
  have hgz (p : SpaceTime d) (hp : p ∈ B) : 0 ≤ g p :=
    div_nonneg (hw _ hp.1 _) (Real.rpow_nonneg (norm_nonneg _) _)
  have hle (p : SpaceTime d) (hp : p ∈ A) : f p ≤ (2 : ℝ) ^ m * g p := by
    obtain ⟨hrz, hdy, hdist⟩ := hgeom p hp
    have hz := Real.rpow_pos_of_pos (hr.trans_le hrz) m
    have hy := Real.rpow_pos_of_pos hdy m
    have hpow := Real.rpow_le_rpow (norm_nonneg _) hdist hm
    rw [Real.mul_rpow (by norm_num : 0 ≤ (2 : ℝ)) hdy.le] at hpow
    apply (div_le_iff₀ hy).mpr
    calc
      w p = g p * ‖p.2 - z‖ ^ m := (div_mul_cancel₀ _ hz.ne').symm
      _ ≤ g p * ((2 : ℝ) ^ m * ‖p.2 - y‖ ^ m) :=
        mul_le_mul_of_nonneg_left hpow (hgz p (hsub hp))
      _ = _ := by ring
  let ratio (p : SpaceTime d) := ‖p.2 - z‖ ^ m / ‖p.2 - y‖ ^ m
  have hratio : Measurable ratio := by dsimp [ratio]; fun_prop
  have hfg : f =ᵐ[volume.restrict A] (fun p => g p * ratio p) := by
    filter_upwards [ae_restrict_mem hA] with p hp
    have hne := (Real.rpow_pos_of_pos (hr.trans_le (hgeom p hp).1) m).ne'
    dsimp only [f, g, ratio]
    field_simp [hne]
  have hmeas : AEStronglyMeasurable f (volume.restrict A) :=
    (hg.aestronglyMeasurable.mul hratio.aestronglyMeasurable).congr hfg.symm
  have hmaj : IntegrableOn (fun p => (2 : ℝ) ^ m * g p) A := hg.const_mul _
  have hf : IntegrableOn f A := by
    apply hmaj.mono' hmeas
    filter_upwards [ae_restrict_mem hA] with p hp
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (hw _ hp.1 _) (Real.rpow_nonneg (norm_nonneg
      _) _))]
    exact hle p hp
  refine ⟨hf, ?_⟩
  calc
    ∫ p in A, f p ≤ ∫ p in A, (2 : ℝ) ^ m * g p := setIntegral_mono_on hf hmaj hA hle
    _ = (2 : ℝ) ^ m * ∫ p in A, g p := integral_const_mul _ _
    _ ≤ (2 : ℝ) ^ m * ∫ p in B, g p := mul_le_mul_of_nonneg_left
      (setIntegral_mono_set hin (ae_restrict_of_forall_mem hB hgz) (Filter.Eventually.of_forall
        hsub)) hk

end MathLeanDirichletHeatKernelBounds.Internal.HeatKernel
