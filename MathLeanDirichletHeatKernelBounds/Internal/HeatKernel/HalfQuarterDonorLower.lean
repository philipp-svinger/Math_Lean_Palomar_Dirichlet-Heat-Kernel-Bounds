/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Interface.Definitions
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.MeasureBasics
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.RadialIntegrals
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! A lower bound for the contribution of a separated near-diagonal donor during the
half-to-three-quarters time interval. -/

public section
namespace MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

open MeasureTheory Metric Set
open scoped ENNReal

/-- A near-diagonal lower bound on a donor ball throughout the half-to-three-quarter
time strip contributes the order of the stable kernel to the actual exterior integral. -/
theorem half_quarter_exterior_integral_ge_of_donor {d : ℕ} (hd : 0 < d)
    {s L ℓ η c e : ℝ} (hs : 0 < s) (hL : 0 < L) (hℓ : 0 < ℓ)
    (hη : 0 < η) (hc : 0 ≤ c) (he : 0 < e)
    (x y : Space d) (w : SpaceTime d → ℝ)
    (hsep : η * ℓ + e ≤ dist x y)
    (hnonneg : ∀ t ∈ Ioo (L / 2) (3 * L / 4), ∀ z, 0 ≤ w (t, z))
    (hdonor : ∀ t ∈ Ioo (L / 2) (3 * L / 4), ∀ z ∈ ball x (η * ℓ), c / ℓ ^ d ≤ w (t, z))
    (hInt : IntegrableOn (fun z : SpaceTime d => w z / ‖z.2 - y‖ ^ ((d : ℝ) + 2 * s))
      (Ioo (L / 2) (3 * L / 4) ×ˢ (ball y e)ᶜ)) :
    (c * η ^ d * (volume : Measure (Space d)).real (ball 0 1) /
      (4 * (2 : ℝ) ^ ((d : ℝ) + 2 * s))) * L / dist x y ^ ((d : ℝ) + 2 * s) ≤
      ∫ z : SpaceTime d in Ioo (L / 2) (3 * L / 4) ×ˢ (ball y e)ᶜ,
        w z / ‖z.2 - y‖ ^ ((d : ℝ) + 2 * s) := by
  let q := (d : ℝ) + 2 * s
  let J := Ioo (L / 2) (3 * L / 4)
  let B := ball x (η * ℓ)
  let A := J ×ˢ B
  let T := J ×ˢ (ball y e)ᶜ
  let F (z : SpaceTime d) := w z / ‖z.2 - y‖ ^ q
  let V := (volume : Measure (Space d)).real (ball 0 1)
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hsmall : η * ℓ ≤ dist x y := (le_add_of_nonneg_right he.le).trans hsep
  have hδ : 0 < dist x y := (mul_pos hη hℓ).trans_le hsmall
  have hgeom (z : Space d) (hz : z ∈ B) : e ≤ ‖z - y‖ ∧ ‖z - y‖ ≤ 2 * dist x y := by
    have hzx : dist z x < η * ℓ := mem_ball.mp hz
    have h₁ := dist_triangle x z y
    rw [dist_comm x z] at h₁
    have h₂ := dist_triangle z x y
    rw [← dist_eq_norm]
    exact ⟨by linarith only [hsep, hzx, h₁], by linarith only [hsmall, hzx, h₂]⟩
  have hsub : A ⊆ T := by
    intro z hz
    refine ⟨hz.1, ?_⟩
    change ¬ dist z.2 y < e
    rw [dist_eq_norm]
    exact not_lt_of_ge (hgeom z.2 hz.2).1
  let m := c / ℓ ^ d / (2 * dist x y) ^ q
  have hlow (z : SpaceTime d) (hz : z ∈ A) : m ≤ F z := by
    obtain ⟨hlo, hhi⟩ := hgeom z.2 hz.2
    have hden := Real.rpow_pos_of_pos (he.trans_le hlo) q
    exact (div_le_div_of_nonneg_left (div_nonneg hc (pow_nonneg hℓ.le _)) hden
      (Real.rpow_le_rpow (norm_nonneg _) hhi hq)).trans
      (div_le_div_of_nonneg_right (hdonor z.1 hz.1 z.2 hz.2) hden.le)
  have hAmeas : MeasurableSet A := measurableSet_Ioo.prod measurableSet_ball
  have hAfin : (volume : Measure (SpaceTime d)) A ≠ ⊤ := by
    change volume (Ioo (L / 2) (3 * L / 4) ×ˢ ball x (η * ℓ)) ≠ ⊤
    rw [spacetime_volume_eq_prod, Measure.prod_prod, Real.volume_Ioo]
    exact (ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_ball_lt_top).ne
  have hvol : (volume : Measure (SpaceTime d)).real A = L / 4 * ((η * ℓ) ^ d * V) := by
    change ((volume : Measure (SpaceTime d)) (Ioo (L / 2) (3 * L / 4) ×ˢ B)).toReal = _
    rw [spacetime_volume_eq_prod, Measure.prod_prod, ENNReal.toReal_mul, Real.volume_Ioo,
      show 3 * L / 4 - L / 2 = L / 4 by ring, ENNReal.toReal_ofReal (by positivity)]
    exact congrArg (L / 4 * ·) (ball_volume_real_eq_radius_pow hd x (mul_pos hη hℓ))
  have hnon : 0 ≤ᵐ[volume.restrict T] F :=
    ae_restrict_of_forall_mem (measurableSet_Ioo.prod measurableSet_ball.compl)
      (fun z hz => div_nonneg (hnonneg z.1 hz.1 z.2) (Real.rpow_nonneg (norm_nonneg _) _))
  have hrect := setIntegral_ge_of_const_le_real hAmeas hAfin hlow (hInt.mono_set hsub)
  have hfinal := hrect.trans (setIntegral_mono_set hInt hnon (Filter.Eventually.of_forall hsub))
  rw [hvol] at hfinal
  calc
    _ = m * (L / 4 * ((η * ℓ) ^ d * V)) := by
      dsimp only [m, q, V]
      rw [Real.mul_rpow (by norm_num : 0 ≤ (2 : ℝ)) hδ.le, mul_pow]
      field_simp [(pow_pos hℓ d).ne', (Real.rpow_pos_of_pos hδ ((d : ℝ) + 2 * s)).ne',
        (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) ((d : ℝ) + 2 * s)).ne']
    _ ≤ _ := hfinal

end MathLeanDirichletHeatKernelBounds.Internal.HeatKernel
