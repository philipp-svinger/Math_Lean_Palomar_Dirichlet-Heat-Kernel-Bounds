/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Restoring the radius in the cited half-line weighted-tail bound. -/

@[expose] public section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open MeasureTheory Filter Set
open scoped ENNReal

/-- On the half-line, the weighted mass of the rescaled profile is bounded
by the local average and the radius-weighted far integral in scalar
Lebesgue coordinates. -/
theorem halfline_scaled_weighted_mass_le_average_add_tail
    (s R : ℝ) (hs : 0 < s) (hR : 0 < R) (u : ℝ → ℝ)
    (hZero : ∀ᵐ x ∂volume, x ≤ 0 → u x = 0) :
    (∫⁻ t : ℝ, ENNReal.ofReal (|u (R * t)| / (1 + |t|) ^ (1 + 2 * s))) ≤
      ENNReal.ofReal (R⁻¹) * (∫⁻ x in Ioo 0 R, ENNReal.ofReal |u x|) +
        ENNReal.ofReal (R ^ (2 * s)) *
          (∫⁻ x in Ici R, ENNReal.ofReal (|u x| / |x| ^ (1 + 2 * s))) := by
  let q := 1 + 2 * s
  let F (x : ℝ) := ENNReal.ofReal (|u x| / (1 + |x / R|) ^ q)
  let G (x : ℝ) := ENNReal.ofReal (|u x| / |x| ^ q)
  let e := MeasurableEquiv.mulLeft₀ R hR.ne'
  let c := ENNReal.ofReal R⁻¹
  have hq : 0 ≤ q := by dsimp only [q]; linarith
  have hScale :
      (∫⁻ t : ℝ, ENNReal.ofReal (|u (R * t)| / (1 + |t|) ^ q)) =
        c * ∫⁻ x, F x := by
    have hMap : Measure.map e (volume : Measure ℝ) = c • volume := by
      change Measure.map (fun t : ℝ => R * t) volume = c • volume
      simpa only [c, abs_of_pos (inv_pos.mpr hR)] using Real.map_volume_mul_left hR.ne'
    calc
      _ = ∫⁻ t : ℝ, F (e t) := by
        apply lintegral_congr
        intro t
        change ENNReal.ofReal (|u (R * t)| / (1 + |t|) ^ q) =
          ENNReal.ofReal (|u (R * t)| / (1 + |(R * t) / R|) ^ q)
        rw [mul_comm R t, mul_div_cancel_right₀ t hR.ne']
      _ = ∫⁻ x, F x ∂Measure.map e volume := (lintegral_map_equiv F e).symm
      _ = _ := by rw [hMap, lintegral_smul_measure]; rfl
  have hHalf : (∫⁻ x, F x) = ∫⁻ x in Ioi (0 : ℝ), F x := by
    have hZ : (∫⁻ x in (Ioi (0 : ℝ))ᶜ, F x) = 0 := by
      calc
        _ = ∫⁻ x : ℝ in (Ioi (0 : ℝ))ᶜ, (0 : ℝ≥0∞) := by
          apply lintegral_congr_ae
          filter_upwards [ae_restrict_of_ae hZero, ae_restrict_mem measurableSet_Ioi.compl]
            with x hx hx'
          simp only [mem_compl_iff, mem_Ioi, not_lt] at hx'
          simp only [F, hx hx', abs_zero, zero_div, ENNReal.ofReal_zero]
        _ = 0 := lintegral_zero
    rw [← lintegral_add_compl F measurableSet_Ioi, hZ, add_zero]
  have hSplit : (∫⁻ x in Ioi (0 : ℝ), F x) =
      (∫⁻ x in Ioo 0 R, F x) + ∫⁻ x in Ici R, F x := by
    have hNear : Ioi (0 : ℝ) ∩ Iio R = Ioo 0 R := by
      ext x
      simp only [mem_inter_iff, mem_Ioi, mem_Iio, mem_Ioo]
    have hFar : Ioi (0 : ℝ) \ Iio R = Ici R := by
      ext x
      simp only [Set.mem_sdiff, mem_Ioi, mem_Iio, not_lt, mem_Ici]
      exact ⟨And.right, fun h => ⟨hR.trans_le h, h⟩⟩
    have h := lintegral_inter_add_sdiff (μ := volume) F (Ioi (0 : ℝ))
      (measurableSet_Iio (a := R))
    rw [hNear, hFar] at h
    exact h.symm
  have hLocal : (∫⁻ x in Ioo 0 R, F x) ≤ ∫⁻ x in Ioo 0 R, ENNReal.ofReal |u x| := by
    apply lintegral_mono
    intro x
    apply ENNReal.ofReal_le_ofReal
    exact div_le_self (abs_nonneg _) (Real.one_le_rpow (by linarith [abs_nonneg (x / R)]) hq)
  have hOutside : (∫⁻ x in Ici R, F x) ≤ ENNReal.ofReal (R ^ q) * ∫⁻ x in Ici R, G x := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Ici] with x hx
    have hxR : R ≤ x := hx
    have hx0 : 0 < x := hR.trans_le hxR
    have hBase : 0 < |x / R| := abs_pos.mpr (div_pos hx0 hR).ne'
    have hPower : |x / R| ^ q ≤ (1 + |x / R|) ^ q :=
      Real.rpow_le_rpow (abs_nonneg _) (by linarith) hq
    have hBound : |u x| / (1 + |x / R|) ^ q ≤ |u x| / |x / R| ^ q :=
      div_le_div_of_nonneg_left (abs_nonneg _) (Real.rpow_pos_of_pos hBase _) hPower
    have hRearrange : |u x| / |x / R| ^ q = R ^ q * (|u x| / |x| ^ q) := by
      rw [abs_div, abs_of_pos hR, Real.div_rpow (abs_nonneg _) hR.le, div_div_eq_mul_div,
        mul_comm |u x|, mul_div_assoc]
    rw [hRearrange] at hBound
    rw [show ENNReal.ofReal (R ^ q) * G x =
      ENNReal.ofReal (R ^ q * (|u x| / |x| ^ q)) by
        rw [ENNReal.ofReal_mul (Real.rpow_nonneg hR.le _)]]
    exact ENNReal.ofReal_le_ofReal hBound
  have hCoeff : c * ENNReal.ofReal (R ^ q) = ENNReal.ofReal (R ^ (2 * s)) := by
    dsimp only [c]
    rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hR.le)]
    congr 1
    rw [show q = 1 + 2 * s from rfl, Real.rpow_add hR, Real.rpow_one, ← mul_assoc,
      inv_mul_cancel₀ hR.ne', one_mul]
  rw [hScale, hHalf, hSplit, mul_add]
  calc
    _ ≤ c * (∫⁻ x in Ioo 0 R, ENNReal.ofReal |u x|) +
        c * (ENNReal.ofReal (R ^ q) * ∫⁻ x in Ici R, G x) :=
      add_le_add (mul_le_mul_of_nonneg_left hLocal (zero_le : 0 ≤ c))
        (mul_le_mul_of_nonneg_left hOutside (zero_le : 0 ≤ c))
    _ = _ := by rw [← mul_assoc, hCoeff]


end MathLeanDirichletHeatKernelBounds.Internal.Elliptic
