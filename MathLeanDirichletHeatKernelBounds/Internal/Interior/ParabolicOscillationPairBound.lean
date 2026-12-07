/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Interface.Definitions
public import MathLeanDirichletHeatKernelBounds.Internal.Interior.AEOpenRangeSelection
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Conditional geometric conversion of uniform local AE oscillation into a
parabolic pair estimate. This module supplies no PDE regularity premise. -/

public section

namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open MeasureTheory Metric Set Filter

/-- A common open backward interval, with its top still in the quarter interval.
The positive slack puts both points strictly below the top. -/
private theorem exists_common_backward_interval
    {a b L : ℝ} (ha : a ∈ Ioo (-(1 / 4 : ℝ)) 0)
    (hb : b ∈ Ioo (-(1 / 4 : ℝ)) 0) (hab : |a - b| < L) :
    ∃ T ∈ Ioo (-(1 / 4 : ℝ)) 0,
      T - L < a ∧ a < T ∧ T - L < b ∧ b < T := by
  let top := max a b
  let bottom := min a b
  have htopneg : top < 0 := max_lt ha.2 hb.2
  have htopa : a ≤ top := le_max_left _ _
  have htopb : b ≤ top := le_max_right _ _
  have hbota : bottom ≤ a := min_le_left _ _
  have hbotb : bottom ≤ b := min_le_right _ _
  have hwidth : top - bottom = |a - b| := by
    dsimp only [top, bottom]
    rcases le_total a b with h | h
    · rw [max_eq_right h, min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
      ring
    · rw [max_eq_left h, min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
  let e := min ((-top) / 2) ((L - (top - bottom)) / 2)
  have he : 0 < e := lt_min (by linarith only [htopneg])
    (by linarith only [hab, hwidth])
  have he1 : e ≤ (-top) / 2 := min_le_left _ _
  have he2 : e ≤ (L - (top - bottom)) / 2 := min_le_right _ _
  refine ⟨top + e, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · linarith only [ha.1, htopa, he]
  · linarith only [htopneg, he1]
  · linarith only [he2, hab, hwidth, hbota]
  · linarith only [htopa, he]
  · linarith only [he2, hab, hwidth, hbotb]
  · linarith only [htopb, he]

/-- Uniform local AE interval bounds give a double-AE parabolic pair bound.
The constant is fixed before the amplitude and function. No measurability or
continuity of the function, or chosen good-set premise, is required. -/
theorem uniform_local_ae_oscillation_parabolic_pair_bound
    {d : ℕ} {s beta C r0 : ℝ}
    (hs : 0 < s) (hbeta : 0 < beta) (hC : 0 ≤ C) (hr0 : 0 < r0) :
    ∃ K : ℝ, K = (C + 2) * (2 / r0) ^ beta ∧ 0 < K ∧
      ∀ (M : ℝ), 0 ≤ M → ∀ u : SpaceTime d → ℝ,
      (∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict
        (Ioo (-1) 0 ×ˢ ball (0 : Space d) 1), |u z| ≤ M) →
      (∀ t0 ∈ Ioo (-(1 / 4 : ℝ)) 0,
        ∀ x0 ∈ ball (0 : Space d) (1 / 4),
        ∀ r : ℝ, 0 < r → r ≤ r0 → ∃ ell : ℝ,
          ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict
            (Ioo (t0 - r ^ (2 * s)) t0 ×ˢ ball x0 r),
            ell ≤ u z ∧ u z ≤ ell + C * (r / r0) ^ beta * M) →
      ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict
        (Ioo (-(1 / 4 : ℝ)) 0 ×ˢ ball (0 : Space d) (1 / 4)),
      ∀ᵐ w ∂(volume : Measure (SpaceTime d)).restrict
        (Ioo (-(1 / 4 : ℝ)) 0 ×ˢ ball (0 : Space d) (1 / 4)),
        |u z - u w| ≤ K *
          (‖z.2 - w.2‖ ^ beta + |z.1 - w.1| ^ (beta / (2 * s))) * M := by
  let A : ℝ := (2 / r0) ^ beta
  have hA : 0 < A := Real.rpow_pos_of_pos (div_pos (by norm_num) hr0) _
  refine ⟨(C + 2) * A, rfl, mul_pos (by linarith only [hC]) hA, ?_⟩
  intro M hM u hbound hosc
  let D : Set (SpaceTime d) :=
    Ioo (-(1 / 4 : ℝ)) 0 ×ˢ ball (0 : Space d) (1 / 4)
  let P : Set (SpaceTime d) := Ioo (-1) 0 ×ˢ ball (0 : Space d) 1
  have hDopen : IsOpen D := isOpen_Ioo.prod isOpen_ball
  have hPopen : IsOpen P := isOpen_Ioo.prod isOpen_ball
  have hDP : D ⊆ P := by
    intro z hz
    exact ⟨⟨by linarith only [hz.1.1], hz.1.2⟩,
      ball_subset_ball (by norm_num : (1 / 4 : ℝ) ≤ 1) hz.2⟩
  obtain ⟨G, hG, hselect⟩ :=
    exists_ae_set_forall_open_interval_bounds (volume : Measure (SpaceTime d)) u
  have hparent : ∀ z ∈ D, z ∈ G → -M ≤ u z ∧ u z ≤ M := by
    intro z hz hzG
    exact hselect P hPopen (-M) M
      (hbound.mono fun _ hx => abs_le.mp hx) z (hDP hz) hzG
  have hgood : ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict D, z ∈ D ∧ z ∈ G :=
    (ae_restrict_mem hDopen.measurableSet).and (ae_restrict_of_ae hG)
  have hpair : ∀ z ∈ D, z ∈ G → ∀ w ∈ D, w ∈ G →
      |u z - u w| ≤ (C + 2) * A *
        (‖z.2 - w.2‖ ^ beta + |z.1 - w.1| ^ (beta / (2 * s))) * M := by
    intro z hz hzG w hw hwG
    let dx : ℝ := ‖z.2 - w.2‖
    let dt : ℝ := |z.1 - w.1|
    let tau : ℝ := dt ^ (1 / (2 * s))
    let rho : ℝ := max dx tau
    have hs2 : 0 < 2 * s := mul_pos (by norm_num) hs
    have hdx : 0 ≤ dx := norm_nonneg _
    have hdt : 0 ≤ dt := abs_nonneg _
    have htau : 0 ≤ tau := Real.rpow_nonneg hdt _
    have hrho : 0 ≤ rho := hdx.trans (le_max_left _ _)
    have hdxrho : dx ≤ rho := le_max_left _ _
    have htaurho : tau ≤ rho := le_max_right _ _
    have htaupow : tau ^ (2 * s) = dt := by
      dsimp only [tau]
      rw [one_div, Real.rpow_inv_rpow hdt (ne_of_gt hs2)]
    have hdtpow : dt ≤ rho ^ (2 * s) := by
      rw [← htaupow]
      exact Real.rpow_le_rpow htau htaurho hs2.le
    have htauBeta : tau ^ beta = dt ^ (beta / (2 * s)) := by
      dsimp only [tau]
      rw [← Real.rpow_mul hdt]
      congr 1
      ring
    have hrhopow : rho ^ beta ≤ dx ^ beta + dt ^ (beta / (2 * s)) := by
      rcases le_total dx tau with h | h
      · rw [show rho = tau from max_eq_right h, htauBeta]
        exact le_add_of_nonneg_left (Real.rpow_nonneg hdx _)
      · rw [show rho = dx from max_eq_left h]
        exact le_add_of_nonneg_right (Real.rpow_nonneg hdt _)
    have hfactor : (2 * rho / r0) ^ beta = A * rho ^ beta := by
      rw [show 2 * rho / r0 = (2 / r0) * rho by ring,
        Real.mul_rpow (div_nonneg (by norm_num) hr0.le) hrho]
    have hcoeff : 0 ≤ (C + 2) * A := mul_nonneg (by linarith only [hC]) hA.le
    have hfinal : (C + 2) * A * rho ^ beta * M ≤
        (C + 2) * A * (dx ^ beta + dt ^ (beta / (2 * s))) * M :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrhopow hcoeff) hM
    by_cases hzero : rho = 0
    · have hdxzero : dx = 0 := le_antisymm (hzero ▸ hdxrho) hdx
      have hdtzero : dt = 0 := by
        rw [hzero, Real.zero_rpow (ne_of_gt hs2)] at hdtpow
        exact le_antisymm hdtpow hdt
      have hzweq : z = w := by
        apply Prod.ext
        · exact sub_eq_zero.mp (abs_eq_zero.mp hdtzero)
        · exact sub_eq_zero.mp (norm_eq_zero.mp hdxzero)
      rw [hzweq, sub_self, abs_zero]
      exact mul_nonneg (mul_nonneg hcoeff
        (add_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
          (Real.rpow_nonneg (abs_nonneg _) _))) hM
    have hrhopos : 0 < rho := lt_of_le_of_ne hrho (Ne.symm hzero)
    apply le_trans (b := (C + 2) * A * rho ^ beta * M) ?_ hfinal
    by_cases hclose : rho ≤ r0 / 2
    · have hr : 0 < 2 * rho := mul_pos (by norm_num) hrhopos
      have hrcap : 2 * rho ≤ r0 := by linarith only [hclose]
      have htime : |z.1 - w.1| < (2 * rho) ^ (2 * s) :=
        hdtpow.trans_lt (Real.rpow_lt_rpow hrho
          (by linarith only [hrhopos]) hs2)
      obtain ⟨T, hT, hzt, htz, hwt, htw⟩ :=
        exists_common_backward_interval hz.1 hw.1 htime
      obtain ⟨ell, hell⟩ := hosc T hT z.2 hz.2 (2 * rho) hr hrcap
      let Q : Set (SpaceTime d) :=
        Ioo (T - (2 * rho) ^ (2 * s)) T ×ˢ ball z.2 (2 * rho)
      have hQopen : IsOpen Q := isOpen_Ioo.prod isOpen_ball
      have hzQ : z ∈ Q := ⟨⟨hzt, htz⟩, mem_ball_self hr⟩
      have hwQ : w ∈ Q := by
        refine ⟨⟨hwt, htw⟩, ?_⟩
        rw [mem_ball, dist_eq_norm, norm_sub_rev]
        exact hdxrho.trans_lt (by linarith only [hrhopos])
      have hzrange := hselect Q hQopen ell
        (ell + C * (2 * rho / r0) ^ beta * M) hell z hzQ hzG
      have hwrange := hselect Q hQopen ell
        (ell + C * (2 * rho / r0) ^ beta * M) hell w hwQ hwG
      have hdiff : |u z - u w| ≤ C * (2 * rho / r0) ^ beta * M := by
        apply abs_le.mpr
        constructor <;> linarith only [hzrange.1, hzrange.2, hwrange.1, hwrange.2]
      rw [hfactor] at hdiff
      calc
        |u z - u w| ≤ C * (A * rho ^ beta) * M := hdiff
        _ ≤ (C + 2) * A * rho ^ beta * M := by
          have hnonneg : 0 ≤ A * rho ^ beta * M :=
            mul_nonneg (mul_nonneg hA.le (Real.rpow_nonneg hrho _)) hM
          nlinarith only [hnonneg]
    · have hfar : r0 / 2 ≤ rho := (lt_of_not_ge hclose).le
      have hone : 1 ≤ 2 * rho / r0 :=
        (le_div_iff₀ hr0).mpr (by linarith only [hfar])
      have honepow : 1 ≤ A * rho ^ beta := by
        have hh := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 1) hone hbeta.le
        rw [Real.one_rpow, hfactor] at hh
        exact hh
      have hzrange := hparent z hz hzG
      have hwrange := hparent w hw hwG
      have hdiff : |u z - u w| ≤ 2 * M := by
        apply abs_le.mpr
        constructor <;> linarith only [hzrange.1, hzrange.2, hwrange.1, hwrange.2]
      have htwoCoefficient : 2 ≤ 2 * (A * rho ^ beta) := by
        linarith only [honepow]
      have htwo : 2 * M ≤ 2 * (A * rho ^ beta) * M :=
        mul_le_mul_of_nonneg_right htwoCoefficient hM
      calc
        |u z - u w| ≤ 2 * M := hdiff
        _ ≤ 2 * (A * rho ^ beta) * M := htwo
        _ ≤ (C + 2) * A * rho ^ beta * M := by
          have hnonneg : 0 ≤ C * (A * rho ^ beta * M) :=
            mul_nonneg hC (mul_nonneg (mul_nonneg hA.le
              (Real.rpow_nonneg hrho _)) hM)
          nlinarith only [hnonneg]
  filter_upwards [hgood] with z hz
  filter_upwards [hgood] with w hw
  exact hpair z hz.1 hz.2 w hw.1 hw.2

end MathLeanDirichletHeatKernelBounds.Internal.Interior
