/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.RisingCutoff
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! A parabolic time cutoff for arbitrary nested radii. This is a cutoff
ingredient for the two-radius energy argument; it does not prove that energy
inequality or its absorption and iteration steps. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open Set
open scoped Topology ContDiff

private theorem nestedTimeCutoff_power_gap {s R rho sigma : ℝ}
    (hs : 0 < s) (hs' : s < 1) (hR : 0 < R)
    (hrho : R / 2 ≤ rho) (hrs : rho < sigma) (hsigma : sigma ≤ R) :
    s * R ^ (2 * s - 1) * (sigma - rho) ≤
      sigma ^ (2 * s) - rho ^ (2 * s) := by
  have hRhalf : 0 < R / 2 := by positivity
  have hrho_pos : 0 < rho := lt_of_lt_of_le hRhalf hrho
  have hα : 0 < 2 * s := mul_pos (by norm_num) hs
  have he : 2 * s - 1 ≤ 1 := by linarith
  have hdelta : 0 < sigma - rho := sub_pos.mpr hrs
  have hfc : ContinuousOn (fun y : ℝ => y ^ (2 * s)) (Icc rho sigma) :=
    (Real.continuous_rpow_const hα.le).continuousOn
  have hff' : ∀ y ∈ Ioo rho sigma,
      HasDerivAt (fun y : ℝ => y ^ (2 * s))
        ((2 * s) * y ^ (2 * s - 1)) y := by
    intro y hy
    exact Real.hasDerivAt_rpow_const
      (Or.inl (ne_of_gt (lt_trans hrho_pos hy.1)))
  obtain ⟨x, hx, hmvt⟩ :=
    exists_hasDerivAt_eq_slope
      (fun y : ℝ => y ^ (2 * s))
      (fun y : ℝ => (2 * s) * y ^ (2 * s - 1))
      hrs hfc hff'
  have hxpos : 0 < x := lt_trans hrho_pos hx.1
  have hxratio_lower : (1 / 2 : ℝ) ≤ x / R := by
    rw [le_div_iff₀ hR]
    nlinarith only [hx.1, hrho]
  have hxleR : x ≤ R := le_trans hx.2.le hsigma
  have hxratio_upper : x / R ≤ 1 := (div_le_one hR).2 hxleR
  have hxratio_rpow := Real.self_le_rpow_of_le_one
    (le_trans (by norm_num : (0 : ℝ) ≤ 1 / 2) hxratio_lower)
    hxratio_upper he
  have hxratio_rpow_lower : (1 / 2 : ℝ) ≤ (x / R) ^ (2 * s - 1) :=
    hxratio_lower.trans hxratio_rpow
  have hfactor : R * (x / R) = x := by
    rw [mul_comm]
    exact div_mul_cancel₀ x hR.ne'
  have hxpow : x ^ (2 * s - 1) =
      R ^ (2 * s - 1) * (x / R) ^ (2 * s - 1) := by
    calc
      x ^ (2 * s - 1) = (R * (x / R)) ^ (2 * s - 1) :=
        congrArg (fun y : ℝ => y ^ (2 * s - 1)) hfactor.symm
      _ = R ^ (2 * s - 1) * (x / R) ^ (2 * s - 1) :=
        Real.mul_rpow hR.le (div_nonneg hxpos.le hR.le)
  have hRpow : 0 < R ^ (2 * s - 1) := Real.rpow_pos_of_pos hR _
  have hxpow_lower : (1 / 2 : ℝ) * R ^ (2 * s - 1) ≤
      x ^ (2 * s - 1) := by
    calc
      (1 / 2 : ℝ) * R ^ (2 * s - 1) =
          R ^ (2 * s - 1) * (1 / 2 : ℝ) := by ring
      _ ≤ R ^ (2 * s - 1) * (x / R) ^ (2 * s - 1) :=
        mul_le_mul_of_nonneg_left hxratio_rpow_lower hRpow.le
      _ = x ^ (2 * s - 1) := hxpow.symm
  have hderiv_lower : s * R ^ (2 * s - 1) ≤
      (2 * s) * x ^ (2 * s - 1) := by
    calc
      s * R ^ (2 * s - 1) =
          (2 * s) * ((1 / 2 : ℝ) * R ^ (2 * s - 1)) := by ring
      _ ≤ (2 * s) * x ^ (2 * s - 1) :=
        mul_le_mul_of_nonneg_left hxpow_lower (le_of_lt hα)
  have hquot : s * R ^ (2 * s - 1) ≤
      (sigma ^ (2 * s) - rho ^ (2 * s)) / (sigma - rho) :=
    hderiv_lower.trans hmvt.le
  exact (le_div_iff₀ hdelta).mp hquot

/-- For every pair `R/2 ≤ rho < sigma ≤ R`, there is an actual smooth rising
time cutoff from `t₀ - sigma^(2s)` to `t₀ - rho^(2s)`. Its derivative has the
two-radius scale needed for the local energy argument, with a constant chosen
from `s` before any radius or center time. -/
theorem exists_nested_parabolic_time_cutoff (s : ℝ) (hs : 0 < s) (hs' : s < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (R : ℝ), 0 < R →
      ∀ (rho sigma : ℝ), R / 2 ≤ rho → rho < sigma → sigma ≤ R →
      ∀ t₀ : ℝ, ∃ eta : ℝ → ℝ,
        ContDiff ℝ ∞ eta ∧
        (∀ t, eta t ∈ Icc (0 : ℝ) 1) ∧
        (∀ t, t ≤ t₀ - sigma ^ (2 * s) → eta t = 0) ∧
        (∀ t, t₀ - rho ^ (2 * s) ≤ t → eta t = 1) ∧
        (∀ t, |deriv eta t| ≤ C * R ^ (2 - 2 * s) / (sigma - rho) ^ 2) := by
  obtain ⟨B, hB, hBbound⟩ := risingTimeCutoff_deriv_bound
  refine ⟨B / s, div_pos hB hs, ?_⟩
  intro R hR rho sigma hrho hrs hsigma t₀
  have hgap := nestedTimeCutoff_power_gap hs hs' hR hrho hrs hsigma
  have hdelta : 0 < sigma - rho := sub_pos.mpr hrs
  have hRpow : 0 < R ^ (2 * s - 1) := Real.rpow_pos_of_pos hR _
  have hlower : 0 < s * R ^ (2 * s - 1) * (sigma - rho) :=
    mul_pos (mul_pos hs hRpow) hdelta
  have htime : 0 < sigma ^ (2 * s) - rho ^ (2 * s) :=
    lt_of_lt_of_le hlower hgap
  have hgap_le_R : sigma - rho ≤ R := by
    have hrho_nonneg : 0 ≤ rho := le_trans (by positivity) hrho
    linarith
  let a : ℝ := t₀ - sigma ^ (2 * s)
  let b : ℝ := t₀ - rho ^ (2 * s)
  have hab : a < b := by
    dsimp [a, b]
    linarith
  have htime_gap : b - a = sigma ^ (2 * s) - rho ^ (2 * s) := by
    dsimp [a, b]
    ring
  let eta : ℝ → ℝ := risingTimeCutoff a b hab
  have hRpow_inv : R ^ (1 - 2 * s) = (R ^ (2 * s - 1))⁻¹ := by
    rw [show 1 - 2 * s = -(2 * s - 1) by ring, Real.rpow_neg hR.le]
  have hscale : R ^ (1 - 2 * s) * R = R ^ (2 - 2 * s) := by
    calc
      R ^ (1 - 2 * s) * R = R ^ ((1 - 2 * s) + 1) := by
        rw [Real.rpow_add hR]
        simp
      _ = R ^ (2 - 2 * s) := by
        rw [show (1 - 2 * s) + 1 = 2 - 2 * s by ring]
  have htime_inv : B / (sigma ^ (2 * s) - rho ^ (2 * s)) ≤
      B / (s * R ^ (2 * s - 1) * (sigma - rho)) := by
    rw [div_le_div_iff₀ htime hlower]
    exact mul_le_mul_of_nonneg_left hgap hB.le
  have hfraction : B / (s * R ^ (2 * s - 1) * (sigma - rho)) =
      (B / s) * R ^ (1 - 2 * s) / (sigma - rho) := by
    rw [hRpow_inv]
    field_simp [hs.ne', hRpow.ne', hdelta.ne']
  have hscale_bound :
      (B / s) * R ^ (1 - 2 * s) / (sigma - rho) ≤
        (B / s) * R ^ (2 - 2 * s) / (sigma - rho) ^ 2 := by
    rw [div_le_div_iff₀ hdelta (sq_pos_of_pos hdelta)]
    have hcommon : 0 ≤ (B / s) * R ^ (1 - 2 * s) * (sigma - rho) := by
      positivity
    calc
      ((B / s) * R ^ (1 - 2 * s)) * (sigma - rho) ^ 2 =
          ((B / s) * R ^ (1 - 2 * s) * (sigma - rho)) * (sigma - rho) := by ring
      _ ≤ ((B / s) * R ^ (1 - 2 * s) * (sigma - rho)) * R :=
        mul_le_mul_of_nonneg_left hgap_le_R hcommon
      _ = ((B / s) * R ^ (2 - 2 * s)) * (sigma - rho) := by
        rw [← hscale]
        ring
  refine ⟨eta, risingTimeCutoff_contDiff a b hab,
    risingTimeCutoff_mem_Icc a b hab, ?_, ?_, ?_⟩
  · intro t ht
    exact risingTimeCutoff_zero a b hab ht
  · intro t ht
    exact risingTimeCutoff_one a b hab ht
  · intro t
    have hraw : |deriv eta t| ≤ B / (sigma ^ (2 * s) - rho ^ (2 * s)) := by
      change |deriv (risingTimeCutoff a b hab) t| ≤ _
      calc
        |deriv (risingTimeCutoff a b hab) t| ≤ B / (b - a) :=
          hBbound a b hab t
        _ = B / (sigma ^ (2 * s) - rho ^ (2 * s)) := by rw [htime_gap]
    calc
      |deriv eta t| ≤ B / (s * R ^ (2 * s - 1) * (sigma - rho)) :=
        hraw.trans htime_inv
      _ = (B / s) * R ^ (1 - 2 * s) / (sigma - rho) := hfraction
      _ ≤ (B / s) * R ^ (2 - 2 * s) / (sigma - rho) ^ 2 := hscale_bound

/-- Squaring a cutoff valued in `[0, 1]` at most doubles its derivative bound. -/
theorem nestedTimeCutoff_sq_deriv_bound {zeta : ℝ → ℝ} (hz : ContDiff ℝ 1 zeta)
    (hrange : ∀ t, zeta t ∈ Icc (0 : ℝ) 1) {A : ℝ}
    (hderiv : ∀ t, |deriv zeta t| ≤ A) (t : ℝ) :
    |deriv (fun t => zeta t ^ 2) t| ≤ 2 * A := by
  have hd := (hz.differentiable (by simp) t).hasDerivAt.pow 2
  change HasDerivAt (fun x => zeta x ^ 2) _ t at hd
  have he : deriv (fun x => zeta x ^ 2) t = 2 * zeta t * deriv zeta t := by
    simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one] using hd.deriv
  rw [he, abs_mul, abs_of_nonneg (mul_nonneg (by norm_num) (hrange t).1)]
  calc
    _ ≤ (2 * 1) * |deriv zeta t| :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hrange t).2
        (by norm_num)) (abs_nonneg _)
    _ ≤ 2 * A := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (hderiv t) (by norm_num : (0 : ℝ) ≤ 2)

end MathLeanDirichletHeatKernelBounds.Internal.Variational
