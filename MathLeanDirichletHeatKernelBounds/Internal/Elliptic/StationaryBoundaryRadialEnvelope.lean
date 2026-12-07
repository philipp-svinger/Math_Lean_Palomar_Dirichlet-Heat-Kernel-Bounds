/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.ParabolicProjectionEnvelope
public import MathLeanDirichletHeatKernelBounds.Interface.Definitions
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Strict radial envelopes for the stationary subcritical blow-up. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter Metric Set
open scoped Topology

/-- The exact radial height at a closed ball. -/
def stationaryRadialHeight {d : ℕ} (u : Space d → ℝ) (r : ℝ) : ℝ :=
  sSup ((fun x => |u x|) '' closedBall 0 r)

/-- A point in the closed ball lies below its radial height. -/
theorem abs_le_stationaryRadialHeight {d : ℕ} (u : Space d → ℝ)
    (hBound : ∀ x, |u x| ≤ 1) {r : ℝ} {x : Space d} (hx : x ∈ closedBall 0 r) :
    |u x| ≤ stationaryRadialHeight u r :=
  le_csSup ⟨1, by rintro _ ⟨x, _, rfl⟩; exact hBound x⟩ ⟨x, hx, rfl⟩

private theorem stationaryRadialHeight_le_one {d : ℕ} (u : Space d → ℝ)
    (hBound : ∀ x, |u x| ≤ 1) {r : ℝ} (hr : 0 ≤ r) :
    stationaryRadialHeight u r ≤ 1 := by
  refine csSup_le ⟨|u 0|, 0, mem_closedBall_self hr, rfl⟩ ?_
  rintro _ ⟨x, _, rfl⟩
  exact hBound x

private theorem stationaryRadialHeight_attained {d : ℕ} (u : Space d → ℝ)
    (hBound : ∀ x, |u x| ≤ 1) {r : ℝ} (hr : 0 ≤ r)
    (hCont : ContinuousOn u (closedBall (0 : Space d) r)) :
    ∃ x ∈ closedBall (0 : Space d) r, |u x| = stationaryRadialHeight u r := by
  obtain ⟨x, hx, hMax⟩ := (isCompact_closedBall (0 : Space d) r).exists_isMaxOn
    ⟨0, mem_closedBall_self hr⟩ hCont.abs
  refine ⟨x, hx, le_antisymm (abs_le_stationaryRadialHeight u hBound hx) ?_⟩
  refine csSup_le ⟨|u x|, x, hx, rfl⟩ ?_
  rintro _ ⟨y, hy, rfl⟩
  exact hMax hy

/-- Failure of a stationary order-(β) pointwise bound selects actual small
scales and attaining profiles. The exact closed-ball amplitude normalizes
the unit ball and bounds the entire rescaled profile by subcritical growth. -/
theorem exists_stationary_subcritical_radial_blowup
    {ι : Type*} {d : ℕ} {s β : ℝ}
    (hβ₀ : 0 ≤ β) (hβ₂ : β < 2 * s)
    (u : ι → Space d → ℝ)
    (hBound : ∀ i x, |u i x| ≤ 1)
    (hCont : ∀ i, ContinuousOn (u i) (ball (0 : Space d) 1))
    (hUnbounded : ∀ L : ℝ, ∃ i r, 0 < r ∧ r < 1 ∧
      L < stationaryRadialHeight (u i) r / r ^ β) :
    ∃ (k : ℕ → ι) (r : ℕ → ℝ),
      (∀ n, 0 < r n) ∧ (∀ n, r n ≤ 1 / 8) ∧ Tendsto r atTop (𝓝 0) ∧
      let a (n : ℕ) := stationaryRadialHeight (u (k n)) (r n)
      let w (n : ℕ) (x : Space d) := u (k n) (r n • x) / a n
      (∀ n, 0 < a n) ∧
      (∀ n, ∃ x ∈ closedBall (0 : Space d) 1, |w n x| = 1) ∧
      (∀ n x, |w n x| ≤ 2 * (1 + ‖x‖ ^ β)) ∧
      Tendsto (fun n => r n ^ (2 * s) / a n) atTop (𝓝 0) := by
  let score (i : ι) (r : ℝ) := stationaryRadialHeight (u i) r / r ^ β
  have hScoreBound (r : ℝ) (hr : 0 < r) : BddAbove (parabolicProjectionScoresAbove score r) := by
    refine ⟨(r ^ β)⁻¹, ?_⟩
    rintro _ ⟨i, ρ, hρ, _, rfl⟩
    have hρ₀ := hr.trans hρ
    have hP := Real.rpow_pos_of_pos hρ₀ β
    calc
      score i ρ ≤ 1 / ρ ^ β :=
        div_le_div_of_nonneg_right (stationaryRadialHeight_le_one (u i) (hBound i) hρ₀.le) hP.le
      _ ≤ _ := by
        rw [one_div]
        exact inv_anti₀ (Real.rpow_pos_of_pos hr _) (Real.rpow_le_rpow hr.le hρ.le hβ₀)
  obtain ⟨k, r, hr, hr₈, hrLim, hT₁, _, hLower, hUpper⟩ :=
    exists_parabolic_projection_envelope_sequence score hScoreBound hUnbounded
  let a (n : ℕ) := stationaryRadialHeight (u (k n)) (r n)
  let w (n : ℕ) (x : Space d) := u (k n) (r n • x) / a n
  let T (n : ℕ) := sSup (parabolicProjectionScoresAbove score (r n))
  have hPower (n : ℕ) : 0 < r n ^ β := Real.rpow_pos_of_pos (hr n) _
  have hA (n : ℕ) : T n / 2 * r n ^ β ≤ a n := by
    exact (le_div_iff₀ (hPower n)).mp (hLower n)
  have hA₁ (n : ℕ) : (1 / 2 : ℝ) * r n ^ β ≤ a n :=
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (hT₁ n) (by norm_num))
      (hPower n).le).trans (hA n)
  have ha (n : ℕ) : 0 < a n := (mul_pos (by norm_num) (hPower n)).trans_le (hA₁ n)
  refine ⟨k, r, hr, hr₈, hrLim, ha, ?_, ?_, ?_⟩
  · intro n
    have hr₁ : r n < 1 := (hr₈ n).trans_lt (by norm_num)
    obtain ⟨y, hy, he⟩ := stationaryRadialHeight_attained (u (k n)) (hBound (k n))
      (hr n).le ((hCont (k n)).mono (closedBall_subset_ball hr₁))
    let x := (r n)⁻¹ • y
    have hxNorm : ‖x‖ = (r n)⁻¹ * ‖y‖ := by
      rw [show x = (r n)⁻¹ • y from rfl, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hr n).le)]
    have hx : x ∈ closedBall (0 : Space d) 1 := mem_closedBall_zero_iff.mpr (by
      rw [hxNorm, ← div_eq_inv_mul, div_le_one (hr n)]
      exact mem_closedBall_zero_iff.mp hy)
    refine ⟨x, hx, ?_⟩
    have hxy : r n • x = y := by dsimp [x]; rw [smul_smul, mul_inv_cancel₀ (hr n).ne', one_smul]
    change |u (k n) (r n • x) / a n| = 1
    rw [hxy, abs_div, abs_of_pos (ha n), he, div_self (ha n).ne']
  · intro n x
    have hn : ‖r n • x‖ = r n * ‖x‖ := by
      rw [norm_smul, Real.norm_of_nonneg (hr n).le]
    change |u (k n) (r n • x) / a n| ≤ 2 * (1 + ‖x‖ ^ β)
    rw [abs_div, abs_of_pos (ha n)]
    by_cases hx : ‖x‖ ≤ 1
    · have hY : r n • x ∈ closedBall (0 : Space d) (r n) := mem_closedBall_zero_iff.mpr (by
        rw [hn]
        exact mul_le_of_le_one_right (hr n).le hx)
      have hAbs := abs_le_stationaryRadialHeight (u (k n)) (hBound (k n)) hY
      exact ((div_le_one (ha n)).mpr hAbs).trans (by
        have hh := Real.rpow_nonneg (norm_nonneg x) β
        linarith only [hh])
    · have hx₁ := lt_of_not_ge hx
      have hP : (r n * ‖x‖) ^ β = r n ^ β * ‖x‖ ^ β :=
        Real.mul_rpow (hr n).le (norm_nonneg x)
      have hProd : |u (k n) (r n • x)| ≤ 2 * ‖x‖ ^ β * a n := by
        by_cases hSmall : r n * ‖x‖ < 1
        · have hStrict : r n < r n * ‖x‖ := lt_mul_of_one_lt_right (hr n) hx₁
          have hY : r n • x ∈ closedBall (0 : Space d) (r n * ‖x‖) :=
            mem_closedBall_zero_iff.mpr hn.le
          have hH := abs_le_stationaryRadialHeight (u (k n)) (hBound (k n)) hY
          have hR := (div_le_iff₀ (Real.rpow_pos_of_pos ((hr n).trans hStrict) β)).mp
            (hUpper n (k n) (r n * ‖x‖) hStrict hSmall)
          calc
            _ ≤ T n * (r n * ‖x‖) ^ β := hH.trans hR
            _ = (2 * ‖x‖ ^ β) * (T n / 2 * r n ^ β) := by rw [hP]; ring
            _ ≤ _ := mul_le_mul_of_nonneg_left (hA n) (by positivity)
        · have hOne : 1 ≤ (r n * ‖x‖) ^ β := Real.one_le_rpow (le_of_not_gt hSmall) hβ₀
          calc
            _ ≤ 1 := hBound (k n) _
            _ ≤ (r n * ‖x‖) ^ β := hOne
            _ = (2 * ‖x‖ ^ β) * ((1 / 2) * r n ^ β) := by rw [hP]; ring
            _ ≤ _ := mul_le_mul_of_nonneg_left (hA₁ n) (by positivity)
      exact ((div_le_iff₀ (ha n)).mpr hProd).trans
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by norm_num))
  · have hExpo := sub_pos.mpr hβ₂
    have hLim : Tendsto (fun n => 2 * r n ^ (2 * s - β)) atTop (𝓝 0) := by
      simpa only [mul_zero] using (hrLim.rpow_const_nhds_zero hExpo).const_mul 2
    apply squeeze_zero (fun n => div_nonneg (Real.rpow_nonneg (hr n).le _) (ha n).le) ?_ hLim
    intro n
    refine (div_le_iff₀ (ha n)).mpr ?_
    calc
      r n ^ (2 * s) = (2 * r n ^ (2 * s - β)) * ((1 / 2) * r n ^ β) := by
        calc
          _ = r n ^ (2 * s - β + β) := by rw [sub_add_cancel]
          _ = _ := by rw [Real.rpow_add (hr n)]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hA₁ n)
        (mul_nonneg (by norm_num) (Real.rpow_nonneg (hr n).le _))


private theorem stationary_radial_refinement
    {d : ℕ} {s β q μ A ρ : ℝ} (hβ₂ : β < 2 * s)
    (hq : 0 < q) (hqβ : q ≤ β) (hqμ : q ≤ μ) (hA : 0 ≤ A)
    (u : Space d → ℝ) (hBound : ∀ x, |u x| ≤ 1)
    (hCont : ContinuousOn u (ball (0 : Space d) 1))
    (hPower : ∀ x ∈ ball (0 : Space d) (1 / 2), |u x| ≤ A * ‖x‖ ^ μ)
    (hρ : 0 < ρ) (hρ₈ : ρ ≤ 1 / 8)
    (hHρ : 0 < stationaryRadialHeight u ρ)
    (hCoarse : ∀ x, |u (ρ • x) / stationaryRadialHeight u ρ| ≤ 2 * (1 + ‖x‖ ^ β)) :
    ∃ r : ℝ, 0 < r ∧ r ≤ ρ ∧
      let a := stationaryRadialHeight u r
      let w (x : Space d) := u (r • x) / a
      0 < a ∧ (∃ x ∈ closedBall (0 : Space d) 1, |w x| = 1) ∧
      (∀ x, |w x| ≤ 8 * (1 + ‖x‖ ^ β)) ∧
      (∀ x ∈ closedBall (0 : Space d) 1, |w x| ≤ 2 * ‖x‖ ^ q) ∧
      r ^ (2 * s) / a ≤ 2 * (ρ ^ (2 * s) / stationaryRadialHeight u ρ) := by
  have hμ : 0 < μ := hq.trans_le hqμ
  let H := stationaryRadialHeight u
  let S := (fun t : ℝ => H t / t ^ q) '' Ioc 0 ρ
  let T := sSup S
  have hSρ : H ρ / ρ ^ q ∈ S := ⟨ρ, ⟨hρ, le_rfl⟩, rfl⟩
  have hS : S.Nonempty := ⟨_, hSρ⟩
  have hBdd : BddAbove S := by
    refine ⟨A, ?_⟩
    rintro v ⟨t, ht, rfl⟩
    have ht₁ : t ≤ 1 := ht.2.trans (hρ₈.trans (by norm_num))
    have htHalf : t < 1 / 2 := ht.2.trans_lt (hρ₈.trans_lt (by norm_num))
    apply (div_le_iff₀ (Real.rpow_pos_of_pos ht.1 _)).mpr
    change sSup ((fun x : Space d => |u x|) '' closedBall 0 t) ≤ A * t ^ q
    have hN : ((fun x : Space d => |u x|) '' closedBall 0 t).Nonempty :=
      ⟨|u 0|, 0, mem_closedBall_self ht.1.le, rfl⟩
    refine csSup_le hN ?_
    rintro _ ⟨x, hx, rfl⟩
    have hxNorm := mem_closedBall_zero_iff.mp hx
    calc
      _ ≤ A * ‖x‖ ^ μ := hPower x (mem_ball_zero_iff.mpr (hxNorm.trans_lt htHalf))
      _ ≤ A * t ^ μ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (norm_nonneg _) hxNorm hμ.le) hA
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge ht.1 ht₁ hqμ) hA
  have hT : 0 < T := (div_pos hHρ (Real.rpow_pos_of_pos hρ _)).trans_le (le_csSup hBdd hSρ)
  obtain ⟨_, ⟨r, hr, rfl⟩, hR⟩ := exists_lt_of_lt_csSup hS (half_lt_self hT)
  let a := H r
  let w (x : Space d) := u (r • x) / a
  have hApos : 0 < a := (div_pos_iff_of_pos_right (Real.rpow_pos_of_pos hr.1 _)).mp
    ((half_pos hT).trans hR)
  have hTUpper : T ≤ 2 * (a / r ^ q) := by linarith only [hR]
  have hRel (t : ℝ) (ht : 0 < t) (htρ : t ≤ ρ) : H t ≤ 2 * a * (t / r) ^ q := calc
    _ ≤ T * t ^ q := (div_le_iff₀ (Real.rpow_pos_of_pos ht _)).mp
      (le_csSup hBdd ⟨t, ⟨ht, htρ⟩, rfl⟩)
    _ ≤ (2 * (a / r ^ q)) * t ^ q :=
      mul_le_mul_of_nonneg_right hTUpper (Real.rpow_nonneg ht.le _)
    _ = _ := by rw [Real.div_rpow ht.le hr.1.le]; ring
  have hNorm (x : Space d) : ‖r • x‖ = r * ‖x‖ := by
    rw [norm_smul, Real.norm_of_nonneg hr.1.le]
  have hSmall (x : Space d) (hxρ : r * ‖x‖ ≤ ρ) : |w x| ≤ 2 * ‖x‖ ^ q := by
    by_cases hx : x = 0
    · subst x
      have hZero := hPower 0 (mem_ball_self (by norm_num))
      rw [norm_zero, Real.zero_rpow hμ.ne', mul_zero] at hZero
      simp [w, abs_eq_zero.mp (le_antisymm hZero (abs_nonneg _)), Real.zero_rpow hq.ne']
    have ht : 0 < r * ‖x‖ := mul_pos hr.1 (norm_pos_iff.mpr hx)
    have hMem : r • x ∈ closedBall (0 : Space d) (r * ‖x‖) :=
      mem_closedBall_zero_iff.mpr (hNorm x).le
    have h := (abs_le_stationaryRadialHeight u hBound hMem).trans (hRel _ ht hxρ)
    have hScale : r * ‖x‖ / r = ‖x‖ := by field_simp [hr.1.ne']
    rw [hScale] at h
    change |u (r • x) / a| ≤ _
    rw [abs_div, abs_of_pos hApos, div_le_iff₀ hApos]
    exact h.trans_eq (by ring)
  have hLarge (x : Space d) (hxρ : ρ < r * ‖x‖) : |w x| ≤ 8 * ‖x‖ ^ β := by
    let y := (r / ρ) • x
    have hScale : ρ • y = r • x := by
      dsimp only [y]
      rw [smul_smul, show ρ * (r / ρ) = r by field_simp]
    have hY : ‖y‖ = (r / ρ) * ‖x‖ := by
      rw [show y = (r / ρ) • x from rfl, norm_smul, Real.norm_of_nonneg (div_nonneg hr.1.le hρ.le)]
    have hY₁ : 1 ≤ ‖y‖ := by rw [hY, div_mul_eq_mul_div, le_div_iff₀ hρ, one_mul]; exact hxρ.le
    have hYβ := Real.one_le_rpow hY₁ (hq.le.trans hqβ)
    have h := hCoarse y
    rw [hScale, abs_div, abs_of_pos hHρ, div_le_iff₀ hHρ] at h
    have hRatio : (r / ρ) ^ β ≤ (r / ρ) ^ q :=
      Real.rpow_le_rpow_of_exponent_ge (div_pos hr.1 hρ) (div_le_one hρ |>.2 hr.2) hqβ
    have hOpp : (r / ρ) ^ q * (ρ / r) ^ q = 1 := by
      rw [← Real.mul_rpow (div_nonneg hr.1.le hρ.le) (div_nonneg hρ.le hr.1.le)]
      rw [show r / ρ * (ρ / r) = 1 by field_simp [hr.1.ne', hρ.ne'], Real.one_rpow]
    change |u (r • x) / a| ≤ _
    rw [abs_div, abs_of_pos hApos, div_le_iff₀ hApos]
    calc
      _ ≤ (2 * (1 + ‖y‖ ^ β)) * H ρ := h
      _ ≤ (4 * ‖y‖ ^ β) * H ρ := mul_le_mul_of_nonneg_right (by linarith only [hYβ]) hHρ.le
      _ = (4 * ((r / ρ) ^ β * ‖x‖ ^ β)) * H ρ := by
        rw [hY, Real.mul_rpow (div_nonneg hr.1.le hρ.le) (norm_nonneg _)]
      _ ≤ (4 * ((r / ρ) ^ q * ‖x‖ ^ β)) * (2 * a * (ρ / r) ^ q) := by
        have hCoeff : 4 * ((r / ρ) ^ β * ‖x‖ ^ β) ≤ 4 * ((r / ρ) ^ q * ‖x‖ ^ β) :=
          mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hRatio (Real.rpow_nonneg (norm_nonneg x) β))
          (by norm_num : (0 : ℝ) ≤ 4)
        have hNonneg : 0 ≤ 4 * ((r / ρ) ^ q * ‖x‖ ^ β) :=
          mul_nonneg (by norm_num) (mul_nonneg (Real.rpow_nonneg (div_nonneg hr.1.le hρ.le) _)
            (Real.rpow_nonneg (norm_nonneg x) _))
        exact mul_le_mul hCoeff (hRel ρ hρ le_rfl) hHρ.le hNonneg
      _ = _ := by linear_combination 8 * a * ‖x‖ ^ β * hOpp
  have hUnit : ∃ x ∈ closedBall (0 : Space d) 1, |w x| = 1 := by
    have hr₁ : r < 1 := hr.2.trans_lt (hρ₈.trans_lt (by norm_num))
    obtain ⟨y, hy, he⟩ := stationaryRadialHeight_attained u hBound hr.1.le
      (hCont.mono (closedBall_subset_ball hr₁))
    let x := r⁻¹ • y
    have hxNorm : ‖x‖ = r⁻¹ * ‖y‖ := by
      rw [show x = r⁻¹ • y from rfl, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.1.le)]
    have hx : x ∈ closedBall (0 : Space d) 1 := mem_closedBall_zero_iff.mpr (by
      rw [hxNorm, ← div_eq_inv_mul, div_le_one hr.1]
      exact mem_closedBall_zero_iff.mp hy)
    refine ⟨x, hx, ?_⟩
    have hxy : r • x = y := by dsimp [x]; rw [smul_smul, mul_inv_cancel₀ hr.1.ne', one_smul]
    change |u (r • x) / a| = 1
    rw [hxy, abs_div, abs_of_pos hApos, he, div_self hApos.ne']
  refine ⟨r, hr.1, hr.2, hApos, hUnit, ?_, ?_, ?_⟩
  · intro x
    by_cases hxρ : r * ‖x‖ ≤ ρ
    · have h := hSmall x hxρ
      by_cases hx : ‖x‖ ≤ 1
      · have hOne := Real.rpow_le_one (norm_nonneg x) hx hq.le
        have hβ := Real.rpow_nonneg (norm_nonneg x) β
        linarith only [h, hOne, hβ]
      · have hβ := Real.rpow_le_rpow_of_exponent_le (le_of_not_ge hx) hqβ
        have hNonneg := Real.rpow_nonneg (norm_nonneg x) β
        linarith only [h, hβ, hNonneg]
    · have h := hLarge x (lt_of_not_ge hxρ)
      linarith only [h]
  · intro x hx
    exact hSmall x ((mul_le_of_le_one_right hr.1.le (mem_closedBall_zero_iff.mp hx)).trans hr.2)
  · have hrp : 0 ≤ r ^ (2 * s) := Real.rpow_nonneg hr.1.le _
    have hRat : (ρ / r) ^ q ≤ (ρ / r) ^ (2 * s) :=
      Real.rpow_le_rpow_of_exponent_le ((le_div_iff₀ hr.1).2 (by simpa using hr.2))
        (hqβ.trans hβ₂.le)
    rw [← mul_div_assoc]
    apply (div_le_div_iff₀ hApos hHρ).mpr
    calc
      _ ≤ r ^ (2 * s) * (2 * a * (ρ / r) ^ q) := mul_le_mul_of_nonneg_left (hRel ρ hρ le_rfl) hrp
      _ ≤ r ^ (2 * s) * (2 * a * (ρ / r) ^ (2 * s)) := by
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hRat (by positivity)) hrp
      _ = _ := by
        rw [Real.div_rpow hρ.le hr.1.le]
        field_simp [(Real.rpow_pos_of_pos hr.1 (2 * s)).ne']

/-- Refine the strict large-order envelope by a second sequence of small
radii. The same normalized functions retain subcritical global growth
and gain an independent power on the whole closed unit ball. -/
theorem exists_stationary_two_scale_radial_blowup
    {ι : Type*} {d : ℕ} {s β q μ A : ℝ}
    (hβ₂ : β < 2 * s) (hq : 0 < q) (hqβ : q ≤ β) (hqμ : q ≤ μ) (hA : 0 ≤ A)
    (u : ι → Space d → ℝ)
    (hBound : ∀ i x, |u i x| ≤ 1)
    (hCont : ∀ i, ContinuousOn (u i) (ball (0 : Space d) 1))
    (hPower : ∀ i, ∀ x ∈ ball (0 : Space d) (1 / 2), |u i x| ≤ A * ‖x‖ ^ μ)
    (hUnbounded : ∀ L : ℝ, ∃ i r, 0 < r ∧ r < 1 ∧
      L < stationaryRadialHeight (u i) r / r ^ β) :
    ∃ (k : ℕ → ι) (r : ℕ → ℝ),
      (∀ n, 0 < r n) ∧ (∀ n, r n ≤ 1 / 8) ∧ Tendsto r atTop (𝓝 0) ∧
      let a (n : ℕ) := stationaryRadialHeight (u (k n)) (r n)
      let w (n : ℕ) (x : Space d) := u (k n) (r n • x) / a n
      (∀ n, 0 < a n) ∧
      (∀ n, ∃ x ∈ closedBall (0 : Space d) 1, |w n x| = 1) ∧
      (∀ n x, |w n x| ≤ 8 * (1 + ‖x‖ ^ β)) ∧
      (∀ n, ∀ x ∈ closedBall (0 : Space d) 1, |w n x| ≤ 2 * ‖x‖ ^ q) ∧
      Tendsto (fun n => r n ^ (2 * s) / a n) atTop (𝓝 0) := by
  obtain ⟨k, ρ, hρ, hρ₈, hρLim, hCoarsePos, -, hCoarse, hCoarseSource⟩ :=
    exists_stationary_subcritical_radial_blowup (hq.le.trans hqβ) hβ₂ u hBound hCont hUnbounded
  choose r hr hrρ ha hUnit hGlobal hSmall hSource using fun n =>
    stationary_radial_refinement hβ₂ hq hqβ hqμ hA (u (k n)) (hBound (k n)) (hCont (k n))
      (hPower (k n)) (hρ n) (hρ₈ n) (hCoarsePos n) (hCoarse n)
  have hrLim : Tendsto r atTop (𝓝 0) :=
    squeeze_zero (fun n => (hr n).le) hrρ hρLim
  refine ⟨k, r, hr, fun n => (hrρ n).trans (hρ₈ n), hrLim, ha, hUnit, hGlobal, hSmall, ?_⟩
  have hLim : Tendsto (fun n => 2 * (ρ n ^ (2 * s) / stationaryRadialHeight (u (k n)) (ρ n)))
      atTop (𝓝 0) := by simpa only [mul_zero] using hCoarseSource.const_mul 2
  exact squeeze_zero (fun n => div_nonneg (Real.rpow_nonneg (hr n).le _) (ha n).le)
    hSource hLim

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic
