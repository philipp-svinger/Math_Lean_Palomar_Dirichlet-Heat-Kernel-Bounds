/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.Cylinders
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Separation and finite time propagation for the quantitative Hopf bound. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Metric Set

/-- Move the donor inside its known positive neighborhood so the two small
relay balls have uniform separation, including when the target is the seed. -/
theorem hopf_separated_donor_center_exists
    {d : ℕ} (hd : 0 < d) (y₀ x : Space d) {r : ℝ} (hr : 0 < r) :
    ∃ y : Space d, dist y y₀ ≤ r / 2 ∧ r / 4 ≤ dist y x ∧
      ball y (r / 2) ⊆ ball y₀ r := by
  have hBall (y : Space d) (hy : dist y y₀ ≤ r / 2) : ball y (r / 2) ⊆ ball y₀ r := by
    intro z hz
    exact mem_ball.mpr ((dist_triangle z y y₀).trans_lt
      (by linarith only [mem_ball.mp hz, hy]))
  by_cases hFar : r / 4 ≤ dist y₀ x
  · have hy : dist y₀ y₀ ≤ r / 2 := by rw [dist_self]; exact (half_pos hr).le
    exact ⟨y₀, hy, hFar, hBall y₀ hy⟩
  · let e : Space d := PiLp.single 2 (β := fun _ : Fin d => ℝ)
      (⟨0, hd⟩ : Fin d) (r / 2)
    let y := y₀ + e
    have hy : dist y y₀ = r / 2 := by
      rw [dist_eq_norm, show y - y₀ = e by dsimp only [y]; abel]
      dsimp only [e]
      rw [PiLp.norm_single, Real.norm_eq_abs, abs_of_pos (half_pos hr)]
    have hTri := dist_triangle y x y₀
    rw [hy, dist_comm x y₀] at hTri
    exact ⟨y, hy.le, by linarith only [hTri, lt_of_not_ge hFar], hBall y hy.le⟩

/-- A common odd number of forward steps works for a closed interval of
target times separated from the seed time. The step radius has a uniform
positive lower bound and respects both the spatial and the time margins. -/
theorem hopf_odd_time_mesh_exists
    {s a b c η r : ℝ} (hs : 0 < s) (hab : a < b)
    (hη : 0 < η) (hr : 0 < r) :
    ∃ (n : ℕ) (Rmin : ℝ), 0 < Rmin ∧
      ∀ t ∈ Icc b c, ∃ R : ℝ, Rmin ≤ R ∧ R ≤ r ∧ R ^ (2 * s) ≤ η ∧
        t = a + (2 * (n : ℝ) + 1) * R ^ (2 * s) := by
  have hExp : 0 < 2 * s := by positivity
  let gap := min η (r ^ (2 * s))
  have hGap : 0 < gap := lt_min hη (Real.rpow_pos_of_pos hr _)
  obtain ⟨n, hn⟩ := exists_nat_gt ((c - a) / gap)
  let N := 2 * (n : ℝ) + 1
  have hN : 0 < N := by dsimp only [N]; positivity
  have hnN : (n : ℝ) ≤ N := by
    dsimp only [N]
    linarith only [Nat.cast_nonneg (α := ℝ) n]
  have hRatio : (c - a) / N ≤ gap := by
    apply (div_le_iff₀ hN).mpr
    have h := (div_lt_iff₀ hGap).mp (hn.trans_le hnN)
    simpa only [mul_comm] using h.le
  let ρ₀ := (b - a) / N
  have hρ₀ : 0 < ρ₀ := div_pos (sub_pos.mpr hab) hN
  refine ⟨n, ρ₀ ^ (2 * s)⁻¹, Real.rpow_pos_of_pos hρ₀ _, ?_⟩
  intro t ht
  let ρ := (t - a) / N
  have hρlo : ρ₀ ≤ ρ := div_le_div_of_nonneg_right (sub_le_sub_right ht.1 _) hN.le
  have hρhi : ρ ≤ gap :=
    (div_le_div_of_nonneg_right (sub_le_sub_right ht.2 a) hN.le).trans hRatio
  let R := ρ ^ (2 * s)⁻¹
  have hR : 0 < R := Real.rpow_pos_of_pos (hρ₀.trans_le hρlo) _
  have hRpow : R ^ (2 * s) = ρ := Real.rpow_inv_rpow (hρ₀.trans_le hρlo).le hExp.ne'
  have hRr : R ≤ r := by
    by_contra! hlt
    have hp := Real.rpow_lt_rpow hr.le hlt hExp
    rw [hRpow] at hp
    exact hp.not_ge (hρhi.trans (min_le_right _ _))
  refine ⟨R, Real.rpow_le_rpow hρ₀.le hρlo (inv_nonneg.mpr hExp.le), hRr,
    hRpow ▸ hρhi.trans (min_le_left _ _), ?_⟩
  change t = a + N * R ^ (2 * s)
  rw [hRpow]
  dsimp only [ρ]
  rw [mul_comm N, div_mul_cancel₀ _ hN.ne']
  ring

/-- Over a uniformly buffered time grid, alternate between the same two
spatial rectangles. The loss in amplitude is the product of the actual
per-step comparison factors. The final odd step ends at the target center. -/
theorem hopf_alternating_rectangle_lower_bound
    {d : ℕ} (U : SpaceTime d → ℝ) (x y : Space d) (a Δ w r : ℝ)
    (n : ℕ) {A c₀ : ℝ} (hΔ : 0 < Δ) (hA : 0 < A) (hc₀ : 0 < c₀) :
    let b := a + (2 * (n : ℝ) + 1) * Δ
    let P (t : ℝ) (z : Space d) (c : ℝ) :=
      ∀ q ∈ Ioo (t - w) (t + w) ×ˢ ball z r, c ≤ U q
    P a y c₀ →
    (∀ t, a ≤ t → t + Δ ≤ b → ∀ c > 0, P t y c → P (t + Δ) x (A * c)) →
    (∀ t, a ≤ t → t + Δ ≤ b → ∀ c > 0, P t x c → P (t + Δ) y (A * c)) →
    P b x (A ^ (2 * n + 1) * c₀) := by
  intro b P hSeed hXY hYX
  let t (k : ℕ) := a + (2 * (k : ℝ)) * Δ
  have hStart (k : ℕ) : a ≤ t k := by
    exact le_add_of_nonneg_right (mul_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg k)) hΔ.le)
  have hStop (k : ℕ) (hk : k ≤ n) : t k + Δ ≤ b := by
    have hArg : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hk
    have hCompare := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hArg zero_le_two) hΔ.le
    dsimp only [t, b]
    linarith only [hCompare]
  have hSucc (k : ℕ) : t k + Δ + Δ = t (k + 1) := by
    simp only [t, Nat.cast_add, Nat.cast_one]
    ring
  have hAmp (j : ℕ) : 0 < A ^ j * c₀ := mul_pos (pow_pos hA j) hc₀
  have hY (k : ℕ) : k ≤ n → P (t k) y (A ^ (2 * k) * c₀) := by
    induction k with
    | zero =>
      intro _
      simpa only [t, Nat.cast_zero, mul_zero, zero_mul, add_zero, pow_zero, one_mul] using hSeed
    | succ k ih =>
      intro hk
      have hk' : k ≤ n := (Nat.le_succ k).trans hk
      have hX := hXY (t k) (hStart k) (hStop k hk') _ (hAmp (2 * k)) (ih hk')
      have hStop' : t k + Δ + Δ ≤ b := by
        rw [hSucc]
        exact (le_add_of_nonneg_right hΔ.le).trans (hStop (k + 1) hk)
      have hY := hYX (t k + Δ) ((hStart k).trans (le_add_of_nonneg_right hΔ.le)) hStop' _
        (mul_pos hA (hAmp (2 * k))) hX
      rw [hSucc] at hY
      have hPower : A ^ (2 * (k + 1)) * c₀ = A * (A * (A ^ (2 * k) * c₀)) := by
        rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega, pow_succ, pow_succ]
        ring
      rwa [hPower]
  have hX := hXY (t n) (hStart n) (hStop n le_rfl) _ (hAmp (2 * n)) (hY n le_rfl)
  have hTime : t n + Δ = b := by dsimp only [t, b]; ring
  rw [hTime] at hX
  simpa only [pow_succ, mul_left_comm A, mul_assoc, mul_comm A] using hX

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic

end
