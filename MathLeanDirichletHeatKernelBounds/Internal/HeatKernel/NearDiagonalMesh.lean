/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.BoundaryDistance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A fitted finite time mesh for repeated near-diagonal lower steps. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

open Metric Set

/-- The spatial ratio between the fitted step radius and the full interval
scale. -/
def nearDiagonalMeshRadiusRatio (s : ℝ) (N : ℕ) : ℝ :=
  (1 / (3 * (N : ℝ))) ^ (1 / (2 * s))

/-- The first time row of the finite mesh. -/
def nearDiagonalMeshFirstTime (a Δ : ℝ) (i : ℕ) : ℝ :=
  a + (i : ℝ) * Δ

/-- The second time row of the finite mesh, starting at the midpoint. -/
def nearDiagonalMeshSecondTime (m Δ : ℝ) (i : ℕ) : ℝ :=
  m + (i : ℝ) * Δ

/-- Fix the number of mesh steps and a spatial near-diagonal threshold using
only the order `s` and the normalized interior depth. -/
theorem near_diagonal_mesh_parameters_exists
    {s depth : ℝ} (hs : 0 < s) (hdepth : 0 < depth) :
    ∃ N : ℕ, 0 < N ∧ ∃ κ : ℝ, 0 < κ ∧
      κ < nearDiagonalMeshRadiusRatio s N / 8 ∧
      (16 / 7 : ℝ) * nearDiagonalMeshRadiusRatio s N ≤ depth := by
  let q : ℝ := (7 * depth / 16) ^ (2 * s)
  have hq : 0 < q := by
    dsimp only [q]
    exact Real.rpow_pos_of_pos (by positivity) _
  have hqe : q ^ (1 / (2 * s)) = 7 * depth / 16 := by
    dsimp only [q]
    rw [← Real.rpow_mul (by positivity), mul_one_div_cancel (by positivity : 2 * s ≠ 0),
      Real.rpow_one]
  obtain ⟨N, hNraw⟩ := exists_nat_gt (1 / (3 * q))
  have hNposR : 0 < (N : ℝ) := (by positivity : 0 < 1 / (3 * q)).trans hNraw
  have hN : 0 < N := by exact_mod_cast hNposR
  have hInv : 1 / (3 * (N : ℝ)) < q := by
    rw [div_lt_iff₀ (by positivity : 0 < 3 * (N : ℝ))]
    have hMul := (div_lt_iff₀ (by positivity : 0 < 3 * q)).mp hNraw
    nlinarith only [hMul]
  let ρ := nearDiagonalMeshRadiusRatio s N
  have hρ : 0 < ρ := by
    dsimp only [ρ, nearDiagonalMeshRadiusRatio]
    exact Real.rpow_pos_of_pos (by positivity) _
  have hρle : ρ ≤ 7 * depth / 16 := by
    dsimp only [ρ, nearDiagonalMeshRadiusRatio]
    exact (Real.rpow_le_rpow (by positivity) hInv.le (by positivity)).trans_eq hqe
  have hFit : (16 / 7 : ℝ) * ρ ≤ depth := by
    calc
      (16 / 7 : ℝ) * ρ ≤ (16 / 7 : ℝ) * (7 * depth / 16) :=
        mul_le_mul_of_nonneg_left hρle (by norm_num)
      _ = depth := by ring
  let κ := ρ / 16
  have hκ : 0 < κ := div_pos hρ (by norm_num)
  have hκsmall : κ < ρ / 8 := by
    dsimp only [κ]
    nlinarith only [hρ]
  exact ⟨N, hN, κ, hκ, by simpa only [ρ] using hκsmall,
    by simpa only [ρ] using hFit⟩

/-- Geometry of the fitted finite mesh on an actual interval. Each row makes
`N` strict steps of length `Δ`, the larger fitted ball stays in the domain,
and the spatial threshold lies strictly inside the cutoff ball. -/
theorem near_diagonal_mesh_geometry
    {d : ℕ} (hd : 0 < d) {s depth : ℝ}
    (hs : 0 < s) {N : ℕ} (hN : 0 < N) {κ : ℝ} (hκ : 0 < κ)
    (hκsmall : κ < nearDiagonalMeshRadiusRatio s N / 8)
    (hFitScale : (16 / 7 : ℝ) * nearDiagonalMeshRadiusRatio s N ≤ depth)
    (a b : ℝ) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1)
    (Ω : Set (Space d)) (hΩ : IsOpen Ω) (hBounded : Bornology.IsBounded Ω)
    (x y : Space d) (hx : x ∈ Ω)
    (hDepth : depth * (b - a) ^ (1 / (2 * s)) ≤ boundaryDistance Ω x)
    (hNear : dist x y ≤ κ * (b - a) ^ (1 / (2 * s))) :
    let L := (b - a) ^ (1 / (2 * s))
    let R := ((b - a) / (3 * (N : ℝ))) ^ (1 / (2 * s))
    let r := R / 8
    let Δ := (3 / 2 : ℝ) * R ^ (2 * s)
    let m := (a + b) / 2
    let τ := nearDiagonalMeshFirstTime a Δ
    let υ := nearDiagonalMeshSecondTime m Δ
    let ρ := nearDiagonalMeshRadiusRatio s N
    StrictMono τ ∧ StrictMono υ ∧
      τ 0 = a ∧ τ N = m ∧ υ 0 = m ∧ υ N = b ∧
      (∀ i, τ (i + 1) - τ i = Δ) ∧
      (∀ i, υ (i + 1) - υ i = Δ) ∧
      (∀ i ≤ N, 0 ≤ τ i ∧ a ≤ τ i ∧ τ i ≤ m ∧
        m ≤ υ i ∧ υ i ≤ b ∧ υ i ≤ 1) ∧
      0 < κ ∧ 0 < Δ ∧ 0 < r ∧
      ball x (16 * R / 7) ⊆ Ω ∧ y ∈ ball x r ∧
      0 < ρ ∧ R / L = ρ ∧ r ≤ (m - a) ^ (1 / (2 * s)) := by
  intro L R r Δ m τ υ ρ
  have hℓ : 0 < b - a := sub_pos.mpr hab
  have hNreal : 0 < (N : ℝ) := by exact_mod_cast hN
  have he : 0 < (1 / (2 * s) : ℝ) := one_div_pos.mpr (by positivity)
  have hL : 0 < L := Real.rpow_pos_of_pos hℓ _
  have hbase : 0 < (b - a) / (3 * (N : ℝ)) := by positivity
  have hR : 0 < R := Real.rpow_pos_of_pos hbase _
  have hρ : 0 < ρ := by
    dsimp only [ρ, nearDiagonalMeshRadiusRatio]
    exact Real.rpow_pos_of_pos (by positivity) _
  have hRtime : R ^ (2 * s) = (b - a) / (3 * (N : ℝ)) := by
    dsimp only [R]
    rw [← Real.rpow_mul hbase.le,
      one_div_mul_cancel (by positivity : 2 * s ≠ 0), Real.rpow_one]
  have hRscale : R = ρ * L := by
    dsimp only [R, ρ, nearDiagonalMeshRadiusRatio, L]
    rw [show (b - a) / (3 * (N : ℝ)) =
      (1 / (3 * (N : ℝ))) * (b - a) by
        field_simp [ne_of_gt hNreal],
      Real.mul_rpow (by positivity) (sub_nonneg.mpr hab.le)]
  have hNDelta : (N : ℝ) * Δ = (b - a) / 2 := by
    dsimp only [Δ]
    rw [hRtime]
    field_simp [ne_of_gt hNreal]
  have hΔ : 0 < Δ := by
    dsimp only [Δ]
    exact mul_pos (by norm_num) (Real.rpow_pos_of_pos hR _)
  have hr : 0 < r := by dsimp only [r]; positivity
  have hRatio := hκsmall
  change κ < ρ / 8 at hRatio
  have hFitScale' := hFitScale
  change (16 / 7 : ℝ) * ρ ≤ depth at hFitScale'
  have hFitRadius : 16 * R / 7 ≤ depth * L := by
    calc
      16 * R / 7 = ((16 / 7 : ℝ) * ρ) * L := by rw [hRscale]; ring
      _ ≤ depth * L := mul_le_mul_of_nonneg_right hFitScale' hL.le
  have hFitBallRadius : 16 * R / 7 ≤ boundaryDistance Ω x := hFitRadius.trans hDepth
  have hComplement : Ωᶜ.Nonempty := boundedDomain_compl_nonempty hd hBounded
  have hBall : ball x (16 * R / 7) ⊆ Ω :=
    (ball_subset_ball hFitBallRadius).trans (ball_boundaryDistance_subset hx hΩ hComplement)
  have hrscale : r = (ρ / 8) * L := by
    dsimp only [r]
    rw [hRscale]
    ring
  have hNear' : dist x y < r := by
    calc
      dist x y ≤ κ * L := by change dist x y ≤ κ * L at hNear; exact hNear
      _ < (ρ / 8) * L := mul_lt_mul_of_pos_right hRatio hL
      _ = r := hrscale.symm
  have hyball : y ∈ ball x r := by
    simpa only [mem_ball, dist_comm] using hNear'
  have hτ0 : τ 0 = a := by simp [τ, nearDiagonalMeshFirstTime]
  have hυ0 : υ 0 = m := by simp [υ, nearDiagonalMeshSecondTime]
  have hτstrict : StrictMono τ := by
    intro i j hij
    dsimp only [τ, nearDiagonalMeshFirstTime]
    exact add_lt_add_of_le_of_lt le_rfl (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hij) hΔ)
  have hυstrict : StrictMono υ := by
    intro i j hij
    dsimp only [υ, nearDiagonalMeshSecondTime]
    exact add_lt_add_of_le_of_lt le_rfl (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hij) hΔ)
  have hτinc : ∀ i, τ (i + 1) - τ i = Δ := by
    intro i
    simp only [τ, nearDiagonalMeshFirstTime, Nat.cast_add, Nat.cast_one]
    ring
  have hυinc : ∀ i, υ (i + 1) - υ i = Δ := by
    intro i
    simp only [υ, nearDiagonalMeshSecondTime, Nat.cast_add, Nat.cast_one]
    ring
  have hτN : τ N = m := by
    calc
      τ N = a + (N : ℝ) * Δ := rfl
      _ = a + (b - a) / 2 := by rw [hNDelta]
      _ = m := by dsimp only [m]; ring
  have hυN : υ N = b := by
    calc
      υ N = m + (N : ℝ) * Δ := rfl
      _ = m + (b - a) / 2 := by rw [hNDelta]
      _ = b := by dsimp only [m]; ring
  have hRange : ∀ i ≤ N, 0 ≤ τ i ∧ a ≤ τ i ∧ τ i ≤ m ∧
      m ≤ υ i ∧ υ i ≤ b ∧ υ i ≤ 1 := by
    intro i hi
    have hτlo := hτstrict.monotone (Nat.zero_le i)
    have hτhi := hτstrict.monotone hi
    have hυlo := hυstrict.monotone (Nat.zero_le i)
    have hυhi := hυstrict.monotone hi
    rw [hτ0] at hτlo
    rw [hτN] at hτhi
    rw [hυ0] at hυlo
    rw [hυN] at hυhi
    exact ⟨ha.trans hτlo, hτlo, hτhi, hυlo, hυhi, hυhi.trans hb⟩
  have hRoverL : R / L = ρ := by
    rw [hRscale]
    exact mul_div_cancel_right₀ ρ hL.ne'
  have hNone : 1 ≤ (N : ℝ) := by
    have hNat : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt hN)
    exact_mod_cast hNat
  have hDen : 2 ≤ 3 * (N : ℝ) := by nlinarith only [hNone]
  have hBaseCmp : (b - a) / (3 * (N : ℝ)) ≤ (b - a) / 2 := by
    apply (div_le_div_iff₀ (by positivity : (0 : ℝ) < 3 * (N : ℝ))
      (by norm_num : (0 : ℝ) < 2)).2
    exact mul_le_mul_of_nonneg_left hDen hℓ.le
  have hRcmp : R ≤ (m - a) ^ (1 / (2 * s)) := by
    have hmabase : m - a = (b - a) / 2 := by dsimp only [m]; ring
    rw [hmabase]
    exact Real.rpow_le_rpow hbase.le hBaseCmp he.le
  have hrcmp : r ≤ R := by dsimp only [r]; nlinarith only [hR]
  refine ⟨hτstrict, hυstrict, hτ0, hτN, hυ0, hυN,
    hτinc, hυinc, hRange, hκ, hΔ, hr, hBall, hyball, hρ, hRoverL, ?_⟩
  exact hrcmp.trans hRcmp

end MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

end
