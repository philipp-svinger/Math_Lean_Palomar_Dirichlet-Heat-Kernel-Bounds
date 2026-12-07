/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A numerical coefficient conversion for the dyadic low-set step. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

/-- Convert the unnormalized scalar one-step estimate at the dyadic scale
`t = 2^(-(n+2))` into its low-set power form. This is numerical algebra only;
it does not assert that a PDE estimate supplies the premise. -/
theorem dyadic_low_set_scalar_step
    (q D C : ℝ) (hq : 2 < q) (hD : 0 < D) (hC : 0 < C) :
    ∃ C0 B : ℝ, 0 < C0 ∧ 1 < B ∧
      ∀ (delta M prev nextValue : ℝ) (n : ℕ),
        0 < delta → 0 < M → 0 ≤ prev →
        (M * ((1 / 2 : ℝ) ^ (n + 2))) ^ q * nextValue ≤
          C * (delta ^ (-1 : ℝ) *
            ((1 / 2 : ℝ) ^ (n + 2)) ^ (-D) * M ^ 2 * prev) ^ (q / 2) →
        nextValue ≤ C0 * delta ^ (-q / 2) * B ^ n * prev ^ (q / 2) := by
  have hq0 : 0 < q := lt_trans (by norm_num : (0 : ℝ) < 2) hq
  let e : ℝ := q * (D / 2 + 1)
  let B : ℝ := (1 / 2 : ℝ) ^ (-e)
  let C0 : ℝ := C * B ^ 2
  have he : 0 < e := by
    dsimp [e]
    positivity
  have hB : 1 < B := by
    dsimp [B]
    exact Real.one_lt_rpow_of_pos_of_lt_one_of_neg
      (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)
      (neg_lt_zero.mpr he)
  have hC0 : 0 < C0 := by
    dsimp [C0]
    exact mul_pos hC (sq_pos_of_pos (lt_trans zero_lt_one hB))
  refine ⟨C0, B, hC0, hB, ?_⟩
  intro delta M prev nextValue n hdelta hM hprev hstep
  let t : ℝ := (1 / 2 : ℝ) ^ (n + 2)
  have ht : 0 < t := by
    dsimp [t]
    exact pow_pos (by norm_num : (0 : ℝ) < 1 / 2) _
  have hdeltaPow : (delta ^ (-1 : ℝ)) ^ (q / 2) = delta ^ (-q / 2) := by
    calc
      (delta ^ (-1 : ℝ)) ^ (q / 2) = delta ^ ((-1 : ℝ) * (q / 2)) :=
        (Real.rpow_mul hdelta.le (-1) (q / 2)).symm
      _ = delta ^ (-q / 2) := by congr 1; ring
  have htPow : (t ^ (-D)) ^ (q / 2) = t ^ (-D * (q / 2)) :=
    (Real.rpow_mul ht.le (-D) (q / 2)).symm
  have hMPow : (M ^ 2) ^ (q / 2) = M ^ q := by
    calc
      (M ^ 2) ^ (q / 2) = (M ^ (2 : ℝ)) ^ (q / 2) := by
        rw [Real.rpow_two]
      _ = M ^ ((2 : ℝ) * (q / 2)) :=
        (Real.rpow_mul hM.le 2 (q / 2)).symm
      _ = M ^ q := by congr 1; ring
  have hExpand :
      (delta ^ (-1 : ℝ) * t ^ (-D) * M ^ 2 * prev) ^ (q / 2) =
        delta ^ (-q / 2) * t ^ (-D * (q / 2)) * M ^ q * prev ^ (q / 2) := by
    calc
      (delta ^ (-1 : ℝ) * t ^ (-D) * M ^ 2 * prev) ^ (q / 2) =
          (delta ^ (-1 : ℝ) * t ^ (-D) * M ^ 2) ^ (q / 2) * prev ^ (q / 2) := by
        rw [Real.mul_rpow (by positivity) hprev]
      _ = (delta ^ (-1 : ℝ) * t ^ (-D)) ^ (q / 2) *
          (M ^ 2) ^ (q / 2) * prev ^ (q / 2) := by
        rw [Real.mul_rpow (by positivity) (sq_nonneg M)]
      _ = (delta ^ (-1 : ℝ)) ^ (q / 2) * (t ^ (-D)) ^ (q / 2) *
          (M ^ 2) ^ (q / 2) * prev ^ (q / 2) := by
        rw [Real.mul_rpow (by positivity) (by positivity)]
      _ = delta ^ (-q / 2) * t ^ (-D * (q / 2)) * M ^ q * prev ^ (q / 2) := by
        rw [hdeltaPow, htPow, hMPow]
  have hden : (M * t) ^ q = M ^ q * t ^ q :=
    Real.mul_rpow hM.le ht.le
  have hMq : M ^ q ≠ 0 := (Real.rpow_pos_of_pos hM q).ne'
  have htq : t ^ q ≠ 0 := (Real.rpow_pos_of_pos ht q).ne'
  have heScale :
      t ^ (-D * (q / 2)) / t ^ q = t ^ (-e) := by
    rw [← Real.rpow_sub ht (-D * (q / 2)) q]
    congr 1
    dsimp [e]
    ring
  have htB : t ^ (-e) = B ^ (n + 2) := by
    dsimp [t, B]
    exact (Real.rpow_pow_comm (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (-e) (n + 2)).symm
  have hcoeff :
      C * (delta ^ (-1 : ℝ) * t ^ (-D) * M ^ 2 * prev) ^ (q / 2) /
          (M * t) ^ q =
        C0 * delta ^ (-q / 2) * B ^ n * prev ^ (q / 2) := by
    rw [hExpand, hden]
    calc
      C * (delta ^ (-q / 2) * t ^ (-D * (q / 2)) * M ^ q *
          prev ^ (q / 2)) / (M ^ q * t ^ q) =
        C * delta ^ (-q / 2) *
          (t ^ (-D * (q / 2)) / t ^ q) * prev ^ (q / 2) := by
        field_simp [hMq, htq]
      _ = C * delta ^ (-q / 2) * t ^ (-e) * prev ^ (q / 2) := by
        rw [heScale]
      _ = C0 * delta ^ (-q / 2) * B ^ n * prev ^ (q / 2) := by
        rw [htB, pow_add]
        dsimp [C0]
        ring
  have hcoefPos : 0 < (M * t) ^ q :=
    Real.rpow_pos_of_pos (mul_pos hM ht) q
  have hdiv :
      nextValue ≤
        C * (delta ^ (-1 : ℝ) * t ^ (-D) * M ^ 2 * prev) ^ (q / 2) /
          (M * t) ^ q := by
    apply (le_div_iff₀ hcoefPos).2
    simpa [t, mul_comm] using hstep
  calc
    nextValue ≤
        C * (delta ^ (-1 : ℝ) * t ^ (-D) * M ^ 2 * prev) ^ (q / 2) /
          (M * t) ^ q := hdiv
    _ = C0 * delta ^ (-q / 2) * B ^ n * prev ^ (q / 2) := hcoeff

end MathLeanDirichletHeatKernelBounds.Internal.Interior
