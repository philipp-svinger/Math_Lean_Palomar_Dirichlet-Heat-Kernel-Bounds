/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.InterpolationIteration
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Normed.Operator.LinearIsometry
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A generic first-difference estimate from a second-difference estimate
along an isometric additive action. The proof is an elementary dyadic
iteration; it does not assume a Besov norm equivalence. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

private theorem norm_dyadic_smul_rpow
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (β : ℝ) (n : ℕ) (h : G) :
    ‖(2 : ℝ) ^ n • h‖ ^ β = ‖h‖ ^ β * ((2 : ℝ) ^ β) ^ n := by
  have hnorm : ‖(2 : ℝ) ^ n • h‖ = (2 : ℝ) ^ n * ‖h‖ := by
    rw [norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) n)]
  calc
    ‖(2 : ℝ) ^ n • h‖ ^ β = ((2 : ℝ) ^ n * ‖h‖) ^ β := by rw [hnorm]
    _ = ((2 : ℝ) ^ n) ^ β * ‖h‖ ^ β :=
      Real.mul_rpow (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) n) (norm_nonneg h)
    _ = ((2 : ℝ) ^ β) ^ n * ‖h‖ ^ β := by
      rw [← Real.rpow_pow_comm (by norm_num : (0 : ℝ) ≤ 2) β n]
    _ = ‖h‖ ^ β * ((2 : ℝ) ^ β) ^ n := by ring

/-- For an isometric additive action, a bounded second difference of order
`β` controls the first difference of the same order. The displayed constant
is selected from `β` and `r0` alone, before the action, vector, bound, or shift.
The bounded backward iteration is the existing scalar lemma; its recurrence
is derived below from the actual action identity. -/
theorem dyadic_first_difference_gain
    (β r0 : ℝ) (hβ0 : 0 < β) (hβ1 : β < 1) (hr0 : 0 < r0)
    {G E : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ∃ C : ℝ, 0 < C ∧
      ∀ (T : G → E →ₗᵢ[ℝ] E),
        T 0 = (LinearIsometry.id : E →ₗᵢ[ℝ] E) →
        (∀ h k, T (h + k) = (T h).comp (T k)) →
        ∀ (f : E) (M : ℝ), 0 ≤ M →
          (∀ h, 0 < ‖h‖ → ‖h‖ < r0 →
            ‖T ((2 : ℝ) • h) f - (2 : ℝ) • T h f + f‖ ≤ M * ‖h‖ ^ β) →
          ∀ h, ‖T h f - f‖ ≤ C * (M + ‖f‖) * ‖h‖ ^ β := by
  let a : ℝ := (2 : ℝ) ^ β
  let C : ℝ := (1 + 4 * r0 ^ (-β)) / (1 - (1 / 2) * a)
  have ha : 1 ≤ a := by
    dsimp [a]
    exact Real.one_le_rpow (by norm_num : (1 : ℝ) ≤ 2) hβ0.le
  have ha_lt : a < 2 := by
    dsimp [a]
    calc
      (2 : ℝ) ^ β < (2 : ℝ) ^ (1 : ℝ) :=
        Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hβ1
      _ = 2 := by rw [Real.rpow_one]
  have hcontract : (1 / 2 : ℝ) * a < 1 := by nlinarith [ha_lt]
  have hden : 0 < 1 - (1 / 2 : ℝ) * a := by linarith
  have hr0pow : 0 < r0 ^ (-β) := Real.rpow_pos_of_pos hr0 _
  have hC : 0 < C := by
    dsimp [C]
    exact div_pos (by positivity) hden
  refine ⟨C, hC, ?_⟩
  intro T hT0 hTadd f M hM hsecond h
  by_cases hh : h = 0
  · subst h
    simp [hT0, hβ0.ne']
  let D : G → E := fun k => T k f - f
  let S : G → E := fun k =>
    T ((2 : ℝ) • k) f - (2 : ℝ) • T k f + f
  let Mstar : ℝ := M + 4 * ‖f‖ * r0 ^ (-β)
  have hMstar_nonneg : 0 ≤ Mstar := by
    dsimp [Mstar]
    positivity
  have hMstar_ge_M : M ≤ Mstar := by
    dsimp [Mstar]
    exact le_add_of_nonneg_right (by positivity)
  have hSbound (k : G) : ‖S k‖ ≤ 4 * ‖f‖ := by
    dsimp [S]
    calc
      _ ≤ ‖T ((2 : ℝ) • k) f - (2 : ℝ) • T k f‖ + ‖f‖ := norm_add_le _ _
      _ ≤ (‖T ((2 : ℝ) • k) f‖ + ‖(2 : ℝ) • T k f‖) + ‖f‖ :=
        add_le_add (norm_sub_le _ _) le_rfl
      _ = 4 * ‖f‖ := by
        rw [(T ((2 : ℝ) • k)).norm_map f, norm_smul, (T k).norm_map f]
        norm_num [Real.norm_eq_abs]; ring
  have hSglobal : ∀ k, ‖S k‖ ≤ Mstar * ‖k‖ ^ β := by
    intro k
    by_cases hk0 : k = 0
    · subst k
      simp [S, hT0, hβ0.ne', two_smul]
    have hkpos : 0 < ‖k‖ := norm_pos_iff.mpr hk0
    by_cases hkr : ‖k‖ < r0
    · have hs := hsecond k hkpos hkr
      have hpow : 0 ≤ ‖k‖ ^ β := Real.rpow_nonneg (norm_nonneg k) β
      exact le_trans hs (mul_le_mul_of_nonneg_right hMstar_ge_M hpow)
    have hrk : r0 ≤ ‖k‖ := le_of_not_gt hkr
    have hpowMono : r0 ^ β ≤ ‖k‖ ^ β := Real.rpow_le_rpow hr0.le hrk hβ0.le
    have hcancel : r0 ^ (-β) * r0 ^ β = 1 := by
      rw [← Real.rpow_add hr0]
      simp
    have hprod : 1 ≤ r0 ^ (-β) * ‖k‖ ^ β := by
      rw [← hcancel]
      exact mul_le_mul_of_nonneg_left hpowMono (Real.rpow_nonneg hr0.le _)
    have htail : 4 * ‖f‖ ≤ 4 * ‖f‖ * (r0 ^ (-β) * ‖k‖ ^ β) := by
      nlinarith [mul_nonneg
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (norm_nonneg f))
        (sub_nonneg.mpr hprod)]
    have hMstarTerm : 4 * ‖f‖ * r0 ^ (-β) ≤ Mstar := by
      dsimp [Mstar]
      nlinarith [hM]
    calc
      ‖S k‖ ≤ 4 * ‖f‖ := hSbound k
      _ ≤ 4 * ‖f‖ * (r0 ^ (-β) * ‖k‖ ^ β) := htail
      _ = (4 * ‖f‖ * r0 ^ (-β)) * ‖k‖ ^ β := by ring
      _ ≤ Mstar * ‖k‖ ^ β :=
        mul_le_mul_of_nonneg_right hMstarTerm (Real.rpow_nonneg (norm_nonneg k) β)
  have hTdouble (k : G) :
      T ((2 : ℝ) • k) = (T k).comp (T k) := by
    calc
      T ((2 : ℝ) • k) = T (k + k) := by rw [two_smul]
      _ = (T k).comp (T k) := hTadd k k
  have hTdoubleApply (k : G) :
      T ((2 : ℝ) • k) f = T k (T k f) := by
    simpa using congrArg (fun A : E →ₗᵢ[ℝ] E => A f) (hTdouble k)
  have hidentity (k : G) :
      (2 : ℝ) • D k = D ((2 : ℝ) • k) - S k := by
    simp only [D, S, smul_sub, two_smul]
    abel
  have hrec (k : G) :
      ‖D k‖ ≤ (1 / 2) * ‖D ((2 : ℝ) • k)‖ +
        (1 / 2) * Mstar * ‖k‖ ^ β := by
    have hnormIdentity :
        2 * ‖D k‖ = ‖D ((2 : ℝ) • k) - S k‖ := by
      rw [← hidentity k, norm_smul, Real.norm_eq_abs,
        abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have htriangle := norm_sub_le (D ((2 : ℝ) • k)) (S k)
    have hsecondGlobal := hSglobal k
    nlinarith [hnormIdentity, htriangle, hsecondGlobal]
  have hsucc (n : ℕ) :
      (2 : ℝ) • ((2 : ℝ) ^ n • h) = (2 : ℝ) ^ (n + 1) • h := by
    rw [smul_smul, pow_succ]
    congr 1
    ring
  let X : ℕ → ℝ := fun n => ‖D ((2 : ℝ) ^ n • h)‖
  let err : ℝ := (1 / 2) * Mstar * ‖h‖ ^ β
  have herr : 0 ≤ err := by
    dsimp [err]
    exact mul_nonneg (mul_nonneg (by norm_num) hMstar_nonneg)
      (Real.rpow_nonneg (norm_nonneg h) β)
  have hstep : ∀ n, X n ≤ (1 / 2) * X (n + 1) + err * a ^ n + 0 := by
    intro n
    have hn := hrec ((2 : ℝ) ^ n • h)
    rw [hsucc n, norm_dyadic_smul_rpow β n h] at hn
    dsimp [X, err, a]
    nlinarith [hn]
  have hX : ∀ n, 0 ≤ X n := fun n => norm_nonneg _
  have hbound : ∀ n, X n ≤ 2 * ‖f‖ := by
    intro n
    dsimp [X, D]
    calc
      ‖T ((2 : ℝ) ^ n • h) f - f‖ ≤
          ‖T ((2 : ℝ) ^ n • h) f‖ + ‖f‖ := norm_sub_le _ _
      _ = 2 * ‖f‖ := by
        rw [(T ((2 : ℝ) ^ n • h)).norm_map f]
        ring
  have hterminal : 0 ≤ 2 * ‖f‖ := by positivity
  have hiter := geometric_growth_backward
    (η := (1 / 2 : ℝ)) (a := a) (E := err) (B := 0) (M := 2 * ‖f‖) X
    (by norm_num) ha hcontract herr (by norm_num) hterminal hX hbound hstep
  have hinitial : ‖D h‖ ≤ err / (1 - (1 / 2 : ℝ) * a) := by
    simpa [X, D] using hiter
  have hMstarBound :
      Mstar ≤ (1 + 4 * r0 ^ (-β)) * (M + ‖f‖) := by
    have hc : 0 ≤ r0 ^ (-β) := (Real.rpow_nonneg hr0.le _)
    dsimp [Mstar]
    nlinarith [mul_nonneg hc hM, norm_nonneg f]
  have hpowh : 0 ≤ ‖h‖ ^ β := Real.rpow_nonneg (norm_nonneg h) β
  have herrBound :
      err ≤ (1 + 4 * r0 ^ (-β)) * (M + ‖f‖) * ‖h‖ ^ β := by
    change (1 / 2) * Mstar * ‖h‖ ^ β ≤
      (1 + 4 * r0 ^ (-β)) * (M + ‖f‖) * ‖h‖ ^ β
    have hscaled := mul_le_mul_of_nonneg_right hMstarBound hpowh
    nlinarith [mul_nonneg hMstar_nonneg hpowh, hscaled]
  have hquot := div_le_div_of_nonneg_right herrBound hden.le
  calc
    ‖T h f - f‖ = ‖D h‖ := by rfl
    _ ≤ err / (1 - (1 / 2 : ℝ) * a) := hinitial
    _ ≤ ((1 + 4 * r0 ^ (-β)) * (M + ‖f‖) * ‖h‖ ^ β) /
        (1 - (1 / 2 : ℝ) * a) := hquot
    _ = C * (M + ‖f‖) * ‖h‖ ^ β := by
      dsimp [C]
      ring

end MathLeanDirichletHeatKernelBounds.Internal
