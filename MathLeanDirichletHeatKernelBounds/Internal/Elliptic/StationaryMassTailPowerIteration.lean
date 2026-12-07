/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.ExcessIteration

/-! All-radius power iteration for the stationary mass-tail excess. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

/-- An excess recurrence on sufficiently small radius fractions gives the
all-radius power from the larger scale. -/
theorem stationary_excess_power_iteration_exists {A α β θ Q : ℝ}
    (_hA : 0 < A) (hβ : 0 < β) (hGap : β < α) (hθ : 1 < θ) (hQ : 0 < Q) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (B R₀ : ℝ) (Φ : ℝ → ℝ), 0 ≤ B → 0 < R₀ →
        (∀ R : ℝ, 0 < R → 0 ≤ Φ R) →
        (∀ r R : ℝ, 0 < r → r ≤ R → Φ r ≤ Q * Φ R) →
        (∀ r R : ℝ, 0 < r → 0 < R → R ≤ R₀ → r ≤ R / θ →
          Φ r ≤ A * (r / R) ^ α * Φ R + B * R ^ β) →
        ∀ r R : ℝ, 0 < r → r ≤ R → R ≤ R₀ →
          Φ r ≤ C * (Φ R / R ^ β + B) * r ^ β := by
  have hθ₀ : 0 < θ := zero_lt_one.trans hθ
  let q := θ⁻¹
  have hq : 0 < q := inv_pos.mpr hθ₀
  have hq₁ : q < 1 := inv_lt_one_of_one_lt₀ hθ
  let A' := max 1 A
  have hA' : 0 < A' := one_pos.trans_le (le_max_left _ _)
  have hAA' : A ≤ A' := le_max_right _ _
  obtain ⟨η, P, hη, hP, hIter⟩ := geometricScaleIteration A' α β θ hA' hβ hGap hθ
  refine ⟨Q * P * θ ^ β, by positivity, ?_⟩
  intro B R₀ Φ hB hR₀ hPos hMono hRec r R hr hrR hRR₀
  have hStep (L : ℝ) (hL : 0 < L) (hLR₀ : L ≤ R₀) (m : ℕ) :
      Φ (q ^ m * L) ≤ A' * (q ^ ((m : ℝ) * α) + 0) * Φ L + B * L ^ β := by
    cases m with
    | zero =>
      simp only [pow_zero, Nat.cast_zero, zero_mul, Real.rpow_zero, add_zero, mul_one, one_mul]
      exact (le_mul_of_one_le_left (hPos L hL) (le_max_left _ _)).trans
        (le_add_of_nonneg_right (mul_nonneg hB (Real.rpow_nonneg hL.le _)))
    | succ n =>
      have hLq : 0 < q ^ (n + 1) * L := mul_pos (pow_pos hq _) hL
      have hFit : q ^ (n + 1) * L ≤ L / θ := by
        have hqn := pow_le_one₀ hq.le hq₁.le (n := n)
        have hqStep : q ^ (n + 1) ≤ q := by
          rw [pow_succ]
          exact mul_le_of_le_one_left hq.le hqn
        have h := mul_le_mul_of_nonneg_right hqStep hL.le
        simpa only [q, div_eq_inv_mul] using h
      have hRatio : q ^ (n + 1) * L / L = q ^ (n + 1) := mul_div_cancel_right₀ _ hL.ne'
      have hPower : (q ^ (n + 1)) ^ α = q ^ (((n + 1 : ℕ) : ℝ) * α) := by
        rw [← Real.rpow_natCast, Real.rpow_mul hq.le]
      have h := hRec _ L hLq hL hLR₀ hFit
      rw [hRatio, hPower] at h
      simp only [add_zero]
      exact h.trans (add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        hAA' (Real.rpow_nonneg hq.le _)) (hPos L hL)) le_rfl)
  have hR : 0 < R := hr.trans_le hrR
  obtain ⟨n, hnLo, hnUp⟩ := exists_nat_pow_near_of_lt_one (div_pos hr hR)
    ((div_le_one hR).mpr hrR) hq hq₁
  have hUpper : r ≤ q ^ n * R := (div_le_iff₀ hR).1 hnUp
  have hLower : q ^ n * R ≤ θ * r := by
    have h := (lt_div_iff₀ hR).1 hnLo
    rw [pow_succ, mul_right_comm] at h
    have h' := mul_lt_mul_of_pos_left h hθ₀
    have hEq : θ * (q ^ n * R * q) = q ^ n * R := by
      rw [mul_comm θ, mul_assoc, show q * θ = 1 from inv_mul_cancel₀ hθ₀.ne', mul_one]
    rw [hEq] at h'
    exact h'.le
  have hPower : (q ^ n * R) ^ β ≤ θ ^ β * r ^ β := by
    rw [← Real.mul_rpow hθ₀.le hr.le]
    exact Real.rpow_le_rpow (mul_nonneg (pow_nonneg hq.le _) hR.le) hLower hβ.le
  have hBudget : 0 ≤ Φ R / R ^ β + B := add_nonneg
    (div_nonneg (hPos R hR) (Real.rpow_nonneg hR.le _)) hB
  have hd := hIter B R₀ Φ 0 hB hR₀ le_rfl hη.le hPos hStep R hR hRR₀ n
  calc
    _ ≤ Q * Φ (q ^ n * R) := hMono r (q ^ n * R) hr hUpper
    _ ≤ Q * (P * (Φ R / R ^ β + B) * (q ^ n * R) ^ β) :=
      mul_le_mul_of_nonneg_left hd hQ.le
    _ ≤ Q * (P * (Φ R / R ^ β + B) * (θ ^ β * r ^ β)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hPower (mul_nonneg hP.le hBudget)) hQ.le
    _ = _ := by ring

/-- The boundary iteration with the actual volume-tail comparison. -/
theorem stationary_mass_tail_power_iteration_exists {A α β : ℝ}
    (hA : 0 < A) (hβ : 0 < β) (hGap : β < α) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (B R₀ : ℝ) (Φ : ℝ → ℝ), 0 ≤ B → 0 < R₀ →
        (∀ R : ℝ, 0 < R → 0 ≤ Φ R) →
        (∀ r R : ℝ, 0 < r → r ≤ R → Φ r ≤ 2 * Φ R) →
        (∀ r R : ℝ, 0 < r → 0 < R → R ≤ R₀ → r ≤ R / 256 →
          Φ r ≤ A * (r / R) ^ α * Φ R + B * R ^ β) →
        ∀ r R : ℝ, 0 < r → r ≤ R → R ≤ R₀ →
          Φ r ≤ C * (Φ R / R ^ β + B) * r ^ β :=
  stationary_excess_power_iteration_exists (θ := 256) (Q := 2) hA hβ hGap (by norm_num)
    (by norm_num)

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic
