/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Real-power algebra in the L¹-data replacement energy estimate. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications

/-- Converting the square energy estimate to its linear data budget
retains the unperturbed forcing and exterior scales. -/
theorem frozen_l1_budget_of_local_terms
    {s σ k n C B : ℝ} (hσ : 0 ≤ σ) (hC : 0 < C) (hB : 0 ≤ B) :
    ∃ C' : ℝ, 0 < C' ∧
      ∀ R A E Enear Emean U H F : ℝ, 0 < R → R ≤ 1 →
        0 ≤ A → 0 ≤ E → 0 ≤ U → 0 ≤ H → 0 ≤ F →
        let S := R ^ (2 * s) * (H + R ^ (-k) * F)
        Enear ≤ B * R ^ n * (U + S) ^ 2 →
        Emean ≤ B * R ^ (2 * s) * (U + S) ^ 2 →
        A ^ 2 + E ≤ C * (R ^ (2 * σ) * Enear + R ^ (n - 2 * s + 2 * σ) * Emean +
          R ^ (n + 4 * s) * H ^ 2 + R ^ (n + 4 * s - 2 * k) * F ^ 2) →
        A + E ^ (1 / 2 : ℝ) ≤ C' * (R ^ (σ + n / 2) * U +
          R ^ (n / 2 + 2 * s) * (H + R ^ (-k) * F)) := by
  let D := 2 * C * (2 * B + 2)
  have hD : 0 < D := by dsimp only [D]; positivity
  refine ⟨Real.sqrt D, Real.sqrt_pos.2 hD, ?_⟩
  intro R A E Enear Emean U H F hR hR₁ hA hE hU hH hF S hNear hMean hEstimate
  let P := R ^ (σ + n / 2)
  let Q := R ^ (n / 2 + 2 * s)
  let G := H + R ^ (-k) * F
  let W := P * U + Q * G
  have hP : 0 ≤ P := by dsimp only [P]; positivity
  have hQ : 0 ≤ Q := by dsimp only [Q]; positivity
  have hG : 0 ≤ G := by dsimp only [G]; positivity
  have hS : 0 ≤ S := by dsimp only [S]; positivity
  have hW : 0 ≤ W := by dsimp only [W]; positivity
  have hPH : P * (U + S) ≤ W := by
    have hPQ : P * R ^ (2 * s) ≤ Q := by
      calc
        _ = R ^ σ * Q := by
          dsimp only [P, Q]
          rw [← Real.rpow_add hR, ← Real.rpow_add hR]
          congr 1
          ring
        _ ≤ _ := (mul_le_mul_of_nonneg_right (Real.rpow_le_one hR.le hR₁ hσ) hQ).trans_eq
          (one_mul _)
    calc
      _ = P * U + (P * R ^ (2 * s)) * G := by dsimp only [S, G]; ring
      _ ≤ W := add_le_add le_rfl (mul_le_mul_of_nonneg_right hPQ hG)
  have hPHsq := pow_le_pow_left₀ (mul_nonneg hP (add_nonneg hU hS)) hPH 2
  have hHH : Q * H ≤ W := by
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
      (mul_nonneg (Real.rpow_nonneg hR.le _) hF)) hQ).trans
      (le_add_of_nonneg_left (mul_nonneg hP hU))
  have hFF : Q * (R ^ (-k) * F) ≤ W := by
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hH) hQ).trans
      (le_add_of_nonneg_left (mul_nonneg hP hU))
  have hpow₂ (a : ℝ) : (R ^ a) ^ 2 = R ^ (2 * a) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hR.le]
    push_cast
    congr 1
    ring
  have hNear' : R ^ (2 * σ) * Enear ≤ B * W ^ 2 := by
    calc
      _ ≤ R ^ (2 * σ) * (B * R ^ n * (U + S) ^ 2) :=
        mul_le_mul_of_nonneg_left hNear (Real.rpow_nonneg hR.le _)
      _ = B * (P * (U + S)) ^ 2 := by
        dsimp only [P]
        rw [mul_pow, hpow₂]
        have hh : R ^ (2 * σ) * R ^ n = R ^ (2 * (σ + n / 2)) := by
          rw [← Real.rpow_add hR]
          congr 1
          ring
        calc
          _ = B * (R ^ (2 * σ) * R ^ n) * (U + S) ^ 2 := by ring
          _ = _ := by rw [hh]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hPHsq hB
  have hMean' : R ^ (n - 2 * s + 2 * σ) * Emean ≤ B * W ^ 2 := by
    calc
      _ ≤ R ^ (n - 2 * s + 2 * σ) * (B * R ^ (2 * s) * (U + S) ^ 2) :=
        mul_le_mul_of_nonneg_left hMean (Real.rpow_nonneg hR.le _)
      _ = B * (P * (U + S)) ^ 2 := by
        dsimp only [P]
        rw [mul_pow, hpow₂]
        have hh : R ^ (n - 2 * s + 2 * σ) * R ^ (2 * s) = R ^ (2 * (σ + n / 2)) := by
          rw [← Real.rpow_add hR]
          congr 1
          ring
        calc
          _ = B * (R ^ (n - 2 * s + 2 * σ) * R ^ (2 * s)) * (U + S) ^ 2 := by ring
          _ = _ := by rw [hh]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hPHsq hB
  have hH' : R ^ (n + 4 * s) * H ^ 2 ≤ W ^ 2 := by
    have h := pow_le_pow_left₀ (mul_nonneg hQ hH) hHH 2
    rw [mul_pow, show Q ^ 2 = R ^ (n + 4 * s) from (hpow₂ _).trans (by congr 1; ring)] at h
    exact h
  have hF' : R ^ (n + 4 * s - 2 * k) * F ^ 2 ≤ W ^ 2 := by
    have h := pow_le_pow_left₀ (mul_nonneg hQ (mul_nonneg (Real.rpow_nonneg hR.le _) hF)) hFF 2
    have hh : Q * (R ^ (-k) * F) = R ^ (n / 2 + 2 * s - k) * F := by
      dsimp only [Q]
      rw [← mul_assoc, ← Real.rpow_add hR]
      rfl
    rw [hh, mul_pow, hpow₂, show 2 * (n / 2 + 2 * s - k) = n + 4 * s - 2 * k by ring] at h
    exact h
  have hE' : A ^ 2 + E ≤ C * ((2 * B + 2) * W ^ 2) := by
    refine hEstimate.trans (mul_le_mul_of_nonneg_left ?_ hC.le)
    nlinarith only [hNear', hMean', hH', hF']
  have hsq : (A + Real.sqrt E) ^ 2 ≤ (Real.sqrt D * W) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hD.le]
    dsimp only [D]
    nlinarith only [sq_nonneg (A - Real.sqrt E), Real.sq_sqrt hE, hE']
  simpa only [Real.sqrt_eq_rpow] using (le_of_sq_le_sq hsq
    (mul_nonneg (Real.sqrt_nonneg _) hW))

end MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications
