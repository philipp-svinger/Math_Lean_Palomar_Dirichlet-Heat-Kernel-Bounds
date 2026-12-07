/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.GeometricIteration

/-! Iteration of excess estimates at geometric scales. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

private theorem scale_pow_rpow (s β : ℝ) (hs : 0 ≤ s) (n : ℕ) :
    (s ^ n) ^ β = (s ^ β) ^ n := by
  calc
    (s ^ n) ^ β = s ^ ((n : ℝ) * β) := by
      rw [← Real.rpow_natCast, Real.rpow_mul hs]
    _ = s ^ (β * (n : ℝ)) := by rw [mul_comm]
    _ = (s ^ β) ^ n := by rw [Real.rpow_mul hs, Real.rpow_natCast]

/-- An excess recurrence on every geometric subscale yields the target power decay.
The constants are selected before the radius, forcing, perturbation and excess. -/
theorem geometricScaleIteration (A α β θ : ℝ) (hA : 0 < A)
    (hβ : 0 < β) (hα : β < α) (hθ : 1 < θ) :
    ∃ η₀ C : ℝ, 0 < η₀ ∧ 0 < C ∧
      ∀ (B R₀ : ℝ) (Φ : ℝ → ℝ) (η : ℝ),
        0 ≤ B → 0 < R₀ → 0 ≤ η → η ≤ η₀ →
        (∀ R, 0 < R → 0 ≤ Φ R) →
        (∀ R, 0 < R → R ≤ R₀ → ∀ m : ℕ,
          Φ ((θ⁻¹) ^ m * R) ≤
            A * ((θ⁻¹) ^ ((m : ℝ) * α) + η) * Φ R + B * R ^ β) →
        ∀ R, 0 < R → R ≤ R₀ → ∀ m : ℕ,
          Φ ((θ⁻¹) ^ m * R) ≤
            C * (Φ R / R ^ β + B) * ((θ⁻¹) ^ m * R) ^ β := by
  let r : ℝ := θ⁻¹
  have hr0 : 0 < r := inv_pos.mpr (by linarith)
  have hr1 : r < 1 := inv_lt_one_of_one_lt₀ hθ
  let γ : ℝ := (α + β) / 2
  have hβγ : β < γ := by dsimp [γ]; linarith
  have hγα : γ < α := by dsimp [γ]; linarith
  obtain ⟨k, hk⟩ := exists_geometric_block_gap θ α γ (2 * A + 1)
    hθ hγα (by positivity)
  have hkpos : 0 < k := by
    by_contra hn
    have hz : k = 0 := Nat.eq_zero_of_not_pos hn
    simp [hz] at hk
    linarith
  let s : ℝ := r ^ k
  let a : ℝ := s ^ γ
  let q : ℝ := s ^ β
  have hs0 : 0 < s := pow_pos hr0 _
  have hs1 : s < 1 := pow_lt_one₀ hr0.le hr1 hkpos.ne'
  have ha0 : 0 < a := Real.rpow_pos_of_pos hs0 _
  have hq0 : 0 < q := Real.rpow_pos_of_pos hs0 _
  have haq : a < q := Real.rpow_lt_rpow_of_exponent_gt hs0 hs1 hβγ
  have hq1 : q < 1 := Real.rpow_lt_one hs0.le hs1 hβ
  have hsa : s ^ α = r ^ ((k : ℝ) * α) := by
    rw [show s = r ^ (k : ℝ) by simp [s], Real.rpow_mul hr0.le]
  have hsg : a = r ^ ((k : ℝ) * γ) := by
    dsimp [a]
    rw [show s = r ^ (k : ℝ) by simp [s], Real.rpow_mul hr0.le]
  have hgap : 2 * A * s ^ α < a := by
    rw [hsa, hsg]
    have hp : 0 < r ^ ((k : ℝ) * α) := Real.rpow_pos_of_pos hr0 _
    dsimp [r] at hk ⊢
    nlinarith
  let η₀ : ℝ := s ^ α
  have hη₀ : 0 < η₀ := Real.rpow_pos_of_pos hs0 _
  have hη₀1 : η₀ ≤ 1 := (Real.rpow_le_one hs0.le hs1.le (by linarith : 0 ≤ α))
  let D : ℝ := 1 + (q - a)⁻¹
  have hD : 0 < D := by dsimp [D]; positivity
  let C : ℝ := (2 * A * D + 1) / q
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨η₀, C, hη₀, hC, ?_⟩
  intro B R₀ Φ η hB hR₀ hη hηle hΦ hrec R hR hRR₀ m
  let X : ℕ → ℝ := fun n => Φ (s ^ n * R)
  have hX : ∀ n, 0 ≤ X n := by
    intro n
    exact hΦ _ (mul_pos (pow_pos hs0 _) hR)
  have hstep : ∀ n, X (n + 1) ≤ a * X n + (B * R ^ β) * q ^ n := by
    intro n
    have hstart : 0 < s ^ n * R := mul_pos (pow_pos hs0 _) hR
    have hstart_le : s ^ n * R ≤ R₀ := by
      have hsnon : 0 ≤ s := hs0.le
      have hspow : s ^ n ≤ 1 := pow_le_one₀ hsnon hs1.le
      nlinarith [mul_le_mul_of_nonneg_right hspow hR.le]
    have hrec' := hrec (s ^ n * R) hstart hstart_le k
    have hcoef : A * (r ^ ((k : ℝ) * α) + η) ≤ a := by
      rw [← hsa]
      have := mul_le_mul_of_nonneg_left hηle hA.le
      nlinarith [hgap.le]
    have hpow : (s ^ n * R) ^ β = R ^ β * q ^ n := by
      rw [Real.mul_rpow (pow_nonneg hs0.le _) hR.le,
        scale_pow_rpow s β hs0.le n]
      dsimp [q]
      ring
    have htarget : r ^ k * (s ^ n * R) = s ^ (n + 1) * R := by
      simp only [s, pow_succ]
      ring
    change Φ (r ^ k * (s ^ n * R)) ≤ _ at hrec'
    rw [htarget, hpow] at hrec'
    dsimp [X]
    calc
      Φ (s ^ (n + 1) * R) ≤ A * (r ^ ((k : ℝ) * α) + η) * Φ (s ^ n * R) +
          B * (R ^ β * q ^ n) := hrec'
      _ ≤ a * Φ (s ^ n * R) + (B * R ^ β) * q ^ n := by
        have hh := mul_le_mul_of_nonneg_right hcoef (hX n)
        nlinarith
  have hblock := geometric_forcing_recurrence a q (B * R ^ β) X
    ha0.le haq hq1 (mul_nonneg hB (Real.rpow_pos_of_pos hR _).le) hX hstep
  let l := m / k
  let i := m % k
  have hi : i < k := Nat.mod_lt _ hkpos
  have hm : m = l * k + i := by
    simpa [l, i, Nat.mul_comm, Nat.add_comm] using (Nat.mod_add_div m k).symm
  have hri : 0 < r ^ i := pow_pos hr0 _
  have hri1 : r ^ i ≤ 1 := pow_le_one₀ hr0.le hr1.le
  have hriβ : (r ^ i) ^ β ≤ 1 := Real.rpow_le_one hri.le hri1 hβ.le
  have hsq : s ^ l * R ≤ R₀ := by
    have hspow : s ^ l ≤ 1 := pow_le_one₀ hs0.le hs1.le
    nlinarith [mul_le_mul_of_nonneg_right hspow hR.le]
  have hslpos : 0 < s ^ l * R := mul_pos (pow_pos hs0 _) hR
  have hrem := hrec (s ^ l * R) hslpos hsq i
  have hcoefrem : A * (r ^ ((i : ℝ) * α) + η) ≤ 2 * A := by
    have hp : r ^ ((i : ℝ) * α) ≤ 1 :=
      Real.rpow_le_one hr0.le hr1.le (mul_nonneg (Nat.cast_nonneg _) (by linarith))
    nlinarith [hη₀1]
  have hqpow : (s ^ l * R) ^ β = R ^ β * q ^ l := by
    rw [Real.mul_rpow (pow_nonneg hs0.le _) hR.le,
      scale_pow_rpow s β hs0.le l]
    dsimp [q]
    ring
  have hbound : Φ (r ^ i * (s ^ l * R)) ≤
      (2 * A * D + 1) * q ^ l * (Φ R + B * R ^ β) := by
    have hbl : X l ≤ D * q ^ l * (Φ R + B * R ^ β) := by
      simpa [X, D] using hblock l
    have hh := mul_le_mul_of_nonneg_left hbl (by positivity : 0 ≤ 2 * A)
    have hco := mul_le_mul_of_nonneg_right hcoefrem (hX l)
    rw [hqpow] at hrem
    calc
      Φ (r ^ i * (s ^ l * R)) ≤ A * (r ^ ((i : ℝ) * α) + η) * X l +
          B * (R ^ β * q ^ l) := hrem
      _ ≤ 2 * A * X l + B * R ^ β * q ^ l := by nlinarith only [hco]
      _ ≤ (2 * A * D + 1) * q ^ l * (Φ R + B * R ^ β) := by
        have hnon : 0 ≤ q ^ l := pow_nonneg hq0.le _
        have hbr : 0 ≤ B * R ^ β := mul_nonneg hB (Real.rpow_pos_of_pos hR _).le
        nlinarith only [hh, mul_nonneg hnon (hΦ R hR)]
  have hscale : r ^ m = r ^ i * s ^ l := by
    rw [hm]
    simp only [s, pow_add, pow_mul]
    ring
  have hqscale : q * q ^ l ≤ (r ^ m) ^ β := by
    rw [hscale, Real.mul_rpow hri.le (pow_nonneg hs0.le _)]
    have hi_le : (r ^ k) ^ β ≤ (r ^ i) ^ β := by
      apply Real.rpow_le_rpow (pow_nonneg hr0.le _) (by
        exact pow_le_pow_of_le_one hr0.le hr1.le (Nat.le_of_lt hi)) hβ.le
    have hsqpow : (s ^ l) ^ β = q ^ l := scale_pow_rpow s β hs0.le l
    rw [hsqpow]
    exact mul_le_mul_of_nonneg_right hi_le (pow_nonneg hq0.le _)
  have htarget : r ^ m * R = r ^ i * (s ^ l * R) := by rw [hscale]; ring
  rw [show (θ⁻¹) ^ m * R = r ^ m * R by rfl, htarget]
  calc
    Φ (r ^ i * (s ^ l * R)) ≤
        (2 * A * D + 1) * q ^ l * (Φ R + B * R ^ β) := hbound
    _ ≤ C * (Φ R / R ^ β + B) * (r ^ i * (s ^ l * R)) ^ β := by
      have hRβ : 0 < R ^ β := Real.rpow_pos_of_pos hR _
      have hdata : 0 ≤ Φ R + B * R ^ β := add_nonneg (hΦ R hR) (mul_nonneg hB hRβ.le)
      have hfactor : Φ R / R ^ β + B = (Φ R + B * R ^ β) / R ^ β := by
        field_simp
      rw [← htarget, Real.mul_rpow (pow_nonneg hr0.le _) hR.le, hfactor]
      have hCeq : C * q = 2 * A * D + 1 := by
        dsimp [C]
        exact div_mul_cancel₀ _ (ne_of_gt hq0)
      have hCQ : (2 * A * D + 1) * q ^ l ≤ C * (r ^ m) ^ β := by
        calc
          (2 * A * D + 1) * q ^ l = C * (q * q ^ l) := by rw [← hCeq]; ring
          _ ≤ C * (r ^ m) ^ β := mul_le_mul_of_nonneg_left hqscale hC.le
      have hh := mul_le_mul_of_nonneg_right hCQ hdata
      have hfinal : C * ((Φ R + B * R ^ β) / R ^ β) *
          ((r ^ m) ^ β * R ^ β) = C * (r ^ m) ^ β * (Φ R + B * R ^ β) := by
        field_simp
      rw [hfinal]
      exact hh

end MathLeanDirichletHeatKernelBounds.Internal
