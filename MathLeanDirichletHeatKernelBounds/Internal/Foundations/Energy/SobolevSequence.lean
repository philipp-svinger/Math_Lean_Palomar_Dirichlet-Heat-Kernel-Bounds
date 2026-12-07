/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import Mathlib.Analysis.MeanInequalities

/-! The numerical sequence estimate in the fractional Sobolev level-set argument. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

/-- A weighted Young estimate with a coefficient small enough for a dyadic shift. -/
theorem sobolevSequence_young {δ x y : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1)
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x ^ δ * y ^ (1 - δ) ≤ x / 8 +
      8 ^ (δ / (1 - δ)) * y := by
  let p := 1 - δ
  have hp : 0 < p := by dsimp [p]; linarith
  have h8 : (0 : ℝ) < 8 := by norm_num
  have hC : (0 : ℝ) < 8 ^ (δ / p) := Real.rpow_pos_of_pos h8 _
  have h := Real.geom_mean_le_arith_mean2_weighted hδ.le hp.le
    (div_nonneg hx (by norm_num : (0 : ℝ) ≤ 8))
    (mul_nonneg hC.le hy) (by dsimp [p]; ring : δ + p = 1)
  have hscale : (x / 8) ^ δ * (8 ^ (δ / p) * y) ^ p = x ^ δ * y ^ p := by
    rw [Real.div_rpow hx h8.le, Real.mul_rpow hC.le hy,
      ← Real.rpow_mul h8.le, div_mul_cancel₀ _ hp.ne']
    field_simp
  rw [hscale] at h
  dsimp [p] at h ⊢
  calc
    _ ≤ δ * (x / 8) + (1 - δ) * (8 ^ (δ / (1 - δ)) * y) := h
    _ ≤ x / 8 + 8 ^ (δ / (1 - δ)) * y := by
      apply add_le_add
      · exact mul_le_of_le_one_left (div_nonneg hx (by norm_num)) hδ1.le
      · exact mul_le_of_le_one_left (mul_nonneg (Real.rpow_nonneg (by norm_num) _) hy) (by linarith)

/-- The level at the next index is controlled by a small fraction of the
current level and its interaction term. -/
theorem sobolevSequence_step {δ a b : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hba : b ≤ a) :
    b ^ (1 - δ) ≤ a ^ (1 - δ) / 8 +
      8 ^ (δ / (1 - δ)) * (b * a ^ (-δ)) := by
  by_cases ha0 : a = 0
  · have hb0 : b = 0 := le_antisymm (ha0 ▸ hba) hb
    simp [ha0, hb0, Real.zero_rpow (by linarith : 1 - δ ≠ 0)]
  have ha' : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
  let p := 1 - δ
  have hp : 0 < p := by dsimp [p]; linarith
  have h := sobolevSequence_young (x := a ^ p) (y := b * a ^ (-δ)) hδ hδ1
    (Real.rpow_nonneg ha p) (mul_nonneg hb (Real.rpow_nonneg ha (-δ)))
  have hid : (a ^ p) ^ δ * (b * a ^ (-δ)) ^ p = b ^ p := by
    rw [← Real.rpow_mul ha, Real.mul_rpow hb (Real.rpow_nonneg ha _),
      ← Real.rpow_mul ha]
    have he : p * δ + -δ * p = 0 := by ring
    calc
      a ^ (p * δ) * (b ^ p * a ^ (-δ * p)) =
          b ^ p * (a ^ (p * δ) * a ^ (-δ * p)) := by ring
      _ = b ^ p * a ^ (p * δ + -δ * p) := by rw [Real.rpow_add ha']
      _ = b ^ p := by rw [he]; simp
  rw [hid] at h
  simpa only [p] using h

/-- Finite telescoping with its lower endpoint retained. -/
theorem sobolevSequence_finite_algebra (w r : ℕ → ℝ) (C : ℝ)
    (hstep : ∀ n, w (n + 1) ≤ w n / 2 + 4 * C * r n) (n : ℕ) :
    (∑ j ∈ Finset.range (n + 1), w j) + w n ≤
      2 * w 0 + 8 * C * ∑ j ∈ Finset.range n, r j := by
  induction n with
  | zero => simp [two_mul]
  | succ n ih =>
      simp only [Finset.sum_range_succ]
      rw [Finset.sum_range_succ] at ih
      have hs := hstep n
      nlinarith [ih]

/-- A dyadically weighted version of the one-step estimate. -/
theorem sobolevSequence_weighted_step {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1)
    (a : ℤ → ℝ) (ha : ∀ k, 0 ≤ a k) (hmono : ∀ k, a (k + 1) ≤ a k)
    (k : ℤ) :
    (4 : ℝ) ^ (k + 1) * (a (k + 1)) ^ (1 - δ) ≤
      ((4 : ℝ) ^ k * (a k) ^ (1 - δ)) / 2 +
        4 * 8 ^ (δ / (1 - δ)) *
          ((4 : ℝ) ^ k * (a (k + 1) * a k ^ (-δ))) := by
  have h := sobolevSequence_step hδ hδ1 (ha k) (ha (k + 1)) (hmono k)
  have h4 : 0 ≤ (4 : ℝ) ^ (k + 1) := by positivity
  have hw := mul_le_mul_of_nonneg_left h h4
  rw [zpow_add_one₀ (by norm_num : (4 : ℝ) ≠ 0)] at hw ⊢
  nlinarith [hw]

/-- Finite truncation of a decreasing sequence, with the lower-index remainder. -/
theorem sobolevSequence_finite {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1)
    (a : ℤ → ℝ) (ha : ∀ k, 0 ≤ a k) (hmono : ∀ k, a (k + 1) ≤ a k)
    (l : ℤ) (n : ℕ) :
    (∑ j ∈ Finset.range (n + 1),
      (4 : ℝ) ^ (l + (j : ℤ)) * (a (l + (j : ℤ))) ^ (1 - δ)) +
      (4 : ℝ) ^ (l + (n : ℤ)) * (a (l + (n : ℤ))) ^ (1 - δ) ≤
      2 * ((4 : ℝ) ^ l * (a l) ^ (1 - δ)) +
      8 * 8 ^ (δ / (1 - δ)) *
        ∑ j ∈ Finset.range n,
          (4 : ℝ) ^ (l + (j : ℤ)) *
            (a (l + (j : ℤ) + 1) * a (l + (j : ℤ)) ^ (-δ)) := by
  let w (j : ℕ) : ℝ :=
    (4 : ℝ) ^ (l + (j : ℤ)) * (a (l + (j : ℤ))) ^ (1 - δ)
  let r (j : ℕ) : ℝ :=
    (4 : ℝ) ^ (l + (j : ℤ)) *
      (a (l + (j : ℤ) + 1) * a (l + (j : ℤ)) ^ (-δ))
  have hs : ∀ j, w (j + 1) ≤ w j / 2 + 4 * 8 ^ (δ / (1 - δ)) * r j := by
    intro j
    simpa only [w, r, Nat.cast_add, Nat.cast_one, Int.cast_add, Int.cast_one,
      add_assoc] using sobolevSequence_weighted_step hδ hδ1 a ha hmono
        (l + (j : ℤ))
  simpa only [w, r, Nat.cast_zero, add_zero] using
    sobolevSequence_finite_algebra w r (8 ^ (δ / (1 - δ))) hs n

/-- Summing an integer-indexed recurrence after both real series are known to
converge. The shift is a genuine reindexing of the integer series. -/
theorem sobolevSequence_tsum_algebra (w r : ℤ → ℝ) (C : ℝ)
    (hw : Summable w) (hr : Summable r)
    (hstep : ∀ k, w (k + 1) ≤ w k / 2 + 4 * C * r k) :
    (∑' k : ℤ, w k) ≤ 8 * C * ∑' k : ℤ, r k := by
  have hleft : Summable (fun k : ℤ => w (k + 1)) :=
    hw.comp_injective (Equiv.addRight (1 : ℤ)).injective
  have hright₀ := (hw.mul_right (1 / 2)).add (hr.mul_left (4 * C))
  have hright : Summable (fun k : ℤ => w k / 2 + 4 * C * r k) := by
    have heq : (fun k : ℤ => w k / 2 + 4 * C * r k) =
        (fun k : ℤ => w k * (1 / 2) + 4 * C * r k) := by
      funext k
      ring
    rw [heq]
    exact hright₀
  have hsum := Summable.tsum_le_tsum hstep hleft hright
  have hshift : (∑' k : ℤ, w (k + 1)) = ∑' k : ℤ, w k :=
    (Equiv.addRight (1 : ℤ)).tsum_eq w
  rw [hshift] at hsum
  simp only [div_eq_mul_inv] at hsum
  rw [(hw.mul_right (2⁻¹)).tsum_add (hr.mul_left (4 * C)),
    tsum_mul_right, tsum_mul_left] at hsum
  nlinarith [hsum]

/-- The negative-index geometric tail and the eventually zero positive-index
tail make the weighted level sequence summable. -/
theorem sobolevSequence_summable_weighted {δ : ℝ} (hδ1 : δ < 1)
    (a : ℤ → ℝ) (ha : ∀ k, 0 ≤ a k) (M : ℝ)
    (hM : ∀ k, a k ≤ M) (u : ℤ) (hu : ∀ k, u ≤ k → a k = 0) :
    Summable (fun k : ℤ => (4 : ℝ) ^ k * (a k) ^ (1 - δ)) := by
  let p := 1 - δ
  have hp : 0 < p := by dsimp [p]; linarith
  let f (k : ℤ) : ℝ := (4 : ℝ) ^ k * (a k) ^ p
  have hf0 (k : ℤ) : 0 ≤ f k :=
    mul_nonneg (by positivity) (Real.rpow_nonneg (ha k) p)
  have hbound (k : ℤ) : f k ≤ (4 : ℝ) ^ k * M ^ p := by
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (ha k) (hM k) hp.le) (by positivity)
  have hgeom : Summable (fun n : ℕ => M ^ p * ((1 / 4 : ℝ) ^ n)) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hneg : Summable (fun n : ℕ => f (-(n : ℤ))) := by
    apply Summable.of_norm_bounded hgeom
    intro n
    rw [Real.norm_eq_abs, abs_of_nonneg (hf0 _)]
    calc
      f (-(n : ℤ)) ≤ (4 : ℝ) ^ (-(n : ℤ)) * M ^ p := hbound _
      _ = M ^ p * ((1 / 4 : ℝ) ^ n) := by
        simp only [zpow_neg, zpow_natCast]
        rw [← inv_pow]
        rw [show (4 : ℝ)⁻¹ = 1 / 4 by norm_num]
        ring
  have hpos : Summable (fun n : ℕ => f (n : ℤ)) := by
    apply summable_of_ne_finset_zero (s := Finset.range (u.toNat + 1))
    intro n hn
    have hN : u.toNat + 1 ≤ n := Nat.le_of_not_lt (by simpa using hn)
    have hle : u ≤ (n : ℤ) := by
      omega
    simp [f, hu _ hle, Real.zero_rpow hp.ne']
  exact (summable_int_iff_summable_nat_and_neg).mpr ⟨hpos, hneg⟩

/-- Monotonicity makes the adjacent-level interaction no larger than the
weighted current level, including when that level is zero. -/
theorem sobolevSequence_interaction_le {δ a b : ℝ} (hδ1 : δ < 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hba : b ≤ a) :
    b * a ^ (-δ) ≤ a ^ (1 - δ) := by
  by_cases ha0 : a = 0
  · have hb0 : b = 0 := le_antisymm (ha0 ▸ hba) hb
    simp [ha0, hb0, Real.zero_rpow (by linarith : 1 - δ ≠ 0)]
  have ha' : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
  calc
    b * a ^ (-δ) ≤ a * a ^ (-δ) :=
      mul_le_mul_of_nonneg_right hba (Real.rpow_nonneg ha _)
    _ = a ^ (1 - δ) := by
      rw [Real.rpow_sub ha' 1 δ, Real.rpow_one, Real.rpow_neg ha]
      ring

/-- The interaction series converges under the same boundedness and tail
hypotheses as the level series. -/
theorem sobolevSequence_summable_interaction {δ : ℝ} (hδ1 : δ < 1)
    (a : ℤ → ℝ) (ha : ∀ k, 0 ≤ a k)
    (hmono : ∀ k, a (k + 1) ≤ a k) (M : ℝ)
    (hM : ∀ k, a k ≤ M) (u : ℤ) (hu : ∀ k, u ≤ k → a k = 0) :
    Summable (fun k : ℤ => (4 : ℝ) ^ k *
      (a (k + 1) * a k ^ (-δ))) := by
  apply Summable.of_norm_bounded
    (sobolevSequence_summable_weighted hδ1 a ha M hM u hu)
  intro k
  rw [Real.norm_eq_abs, abs_of_nonneg
    (mul_nonneg (by positivity) (mul_nonneg (ha _) (Real.rpow_nonneg (ha _) _)))]
  exact mul_le_mul_of_nonneg_left
    (sobolevSequence_interaction_le hδ1 (ha k) (ha (k + 1)) (hmono k))
    (by positivity)

/-- Discrete Sobolev summation for a bounded decreasing sequence whose upper
tail vanishes. Both real series are proved summable from these hypotheses. -/
theorem sobolevSequence_inequality {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1)
    (a : ℤ → ℝ) (ha : ∀ k, 0 ≤ a k)
    (hmono : ∀ k, a (k + 1) ≤ a k) (M : ℝ)
    (hM : ∀ k, a k ≤ M) (u : ℤ) (hu : ∀ k, u ≤ k → a k = 0) :
    (∑' k : ℤ, (4 : ℝ) ^ k * (a k) ^ (1 - δ)) ≤
      8 * 8 ^ (δ / (1 - δ)) *
        ∑' k : ℤ, if 0 < a k then
          (4 : ℝ) ^ k * (a (k + 1) * a k ^ (-δ)) else 0 := by
  let w (k : ℤ) : ℝ := (4 : ℝ) ^ k * (a k) ^ (1 - δ)
  let r (k : ℤ) : ℝ := (4 : ℝ) ^ k * (a (k + 1) * a k ^ (-δ))
  have hw : Summable w := sobolevSequence_summable_weighted hδ1 a ha M hM u hu
  have hr : Summable r :=
    sobolevSequence_summable_interaction hδ1 a ha hmono M hM u hu
  have hstep (k : ℤ) : w (k + 1) ≤ w k / 2 +
      4 * 8 ^ (δ / (1 - δ)) * r k :=
    sobolevSequence_weighted_step hδ hδ1 a ha hmono k
  have hmain := sobolevSequence_tsum_algebra w r
    (8 ^ (δ / (1 - δ))) hw hr hstep
  have hfilter (k : ℤ) : (if 0 < a k then r k else 0) = r k := by
    by_cases hk : 0 < a k
    · simp [hk]
    · have hk0 : a k = 0 := le_antisymm (le_of_not_gt hk) (ha k)
      have hn0 : a (k + 1) = 0 := le_antisymm (hk0 ▸ hmono k) (ha (k + 1))
      simp [r, hk0, hn0]
  simpa only [w, r, hfilter] using hmain

/-- The lower endpoint in the finite estimate tends to zero. -/
theorem sobolevSequence_low_remainder_tendsto {δ : ℝ} (hδ1 : δ < 1)
    (a : ℤ → ℝ) (ha : ∀ k, 0 ≤ a k) (M : ℝ)
    (hM : ∀ k, a k ≤ M) (u : ℤ) (hu : ∀ k, u ≤ k → a k = 0) :
    Filter.Tendsto
      (fun n : ℕ => (4 : ℝ) ^ (-(n : ℤ)) * (a (-(n : ℤ))) ^ (1 - δ))
      Filter.atTop (nhds 0) := by
  have hw := sobolevSequence_summable_weighted hδ1 a ha M hM u hu
  exact ((summable_int_iff_summable_nat_and_neg).mp hw).2.tendsto_atTop_zero

/-- The sequence itself vanishes at the upper end, as required for level
sets of bounded data. -/
theorem sobolevSequence_upper_tendsto (a : ℤ → ℝ) (u : ℤ)
    (hu : ∀ k, u ≤ k → a k = 0) :
    Filter.Tendsto a Filter.atTop (nhds 0) := by
  apply Filter.Tendsto.congr' ?_ tendsto_const_nhds
  filter_upwards [Filter.eventually_ge_atTop u] with k hk
  exact (hu k hk).symm

end MathLeanDirichletHeatKernelBounds.Internal
