/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications.FrozenMorreyLocalBounds

/-! Put the correction and homogeneous comparison on the same parent budget. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications

/-- Collect the original parent excess and source terms with their exact
powers. The comparison budget only needs the parent excess and the source
scale, while the correction retains the factor of the coefficient modulus. -/
theorem frozen_morrey_scalar_budgets_exists
    (d : ℕ) {s σ k C : ℝ} (hs : 0 < s) (hσ : 0 ≤ σ) (hk : 0 ≤ k) (hC : 0 < C)
    {V : ℝ} (hV : 0 ≤ V) :
    ∃ C' : ℝ, 0 < C' ∧
      ∀ (R D A W N M T S F : ℝ), 0 < R → R ≤ 1 → 0 ≤ D →
        0 ≤ A → 0 ≤ W → 0 ≤ N → 0 ≤ M → 0 ≤ T → 0 ≤ S → 0 ≤ F →
      let p := (d : ℝ) + 2 * s
      let L := max R D
      let L₈ := max (8 * R) D
      let Φ := A + (8 * R) ^ p * L₈ ^ (-s) * T
      let B := M + S + F
      let γ := (d : ℝ) + 3 * s - k
      let Q := L ^ (-s) * R ^ (2 * s + (d : ℝ) / 2) * N
      let T₁ := (8 : ℝ) ^ (2 * s - σ) * T +
        ((R / 2) ^ (2 * s) * (2 : ℝ) ^ p) * S +
        (2 : ℝ) ^ d * V ^ (1 / 2 : ℝ) * R ^ (-(d : ℝ) / 2) * N
      W + Q ≤ C * (R ^ σ * (A + R ^ p * L₈ ^ (-s) * ((64 : ℝ) ^ (2 * s - σ) * T)) +
        R ^ ((d : ℝ) + 3 * s) * (M + S + R ^ (-k) * F)) →
        W + Q ≤ C' * (R ^ σ * Φ + R ^ γ * B) ∧
        A + W + L ^ (-s) * R ^ p * T₁ ≤ C' * (Φ + R ^ γ * B) := by
  let c₀ := max 1 ((64 : ℝ) ^ (2 * s - σ))
  let cT := (8 : ℝ) ^ (2 * s - σ) * (8 : ℝ) ^ s
  let cS := (2 : ℝ) ^ ((d : ℝ) + 2 * s)
  let cW := (2 : ℝ) ^ d * V ^ (1 / 2 : ℝ)
  let c := C * c₀
  let c₁ := 1 + cT + cS + (1 + cW) * c
  let C' := max c c₁
  have hc₀ : 1 ≤ c₀ := le_max_left _ _
  have hc : 0 < c := mul_pos hC (zero_lt_one.trans_le hc₀)
  have hcT : 0 ≤ cT := by dsimp only [cT]; positivity
  have hcS : 0 ≤ cS := by dsimp only [cS]; positivity
  have hcW : 0 ≤ cW := by dsimp only [cW]; positivity
  refine ⟨C', hc.trans_le (le_max_left _ _), ?_⟩
  intro R D A W N M T S F hR hR₁ hD hA hW hN hM hT hS hF p L L₈ Φ B γ Q T₁ hCorr
  have hR₈ : 0 < 8 * R := by positivity
  have hR₈R : R ≤ 8 * R := by linarith
  have hL : 0 < L := hR.trans_le (le_max_left _ _)
  have hL₈ : 0 < L₈ := hR₈.trans_le (le_max_left _ _)
  have hL₈L : L₈ ≤ 8 * L := by
    have hR' : R ≤ L := le_max_left _ _
    have hD' : D ≤ L := le_max_right _ _
    exact max_le (by linarith) (by linarith)
  have hp : 0 ≤ p := by dsimp only [p]; positivity
  have hQ : 0 ≤ Q := by dsimp only [Q]; positivity
  let J := (8 * R) ^ p * L₈ ^ (-s) * T
  have hJ : 0 ≤ J := by dsimp only [J]; positivity
  have hΦ : 0 ≤ Φ := add_nonneg hA hJ
  have hTail : R ^ p * L₈ ^ (-s) * ((64 : ℝ) ^ (2 * s - σ) * T) ≤ c₀ * J := by
    calc
      _ = (64 : ℝ) ^ (2 * s - σ) * (R ^ p * L₈ ^ (-s) * T) := by ring
      _ ≤ c₀ * J := by
        apply mul_le_mul (le_max_right _ _) _ (by positivity) (zero_le_one.trans hc₀)
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow hR.le hR₈R hp) (by positivity)) hT
  have hParent : A + R ^ p * L₈ ^ (-s) * ((64 : ℝ) ^ (2 * s - σ) * T) ≤ c₀ * Φ := by
    exact (add_le_add (le_mul_of_one_le_left hA hc₀) hTail).trans_eq (by
      change c₀ * A + c₀ * J = c₀ * (A + J)
      ring)
  have hγ : R ^ ((d : ℝ) + 3 * s) ≤ R ^ γ :=
    Real.rpow_le_rpow_of_exponent_ge hR hR₁ (by dsimp only [γ]; linarith)
  have hSource : R ^ ((d : ℝ) + 3 * s) * (M + S + R ^ (-k) * F) ≤ R ^ γ * B := by
    rw [mul_add, ← mul_assoc, ← Real.rpow_add hR, ← sub_eq_add_neg]
    exact (add_le_add (mul_le_mul_of_nonneg_right hγ (add_nonneg hM hS))
      (le_refl (R ^ γ * F))).trans_eq (by change R ^ γ * (M + S) + R ^ γ * F = _; ring)
  let E := R ^ γ * B
  have hE : 0 ≤ E := by dsimp only [E, B]; positivity
  have hCorr' : W + Q ≤ c * (R ^ σ * Φ + E) := by
    refine hCorr.trans (mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_left hParent (by positivity))
      ((le_mul_of_one_le_left hE hc₀).trans' hSource)) hC.le |>.trans_eq ?_)
    dsimp only [c]
    ring
  have hCorrPos : 0 ≤ R ^ σ * Φ + E := by positivity
  refine ⟨hCorr'.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hCorrPos), ?_⟩
  have hCorrAbs : W + Q ≤ c * (Φ + E) := hCorr'.trans
    (mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_of_le_one_left hΦ (Real.rpow_le_one hR.le hR₁ hσ)) le_rfl) hc.le)
  have hDepth : L ^ (-s) ≤ (8 : ℝ) ^ s * L₈ ^ (-s) := by
    have he := Real.rpow_le_rpow_of_nonpos hL₈ hL₈L (neg_nonpos.mpr hs.le)
    have he' := mul_le_mul_of_nonneg_left he
      (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 8) s)
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 8) hL.le, ← mul_assoc,
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 8), add_neg_cancel, Real.rpow_zero, one_mul] at he'
    exact he'
  have hTailT : L ^ (-s) * R ^ p * ((8 : ℝ) ^ (2 * s - σ) * T) ≤ cT * J := by
    calc
      _ ≤ ((8 : ℝ) ^ s * L₈ ^ (-s)) * ((8 * R) ^ p) * ((8 : ℝ) ^ (2 * s - σ) * T) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul hDepth (Real.rpow_le_rpow hR.le hR₈R hp) (by positivity) (by positivity))
          (by positivity)
      _ = _ := by dsimp only [cT, J]; ring
  have hTailS : L ^ (-s) * R ^ p * (((R / 2) ^ (2 * s) * (2 : ℝ) ^ p) * S) ≤ cS * E := by
    have hDL := Real.rpow_le_rpow_of_nonpos hR (show R ≤ L from le_max_left _ _) (neg_nonpos.mpr
      hs.le)
    have hHalf := Real.rpow_le_rpow (show 0 ≤ R / 2 by positivity)
      (show R / 2 ≤ R by linarith) (show 0 ≤ 2 * s by positivity)
    calc
      _ ≤ R ^ (-s) * R ^ p * ((R ^ (2 * s) * (2 : ℝ) ^ p) * S) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hDL (by positivity))
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hHalf (by positivity)) hS)
          (by positivity) (by positivity)
      _ = cS * (R ^ ((d : ℝ) + 3 * s) * S) := by
        rw [show R ^ (-s) * R ^ p * (R ^ (2 * s) * (2 : ℝ) ^ p * S) =
            (2 : ℝ) ^ p * ((R ^ (-s) * R ^ p * R ^ (2 * s)) * S) by ring,
          ← Real.rpow_add hR, ← Real.rpow_add hR,
          show -s + p + 2 * s = (d : ℝ) + 3 * s by dsimp only [p]; ring]
      _ ≤ cS * E := mul_le_mul_of_nonneg_left
        (mul_le_mul hγ (by dsimp only [B]; linarith) hS (by positivity)) hcS
  have hTailW : L ^ (-s) * R ^ p * ((2 : ℝ) ^ d * V ^ (1 / 2 : ℝ) *
      R ^ (-(d : ℝ) / 2) * N) = cW * Q := by
    dsimp only [cW, Q]
    rw [show L ^ (-s) * R ^ p * ((2 : ℝ) ^ d * V ^ (1 / 2 : ℝ) * R ^ (-(d : ℝ) / 2) * N) =
        (2 : ℝ) ^ d * V ^ (1 / 2 : ℝ) * (L ^ (-s) * (R ^ p * R ^ (-(d : ℝ) / 2)) * N) by ring,
      ← Real.rpow_add hR, show p + -(d : ℝ) / 2 = 2 * s + (d : ℝ) / 2 by dsimp only [p]; ring]
  have hAbs : 0 ≤ Φ + E := add_nonneg hΦ hE
  calc
    A + W + L ^ (-s) * R ^ p * T₁ =
        A + (L ^ (-s) * R ^ p * ((8 : ℝ) ^ (2 * s - σ) * T) +
          L ^ (-s) * R ^ p * (((R / 2) ^ (2 * s) * (2 : ℝ) ^ p) * S)) +
          (W + L ^ (-s) * R ^ p *
            ((2 : ℝ) ^ d * V ^ (1 / 2 : ℝ) * R ^ (-(d : ℝ) / 2) * N)) := by
      dsimp only [T₁]
      ring
    _ ≤ A + (cT * J + cS * E) + (1 + cW) * (W + Q) := by
      apply add_le_add (add_le_add le_rfl (add_le_add hTailT hTailS))
      rw [hTailW]
      nlinarith only [hQ, hW, mul_nonneg hcW hW]
    _ ≤ (Φ + E) + (cT * (Φ + E) + cS * (Φ + E)) + (1 + cW) * (c * (Φ + E)) := by
      have ha : A ≤ Φ + E := by change A ≤ A + J + E; linarith
      have hj : J ≤ Φ + E := by change J ≤ A + J + E; linarith
      have he : E ≤ Φ + E := by linarith
      exact add_le_add (add_le_add ha (add_le_add
        (mul_le_mul_of_nonneg_left hj hcT) (mul_le_mul_of_nonneg_left he hcS)))
        (mul_le_mul_of_nonneg_left hCorrAbs (by positivity))
    _ = c₁ * (Φ + E) := by dsimp only [c₁]; ring
    _ ≤ C' * (Φ + E) := mul_le_mul_of_nonneg_right (le_max_right _ _) hAbs

end MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications
