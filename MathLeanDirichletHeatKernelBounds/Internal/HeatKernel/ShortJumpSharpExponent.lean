/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.ShortJumpDaviesWeight
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Scalar parameter selection for the short-jump midpoint exponent. -/

@[expose] public section

namespace MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

/-- For a fixed sufficiently large integer `N`, the short-jump midpoint
polynomial and Davies exponential have the desired sharp spatial decay. The
constant is fixed before the elapsed time and separation are chosen. -/
theorem shortJumpSharpExponent_fixedN
    {d : ℕ} (hd : 0 < d) {s : ℝ} (hs : 0 < s) {N : ℕ}
    (hN : 16 ≤ N)
    (hExponent :
      (d : ℝ) / (2 * s) + 1 - (N : ℝ) / 32 ≤
        -(((d : ℝ) + 2 * s) / (2 * s))) :
    0 < (N : ℝ) ^ ((d : ℝ) + 2 * s) / 2 ∧
    ∀ ℓ D : ℝ, 0 < ℓ →
      4 * (N : ℝ) * ℓ ^ (1 / (2 * s)) ≤ D →
      let ρ : ℝ := D / (N : ℝ)
      let δ : ℝ := ℓ / 2
      let σ : ℝ := D / 8
      let X : ℝ := shortJumpDaviesRatio ρ s δ
      let κ : ℝ := shortJumpDaviesKappa ρ s δ
      0 < ρ ∧ 0 < δ ∧ 0 < σ ∧
        δ ^ (1 / (2 * s)) ≤ ρ / 2 ∧ 1 ≤ X ∧
        δ ^ (-((d : ℝ) / (2 * s))) * X ^ ((d : ℝ) / (2 * s)) *
            Real.exp (4 * κ * ρ - κ * σ) ≤
          ((N : ℝ) ^ ((d : ℝ) + 2 * s) / 2) * ℓ /
            D ^ ((d : ℝ) + 2 * s) := by
  have hdReal : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  have hNnat : 0 < N := lt_of_lt_of_le (by norm_num) hN
  have hNreal : 0 < (N : ℝ) := Nat.cast_pos.mpr hNnat
  have he : 0 < (d : ℝ) + 2 * s := add_pos hdReal (mul_pos (by norm_num) hs)
  have hC : 0 < (N : ℝ) ^ ((d : ℝ) + 2 * s) / 2 :=
    div_pos (Real.rpow_pos_of_pos hNreal _) (by norm_num)
  refine ⟨hC, ?_⟩
  intro ℓ D hℓ hD
  let ρ : ℝ := D / (N : ℝ)
  let δ : ℝ := ℓ / 2
  let σ : ℝ := D / 8
  let X : ℝ := shortJumpDaviesRatio ρ s δ
  let κ : ℝ := shortJumpDaviesKappa ρ s δ
  let p : ℝ := (d : ℝ) / (2 * s)
  let q : ℝ := ((d : ℝ) + 2 * s) / (2 * s)
  let e : ℝ := (d : ℝ) + 2 * s
  change 0 < ρ ∧ 0 < δ ∧ 0 < σ ∧
    δ ^ (1 / (2 * s)) ≤ ρ / 2 ∧ 1 ≤ X ∧
      δ ^ (-p) * X ^ p * Real.exp (4 * κ * ρ - κ * σ) ≤
        ((N : ℝ) ^ e / 2) * ℓ / D ^ e
  have hρ : 0 < ρ := div_pos (lt_of_lt_of_le
    (mul_pos (mul_pos (by norm_num : (0 : ℝ) < 4) hNreal)
      (Real.rpow_pos_of_pos hℓ _)) hD) hNreal
  have hδ : 0 < δ := div_pos hℓ (by norm_num)
  have hσ : 0 < σ := div_pos
    (lt_of_lt_of_le
      (mul_pos (mul_pos (by norm_num : (0 : ℝ) < 4) hNreal)
        (Real.rpow_pos_of_pos hℓ _)) hD)
    (by norm_num)
  let L : ℝ := ℓ ^ (1 / (2 * s))
  have hL : 0 < L := Real.rpow_pos_of_pos hℓ _
  have hDscale : 4 * (N : ℝ) * L ≤ D := by
    simpa only [L] using hD
  have hρL : 4 * L ≤ ρ := by
    dsimp only [ρ]
    rw [le_div_iff₀ hNreal]
    nlinarith only [hDscale]
  have hδL : δ ^ (1 / (2 * s)) ≤ L := by
    change (ℓ / 2) ^ (1 / (2 * s)) ≤ ℓ ^ (1 / (2 * s))
    exact Real.rpow_le_rpow (by positivity) (by linarith [hℓ]) (by positivity)
  have hδGeo : δ ^ (1 / (2 * s)) ≤ ρ / 2 := by
    exact hδL.trans (by linarith [hρL])
  have hRootPow : (δ ^ (1 / (2 * s))) ^ (2 * s) = δ := by
    rw [← Real.rpow_mul hδ.le]
    have hpow : (1 / (2 * s)) * (2 * s) = 1 := by
      field_simp [ne_of_gt hs]
    rw [hpow, Real.rpow_one]
  have hδρ : δ ≤ ρ ^ (2 * s) := by
    calc
      δ = (δ ^ (1 / (2 * s))) ^ (2 * s) := hRootPow.symm
      _ ≤ (ρ / 2) ^ (2 * s) :=
        Real.rpow_le_rpow (Real.rpow_nonneg hδ.le _) hδGeo (by positivity)
      _ ≤ ρ ^ (2 * s) :=
        Real.rpow_le_rpow (by positivity) (by linarith [hρ]) (by positivity)
  have hX : 1 ≤ X := shortJumpDaviesRatio_ge_one hδ hδρ
  have hXpos : 0 < X := shortJumpDaviesRatio_pos hρ hδ
  have hκρ : κ * ρ = Real.log X / 4 := by
    change (Real.log X / (4 * ρ)) * ρ = Real.log X / 4
    field_simp [ne_of_gt hρ]
  have hσform : σ = (N : ℝ) * ρ / 8 := by
    dsimp only [σ, ρ]
    field_simp [ne_of_gt hNreal]
  have hκσ : κ * σ = (N : ℝ) * Real.log X / 32 := by
    calc
      κ * σ = κ * ((N : ℝ) * ρ / 8) := by rw [hσform]
      _ = (N : ℝ) / 8 * (κ * ρ) := by ring
      _ = (N : ℝ) * Real.log X / 32 := by rw [hκρ]; ring
  have hExpArg : 4 * κ * ρ - κ * σ =
      (1 - (N : ℝ) / 32) * Real.log X := by
    calc
      4 * κ * ρ - κ * σ = 4 * (κ * ρ) - κ * σ := by ring
      _ = 4 * (Real.log X / 4) - (N : ℝ) * Real.log X / 32 := by
        rw [hκρ, hκσ]
      _ = (1 - (N : ℝ) / 32) * Real.log X := by ring
  have hExp : Real.exp (4 * κ * ρ - κ * σ) =
      X ^ (1 - (N : ℝ) / 32) := by
    rw [hExpArg, Real.rpow_def_of_pos hXpos]
    congr 1
    ring
  have hLog : 0 ≤ Real.log X := Real.log_nonneg hX
  have hPowerBalance : p + (1 - (N : ℝ) / 32) ≤ -q := by
    dsimp only [p, q]
    linarith [hExponent]
  have hDecay : X ^ p * Real.exp (4 * κ * ρ - κ * σ) ≤ X ^ (-q) := by
    calc
      X ^ p * Real.exp (4 * κ * ρ - κ * σ) = X ^ p *
          X ^ (1 - (N : ℝ) / 32) := by rw [hExp]
      _ = Real.exp (Real.log X * p) *
          Real.exp (Real.log X * (1 - (N : ℝ) / 32)) := by
        simp only [Real.rpow_def_of_pos hXpos]
      _ = Real.exp (Real.log X * p +
          Real.log X * (1 - (N : ℝ) / 32)) := by rw [← Real.exp_add]
      _ ≤ Real.exp (Real.log X * (-q)) :=
        Real.exp_le_exp.mpr (by
          calc
            Real.log X * p + Real.log X * (1 - (N : ℝ) / 32) =
                Real.log X * (p + (1 - (N : ℝ) / 32)) := by ring
            _ ≤ Real.log X * (-q) := mul_le_mul_of_nonneg_left hPowerBalance hLog)
      _ = X ^ (-q) := by rw [Real.rpow_def_of_pos hXpos]
  have hQP : q = p + 1 := by
    dsimp only [q, p]
    field_simp [ne_of_gt hs]
  have hQmul : (2 * s) * q = e := by
    dsimp only [q, e]
    field_simp [ne_of_gt hs]
  have hXq : X ^ q = ρ ^ e / δ ^ q := by
    dsimp only [X, shortJumpDaviesRatio]
    rw [Real.div_rpow (Real.rpow_nonneg hρ.le _) hδ.le,
      ← Real.rpow_mul hρ.le, hQmul]
  have hδpPos : 0 < δ ^ p := Real.rpow_pos_of_pos hδ p
  have hρePos : 0 < ρ ^ e := Real.rpow_pos_of_pos hρ e
  have hPoly : δ ^ (-p) * X ^ (-q) = δ / ρ ^ e := by
    calc
      δ ^ (-p) * X ^ (-q) = (δ ^ p)⁻¹ * (X ^ q)⁻¹ := by
        rw [Real.rpow_neg hδ.le p, Real.rpow_neg hXpos.le q]
      _ = (δ ^ p)⁻¹ * (ρ ^ e / δ ^ q)⁻¹ := by rw [hXq]
      _ = δ / ρ ^ e := by
        rw [hQP, Real.rpow_add hδ p 1, Real.rpow_one]
        field_simp [hδpPos.ne', hρePos.ne', hδ.ne']
  have hDpos : 0 < D := lt_of_lt_of_le
    (mul_pos (mul_pos (by norm_num : (0 : ℝ) < 4) hNreal) hL) hDscale
  have hDpowPos : 0 < D ^ e := Real.rpow_pos_of_pos hDpos e
  have hNpowPos : 0 < (N : ℝ) ^ e := Real.rpow_pos_of_pos hNreal e
  have hρe : ρ ^ e = D ^ e / (N : ℝ) ^ e := by
    dsimp only [ρ]
    rw [Real.div_rpow hDpos.le hNreal.le]
  have hScale : δ / ρ ^ e = ((N : ℝ) ^ e / 2) * ℓ / D ^ e := by
    rw [hρe]
    dsimp only [δ]
    field_simp [hDpowPos.ne', hNpowPos.ne', hDpos.ne', hNreal.ne']
  refine ⟨hρ, hδ, hσ, hδGeo, hX, ?_⟩
  calc
    δ ^ (-p) * X ^ p * Real.exp (4 * κ * ρ - κ * σ) ≤
        δ ^ (-p) * X ^ (-q) :=
      by simpa only [mul_assoc] using
        mul_le_mul_of_nonneg_left hDecay (Real.rpow_nonneg hδ.le (-p))
    _ = δ / ρ ^ e := hPoly
    _ = ((N : ℝ) ^ e / 2) * ℓ / D ^ e := hScale

/-- Choose the spatial subdivision parameter and the resulting structural
constant for the off-diagonal short-jump midpoint estimate. The scalar
exponent is the one obtained by multiplying the two localized smoothing
factors and the additional weighted factor from the clipped-distance Davies
estimate. -/
theorem shortJumpSharpExponent_parameters
    {d : ℕ} (hd : 0 < d) {s : ℝ} (hs : 0 < s) :
    ∃ N : ℕ, 16 ≤ N ∧
      (d : ℝ) / (2 * s) + 1 - (N : ℝ) / 32 ≤
        -(((d : ℝ) + 2 * s) / (2 * s)) ∧
      0 < (N : ℝ) ^ ((d : ℝ) + 2 * s) / 2 ∧
      ∀ ℓ D : ℝ, 0 < ℓ →
        4 * (N : ℝ) * ℓ ^ (1 / (2 * s)) ≤ D →
        let ρ : ℝ := D / (N : ℝ)
        let δ : ℝ := ℓ / 2
        let σ : ℝ := D / 8
        let X : ℝ := shortJumpDaviesRatio ρ s δ
        let κ : ℝ := shortJumpDaviesKappa ρ s δ
        0 < ρ ∧ 0 < δ ∧ 0 < σ ∧
          δ ^ (1 / (2 * s)) ≤ ρ / 2 ∧ 1 ≤ X ∧
    δ ^ (-((d : ℝ) / (2 * s))) * X ^ ((d : ℝ) / (2 * s)) *
              Real.exp (4 * κ * ρ - κ * σ) ≤
            ((N : ℝ) ^ ((d : ℝ) + 2 * s) / 2) * ℓ /
              D ^ ((d : ℝ) + 2 * s) := by
  let p : ℝ := (d : ℝ) / (2 * s)
  let q : ℝ := ((d : ℝ) + 2 * s) / (2 * s)
  obtain ⟨n, hn⟩ := exists_nat_gt (32 * (p + 1 + q))
  let N : ℕ := max 16 n
  have hN : 16 ≤ N := by
    dsimp only [N]
    exact Nat.le_max_left _ _
  have hnN : n ≤ N := by
    dsimp only [N]
    exact Nat.le_max_right _ _
  have hNlarge : 32 * (p + 1 + q) < (N : ℝ) :=
    lt_of_lt_of_le hn (Nat.cast_le.mpr hnN)
  have hNratio : p + 1 + q < (N : ℝ) / 32 :=
    (lt_div_iff₀ (by norm_num : (0 : ℝ) < 32)).2 (by simpa only [mul_comm] using hNlarge)
  have hExponent :
      (d : ℝ) / (2 * s) + 1 - (N : ℝ) / 32 ≤
        -(((d : ℝ) + 2 * s) / (2 * s)) := by
    dsimp only [p, q] at hNratio ⊢
    linarith [hNratio]
  refine ⟨N, hN, hExponent, ?_⟩
  exact shortJumpSharpExponent_fixedN hd hs hN hExponent

end MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

end
