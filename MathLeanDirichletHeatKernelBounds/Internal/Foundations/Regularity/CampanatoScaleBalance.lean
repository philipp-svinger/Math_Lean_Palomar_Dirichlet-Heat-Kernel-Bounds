/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Scalar exponent and scale selection for the natural freezing error. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

/-- The scale exponent lies strictly between zero and one for positive data. -/
theorem campanato_scale_exponent_bounds (D m gamma : ℝ)
    (hD : 0 < D) (hm : 0 < m) (hgamma : 0 < gamma) :
    0 < ((D + 2 * gamma) / (D + 2 * m + 2 * gamma)) ∧
      ((D + 2 * gamma) / (D + 2 * m + 2 * gamma)) < 1 := by
  have hnum : 0 < D + 2 * gamma := by nlinarith
  have hden : 0 < D + 2 * m + 2 * gamma := by nlinarith
  constructor
  · exact div_pos hnum hden
  · apply (div_lt_one hden).2
    nlinarith

/-- The induced Campanato exponent is strictly positive and remains below `m`. -/
theorem campanato_target_exponent_bounds (D m gamma : ℝ)
    (hD : 0 < D) (hm : 0 < m) (hgamma : 0 < gamma) :
    0 < (gamma * (1 - ((D + 2 * gamma) / (D + 2 * m + 2 * gamma)))) ∧
      (gamma * (1 - ((D + 2 * gamma) / (D + 2 * m + 2 * gamma)))) < m := by
  have ha := campanato_scale_exponent_bounds D m gamma hD hm hgamma
  have hden : 0 < D + 2 * m + 2 * gamma := by nlinarith
  have hform : (gamma * (1 - ((D + 2 * gamma) / (D + 2 * m + 2 * gamma)))) =
      (2 * m * gamma) / (D + 2 * m + 2 * gamma) := by
    field_simp [ne_of_gt hden]
    ring
  constructor
  · exact mul_pos hgamma (sub_pos.mpr ha.2)
  · rw [hform]
    apply (div_lt_iff₀ hden).2
    nlinarith [mul_pos hD hm]

/-- Both exponent identities used in the balanced freezing estimate. -/
theorem campanato_scale_exponent_identities (D m gamma : ℝ)
    (hD : 0 < D) (hm : 0 < m) (hgamma : 0 < gamma) :
    ((D + 2 * gamma) / (D + 2 * m + 2 * gamma)) * (D + 2 * m) =
        D + 2 * (gamma * (1 - ((D + 2 * gamma) / (D + 2 * m + 2 * gamma)))) ∧
      D + 2 * gamma - 2 * gamma * ((D + 2 * gamma) / (D + 2 * m + 2 * gamma)) =
        D + 2 * (gamma * (1 - ((D + 2 * gamma) / (D + 2 * m + 2 * gamma)))) := by
  have hden : D + 2 * m + 2 * gamma ≠ 0 := by
    apply ne_of_gt
    nlinarith
  constructor
  · field_simp [hden]
    ring
  · ring

/-- Choose the comparison scale before the small radius.  With
`a = ((D + 2 * gamma) / (D + 2 * m + 2 * gamma))`, take
`r₀ = min 1 (min (Rmax ^ a⁻¹) (k ^ (1-a)⁻¹))`.  For every `0 < r ≤ r₀`,
the resulting `R = r ^ a` is positive, lies below `Rmax`, satisfies
`r ≤ k * R`, and makes the two freezing powers equal. -/
theorem campanato_balanced_scale_choice (D m gamma k Rmax : ℝ)
    (hD : 0 < D) (hm : 0 < m) (hgamma : 0 < gamma)
    (hk : 0 < k) (hRmax : 0 < Rmax) :
    ∃ r₀ : ℝ, 0 < r₀ ∧
      ∀ r : ℝ, 0 < r → r ≤ r₀ →
        0 < r ^ ((D + 2 * gamma) / (D + 2 * m + 2 * gamma)) ∧
        r ^ ((D + 2 * gamma) / (D + 2 * m + 2 * gamma)) ≤ Rmax ∧
        r ≤ k * r ^ ((D + 2 * gamma) / (D + 2 * m + 2 * gamma)) ∧
        r ^ (D + 2 * gamma) *
              (r ^ ((D + 2 * gamma) / (D + 2 * m + 2 * gamma))) ^ (-2 * gamma) +
            (r ^ ((D + 2 * gamma) / (D + 2 * m + 2 * gamma))) ^ (D + 2 * m) =
          2 * r ^ (D + 2 * (gamma * (1 - ((D + 2 * gamma) / (D + 2 * m + 2 * gamma))))) := by
  let a : ℝ := ((D + 2 * gamma) / (D + 2 * m + 2 * gamma))
  let beta : ℝ := (gamma * (1 - ((D + 2 * gamma) / (D + 2 * m + 2 * gamma))))
  let q : ℝ := 1 - a
  have haBounds := campanato_scale_exponent_bounds D m gamma hD hm hgamma
  have ha : 0 < a := haBounds.1
  have ha1 : a < 1 := haBounds.2
  have hq : 0 < q := by
    dsimp [q]
    exact sub_pos.mpr ha1
  have hBalance := campanato_scale_exponent_identities D m gamma hD hm hgamma
  let r₀ : ℝ := min 1 (min (Rmax ^ (a⁻¹)) (k ^ (q⁻¹)))
  have hRmaxRootPos : 0 < Rmax ^ (a⁻¹) := Real.rpow_pos_of_pos hRmax _
  have hkRootPos : 0 < k ^ (q⁻¹) := Real.rpow_pos_of_pos hk _
  have hr₀pos : 0 < r₀ := by
    dsimp [r₀]
    exact lt_min zero_lt_one (lt_min hRmaxRootPos hkRootPos)
  refine ⟨r₀, hr₀pos, ?_⟩
  intro r hr hrr₀
  let R : ℝ := r ^ a
  have hr₀expanded : r ≤ min 1 (min (Rmax ^ (a⁻¹)) (k ^ (q⁻¹))) := by
    simpa only [r₀] using hrr₀
  have hrRoots : r ≤ min (Rmax ^ (a⁻¹)) (k ^ (q⁻¹)) :=
    hr₀expanded.trans (min_le_right 1 _)
  have hrRmaxRoot : r ≤ Rmax ^ (a⁻¹) := hrRoots.trans (min_le_left _ _)
  have hrkRoot : r ≤ k ^ (q⁻¹) := hrRoots.trans (min_le_right _ _)
  have hRpos : 0 < R := by
    dsimp [R]
    exact Real.rpow_pos_of_pos hr _
  have hRmaxPower : (Rmax ^ (a⁻¹)) ^ a = Rmax := by
    rw [← Real.rpow_mul hRmax.le, inv_mul_cancel₀ (ne_of_gt ha), Real.rpow_one]
  have hRmaxBound : R ≤ Rmax := by
    calc
      R = r ^ a := rfl
      _ ≤ (Rmax ^ (a⁻¹)) ^ a :=
        Real.rpow_le_rpow hr.le hrRmaxRoot ha.le
      _ = Rmax := hRmaxPower
  have hkPower : (k ^ (q⁻¹)) ^ q = k := by
    rw [← Real.rpow_mul hk.le, inv_mul_cancel₀ (ne_of_gt hq), Real.rpow_one]
  have hrq : r ^ q ≤ k := by
    calc
      r ^ q ≤ (k ^ (q⁻¹)) ^ q := Real.rpow_le_rpow hr.le hrkRoot hq.le
      _ = k := hkPower
  have hsum : a + q = 1 := by
    dsimp [q]
    ring
  have hsplit : r = r ^ a * r ^ q := by
    calc
      r = r ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = r ^ (a + q) := by rw [hsum]
      _ = r ^ a * r ^ q := Real.rpow_add hr a q
  have hrBound : r ≤ k * R := by
    calc
      r = R * r ^ q := by
        dsimp [R]
        exact hsplit
      _ ≤ R * k := mul_le_mul_of_nonneg_left hrq hRpos.le
      _ = k * R := by ring
  have hExponentOne : D + 2 * gamma + a * (-2 * gamma) =
      D + 2 * beta := by
    calc
      D + 2 * gamma + a * (-2 * gamma) =
          D + 2 * gamma - 2 * gamma * a := by ring
      _ = D + 2 * beta := hBalance.2
  have hExponentTwo : a * (D + 2 * m) = D + 2 * beta := hBalance.1
  have hFirstTerm : r ^ (D + 2 * gamma) * R ^ (-2 * gamma) =
      r ^ (D + 2 * beta) := by
    calc
      r ^ (D + 2 * gamma) * R ^ (-2 * gamma) =
          r ^ (D + 2 * gamma) * r ^ (a * (-2 * gamma)) := by
            dsimp [R]
            rw [← Real.rpow_mul hr.le]
      _ = r ^ (D + 2 * gamma + a * (-2 * gamma)) := by
            rw [← Real.rpow_add hr]
      _ = r ^ (D + 2 * beta) := by rw [hExponentOne]
  have hSecondTerm : R ^ (D + 2 * m) = r ^ (D + 2 * beta) := by
    calc
      R ^ (D + 2 * m) = r ^ (a * (D + 2 * m)) := by
        dsimp [R]
        rw [← Real.rpow_mul hr.le]
      _ = r ^ (D + 2 * beta) := by rw [hExponentTwo]
  refine ⟨hRpos, hRmaxBound, hrBound, ?_⟩
  change r ^ (D + 2 * gamma) * R ^ (-2 * gamma) +
      R ^ (D + 2 * m) = 2 * r ^ (D + 2 * beta)
  rw [hFirstTerm, hSecondTerm]
  ring

end MathLeanDirichletHeatKernelBounds.Internal
