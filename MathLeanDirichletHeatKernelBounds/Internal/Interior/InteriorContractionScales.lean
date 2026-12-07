/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.GeometricIteration
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Structural scales for the strict centered contraction. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

/-- Choose the child ratio first, then the fixed tail splitting radius, and
finally the physical parent radius. The choices give a strict contraction
at the target power. -/
theorem interior_centered_contraction_scales_exist
    {d : ℕ} {s σ γ α C₀ C₁ θ e : ℝ}
    (hs : 0 < s) (hσ : 0 < σ) (hγα : γ < α)
    (hC₀ : 0 < C₀) (hC₁ : 0 < C₁) (hθ : 0 < θ) :
    ∃ κ δ R₀ : ℝ, 0 < κ ∧ κ < 1 ∧ κ ≤ θ ∧ 0 < δ ∧ 0 < R₀ ∧
      R₀ ≤ 1 / 2 ∧ R₀ ^ (2 * s) ≤ 1 / 2 ∧
      ∀ R : ℝ, 0 < R → R ≤ R₀ →
        C₀ * (κ ^ α + κ ^ (-(d : ℝ)) * C₁ * (δ ^ σ + (1 + δ ^ e) * R ^ σ)) ≤
          κ ^ γ / 2 := by
  let a := 1 / (6 * C₀)
  let κ := min θ (min (1 / 2 : ℝ) (a ^ (α - γ)⁻¹))
  have ha : 0 < a := by dsimp only [a]; positivity
  have hκ : 0 < κ := lt_min hθ (lt_min (by norm_num) (by positivity))
  have hκθ : κ ≤ θ := min_le_left _ _
  have hκa : κ ≤ a ^ (α - γ)⁻¹ := (min_le_right _ _).trans (min_le_right _ _)
  have hκ₀ : κ < 1 := ((min_le_right _ _).trans (min_le_left _ _) :
    κ ≤ (1 / 2 : ℝ)).trans_lt (by norm_num)
  have hGap : 0 < α - γ := sub_pos.mpr hγα
  let C := C₀ * κ ^ (-(d : ℝ)) * C₁
  have hC : 0 < C := by dsimp only [C]; positivity
  let b := κ ^ γ / (6 * C)
  have hb : 0 < b := by dsimp only [b]; positivity
  let δ := b ^ σ⁻¹
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  let D := 1 + δ ^ e
  have hD : 0 < D := by dsimp only [D]; positivity
  let c := b / D
  have hc : 0 < c := by dsimp only [c]; positivity
  let T := (1 / 2 : ℝ) ^ (2 * s)⁻¹
  have hT : 0 < T := by dsimp only [T]; positivity
  let R₀ := min (1 / 2 : ℝ) (min T (c ^ σ⁻¹))
  have hR₀ : 0 < R₀ := lt_min (by norm_num) (lt_min hT (by positivity))
  have hR₀T : R₀ ≤ T := (min_le_right _ _).trans (min_le_left _ _)
  have hPower : R₀ ^ (2 * s) ≤ 1 / 2 := by
    have hp : 0 < 2 * s := by positivity
    refine (Real.rpow_le_rpow hR₀.le hR₀T hp.le).trans_eq ?_
    exact Real.rpow_inv_rpow (by norm_num) hp.ne'
  refine ⟨κ, δ, R₀, hκ, hκ₀, hκθ, hδ, hR₀, min_le_left _ _, hPower, ?_⟩
  intro R hR hRR
  have hκpow : κ ^ (α - γ) ≤ a :=
    (Real.rpow_le_rpow hκ.le hκa hGap.le).trans_eq (Real.rpow_inv_rpow ha.le hGap.ne')
  have hRPow : R ^ σ ≤ c := by
    have hRc : R ≤ c ^ σ⁻¹ := hRR.trans ((min_le_right _ _).trans (min_le_right _ _))
    exact (Real.rpow_le_rpow hR.le hRc hσ.le).trans_eq (Real.rpow_inv_rpow hc.le hσ.ne')
  have hαterm : C₀ * κ ^ α ≤ κ ^ γ / 6 := by
    calc
      _ = (C₀ * κ ^ γ) * κ ^ (α - γ) := by
        rw [mul_assoc, ← Real.rpow_add hκ, add_sub_cancel]
      _ ≤ (C₀ * κ ^ γ) * a := mul_le_mul_of_nonneg_left hκpow (by positivity)
      _ = _ := by dsimp only [a]; field_simp [hC₀.ne']
  have hδterm : C * δ ^ σ = κ ^ γ / 6 := by
    rw [show δ ^ σ = b from Real.rpow_inv_rpow hb.le hσ.ne']
    dsimp only [b]
    field_simp [hC.ne']
  have hRterm : C * D * R ^ σ ≤ κ ^ γ / 6 := by
    calc
      _ ≤ C * D * c := mul_le_mul_of_nonneg_left hRPow (by positivity)
      _ = C * b := by dsimp only [c]; field_simp [hD.ne']
      _ = _ := by rw [← hδterm, show δ ^ σ = b from Real.rpow_inv_rpow hb.le hσ.ne']
  change C₀ * (κ ^ α + κ ^ (-(d : ℝ)) * C₁ * (δ ^ σ + D * R ^ σ)) ≤ _
  dsimp only [C] at hδterm hRterm
  linarith only [hαterm, hδterm, hRterm]

end MathLeanDirichletHeatKernelBounds.Internal.Interior
