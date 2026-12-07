/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.SubcriticalGrowthWeightedTail
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.Tails

/-! Quantitative weighted tails for dilations of a subcritical profile. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open MeasureTheory
open scoped ENNReal

/-- A global polynomial growth bound gives a weighted-tail budget of order
`R^β` on every dilation with `R ≥ 1`. -/
theorem weightedTailNorm_dilation_le_of_subcritical_growth_exists
    {d : ℕ} (hd : 0 < d) {s β : ℝ} (hs : 0 < s) (hβ₀ : 0 ≤ β) (hβ : β < 2 * s) :
    ∃ C : ℝ, 0 < C ∧ ∀ (u : Space d → ℝ) (A : ℝ), 0 ≤ A →
      (∀ x, |u x| ≤ A * (1 + ‖x‖ ^ β)) → ∀ R : ℝ, 1 ≤ R →
      weightedTailNorm s (fun x => u (R • x)) ≤ ENNReal.ofReal (C * A * R ^ β) := by
  let φ : Space d → ℝ := fun x => (1 + ‖x‖) ^ β
  have hφ (x : Space d) : 1 ≤ φ x :=
    Real.one_le_rpow (le_add_of_nonneg_right (norm_nonneg x)) hβ₀
  have hφ₀ (x : Space d) : 0 ≤ φ x := zero_le_one.trans (hφ x)
  have hφMeas : Measurable φ := by dsimp only [φ]; fun_prop
  have hφFin := weightedTailNorm_lt_top_of_ae_subcritical_growth hd s β 1 hs hβ₀ hβ
    zero_le_one hφMeas.aemeasurable (Filter.Eventually.of_forall fun x => by
      simp only [abs_of_nonneg (hφ₀ x), one_mul, φ, le_refl])
  let T := (weightedTailNorm s φ).toReal
  let C := 2 * (1 + T)
  have hT : 0 ≤ T := ENNReal.toReal_nonneg
  refine ⟨C, by dsimp only [C]; positivity, ?_⟩
  intro u A hA hGrowth R hR
  have hRp : 1 ≤ R ^ β := Real.one_le_rpow hR hβ₀
  have hR₀ : 0 ≤ R := zero_le_one.trans hR
  let a := 2 * A * R ^ β
  have ha : 0 ≤ a := mul_nonneg (by positivity) (zero_le_one.trans hRp)
  have hU (x : Space d) : |u (R • x)| ≤ a * φ x := by
    have hNorm : ‖R • x‖ ^ β = R ^ β * ‖x‖ ^ β := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hR₀, Real.mul_rpow hR₀ (norm_nonneg x)]
    have hNormφ : ‖x‖ ^ β ≤ φ x :=
      Real.rpow_le_rpow (norm_nonneg x) (le_add_of_nonneg_left zero_le_one) hβ₀
    calc
      _ ≤ A * (1 + ‖R • x‖ ^ β) := hGrowth _
      _ = A * (1 + R ^ β * ‖x‖ ^ β) := by rw [hNorm]
      _ ≤ A * (R ^ β * φ x + R ^ β * φ x) := by
        apply mul_le_mul_of_nonneg_left _ hA
        refine add_le_add (hRp.trans ?_) (mul_le_mul_of_nonneg_left hNormφ (zero_le_one.trans hRp))
        simpa only [mul_one] using mul_le_mul_of_nonneg_left (hφ x) (zero_le_one.trans hRp)
      _ = _ := by dsimp only [a]; ring
  have hTail : weightedTailNorm s (fun x => u (R • x)) ≤ weightedTailNorm s (fun x => a * φ x) := by
    unfold weightedTailNorm
    apply lintegral_mono
    intro x
    dsimp only
    rw [abs_of_nonneg (mul_nonneg ha (hφ₀ x))]
    exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (hU x)
      (Real.rpow_nonneg (by positivity) _))
  rw [weightedTailNorm_smul s a φ, abs_of_nonneg ha, ← ENNReal.ofReal_toReal hφFin.ne,
    ← ENNReal.ofReal_mul ha] at hTail
  apply hTail.trans (ENNReal.ofReal_le_ofReal ?_)
  calc
    a * T ≤ a * (1 + T) := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) ha
    _ = _ := by dsimp only [a, C]; ring

end MathLeanDirichletHeatKernelBounds.Internal
