/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.TailDecomposition

/-! Comparison of real representatives with the actual extended-valued tail norm. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open MeasureTheory
open scoped ENNReal

/-- Passing to `toReal` can only decrease an extended nonnegative function's
Lebesgue norm, even when the function has infinite values. -/
theorem eLpNorm_ennreal_toReal_le {α : Type*} [MeasurableSpace α]
    (F : α → ℝ≥0∞) (p : ℝ≥0∞) (μ : Measure α) :
    eLpNorm (fun x => (F x).toReal) p μ ≤ eLpNorm F p μ := by
  by_cases hF : AEStronglyMeasurable F μ
  · apply eLpNorm_mono_eNorm hF.aemeasurable.ennreal_toReal.aestronglyMeasurable
    intro x
    rw [Real.eNorm_of_nonneg ENNReal.toReal_nonneg, eNorm_eq_self]
    exact ENNReal.ofReal_toReal_le
  · rw [eLpNorm_of_not_aestronglyMeasurable hF]
    exact le_top

/-- Almost everywhere finite extended values are preserved by `toReal` at
all Lebesgue exponents, including infinity. No measurability is assumed. -/
theorem eLpNorm_ennreal_toReal_eq_of_ae_ne_top {α : Type*} [MeasurableSpace α]
    (F : α → ℝ≥0∞) (p : ℝ≥0∞) (μ : Measure α)
    (hF : ∀ᵐ x ∂μ, F x ≠ ∞) :
    eLpNorm (fun x => (F x).toReal) p μ = eLpNorm F p μ := by
  calc
    _ = eLpNorm (ENNReal.ofReal ∘ (fun x => (F x).toReal)) p μ :=
      (eLpNorm_ofReal _ (Filter.Eventually.of_forall fun _ => ENNReal.toReal_nonneg)).symm
    _ = eLpNorm F p μ :=
      eLpNorm_congr_ae (hF.mono fun _ hx => ENNReal.ofReal_toReal hx)

/-- The real ordinary-tail norm is bounded by the public extended tail norm;
this direction requires no finiteness hypothesis. -/
theorem tailTimeNorm_toReal_le {d : ℕ} (p : ℝ≥0∞) (I : Set ℝ) (s R : ℝ)
    (x₀ : Space d) (u : SpaceTime d → ℝ) :
    eLpNorm (fun t => (tail s R x₀ u t).toReal) p (volume.restrict I) ≤
      tailTimeNorm p I s R x₀ u :=
  eLpNorm_ennreal_toReal_le _ _ _

/-- An independently established almost everywhere finite ordinary tail has
exactly its public extended norm after taking real representatives. -/
theorem tailTimeNorm_toReal_eq_of_ae_ne_top {d : ℕ} (p : ℝ≥0∞)
    (I : Set ℝ) (s R : ℝ) (x₀ : Space d) (u : SpaceTime d → ℝ)
    (hF : ∀ᵐ t ∂volume.restrict I, tail s R x₀ u t ≠ ∞) :
    eLpNorm (fun t => (tail s R x₀ u t).toReal) p (volume.restrict I) =
      tailTimeNorm p I s R x₀ u :=
  eLpNorm_ennreal_toReal_eq_of_ae_ne_top _ _ _ hF

end MathLeanDirichletHeatKernelBounds.Internal
