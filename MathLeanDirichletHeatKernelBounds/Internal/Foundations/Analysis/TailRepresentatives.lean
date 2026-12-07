/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.Tails

/-! Reusable mathematical consequences and concrete adapters. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Tails

open MeasureTheory Metric
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ENNReal

variable {d : ℕ}

/-- Weighted finite slices remain locally integrable with finite modified tails after
changing the space-time representative, for arbitrary bounded cutoff regions. -/
theorem finite_modified_representative
    (hd : 0 < d) (s : ℝ) (hs : 0 < s) (σ : ℝ) (hσ : 0 < σ) (_hσs : σ < s)
    (B : Set (Space d)) (hB : MeasurableSet B)
    (x₀ : Space d) (R M : ℝ) (hR : 0 < R) (hM : 0 < M)
    (houter : B ⊆ ball x₀ M) {u v : SpaceTime d → ℝ}
    (hu : Measurable u) (heq : u =ᵐ[volume] v)
    (hfin : ∀ᵐ t ∂(volume : Measure ℝ),
      weightedTailNorm s (fun y => u (t, y)) < ∞) :
    ∀ᵐ t ∂(volume : Measure ℝ),
      IntegrableOn (fun y => v (t, y)) (ball x₀ R) volume ∧
      modifiedTail s σ B R x₀ v t < ∞ := by
  filter_upwards [hfin, ae_slices_of_ae_spacetime heq,
    weightedTailNorm_congr_ae_time s heq] with t ht heqt hwt
  have hv : AEMeasurable (fun y => v (t, y)) volume :=
    (hu.comp (measurable_const.prodMk measurable_id)).aemeasurable.congr heqt
  have hfv : weightedTailNorm s (fun y => v (t, y)) < ∞ := hwt ▸ ht
  exact ⟨weightedTailNorm_integrableOn_ball hd s hs hv hfv x₀ R hR,
    modifiedTail_lt_top_of_weightedTailNorm_lt_top hd s hs σ hσ.le B hB
      R hR x₀ M hM houter v t hfv⟩

/-- Both unit-ball tail comparisons hold after space-time almost-everywhere replacement, using an
essential bound on each time slice. -/
theorem buffered_unit_ae_comparisons
    (hd : 0 < d) (s : ℝ) (hs : 0 < s) (σ : ℝ) (hσ : 0 < σ) (hσs : σ < s)
    (R : ℝ) (hR : 0 < R) (x₀ : Space d)
    (hx₀ : x₀ ≠ 0) (hbuffer : x₀ ∈ ball 0 (1 / 2))
    {u v : SpaceTime d → ℝ} (heq : u =ᵐ[volume] v)
    (hLinf : ∀ᵐ t ∂(volume : Measure ℝ),
      eLpNormEssSup (fun y : Space d => u (t, y)) volume < ∞) :
    x₀ ≠ 0 ∧ ∀ᵐ t ∂(volume : Measure ℝ),
      modifiedTail s σ (ball 0 1) R x₀ v t ≤
        ENNReal.ofReal ((3 / 2 : ℝ) ^ σ * R ^ (-σ)) * tail s R x₀ v t ∧
      tail s R x₀ v t ≤ modifiedTail s σ (ball 0 1) R x₀ v t +
        ENNReal.ofReal ((d : ℝ) *
          (volume : Measure (Space d)).real (ball 0 1) *
            ((1 / 2 : ℝ) ^ (-2 * s) / (2 * s))) *
          ENNReal.ofReal (R ^ (2 * s)) *
            ENNReal.ofReal (eLpNormEssSup (fun y : Space d => u (t, y)) volume).toReal := by
  refine ⟨hx₀, ?_⟩
  filter_upwards [hLinf, tail_congr_ae_time s R x₀ heq,
    modifiedTail_congr_ae_time s σ (ball 0 1) R x₀ heq] with t ht htail hmodified
  rw [← htail, ← hmodified]
  exact ⟨modifiedTail_unit_le_tail s σ hσ hσs R hR x₀ hbuffer u t,
    tail_unit_le_modifiedTail_add_Linf hd s hs σ hσ hσs R hR x₀ hbuffer u t ht⟩

end MathLeanDirichletHeatKernelBounds.Internal.Tails
