/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.MixedNorms
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.MixedNormsSections
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.MixedNormsMeasurableL2

/-! Reusable mathematical consequences and concrete adapters. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.MixedNorms

open MeasureTheory
open scoped ENNReal

variable {d : ℕ}

/-- A measurable input retains both endpoint bounds after space restriction and scaling. -/
theorem scaled_space_infinity_restriction (q : ℝ≥0∞) (I : Set ℝ)
    {D E : Set (Space d)} (hDE : D ⊆ E) (c : ℝ)
    (u : SpaceTime d → ℝ) (hu : Measurable u)
    (hN : mixedLpNorm q ∞ I E u < ∞) :
    mixedLpNorm q ∞ I D (fun z => c * u z) < ∞ := by
  rw [mixedLpNorm_smul q ∞ I D c u hu]
  exact ENNReal.mul_lt_top (by finiteness)
    ((mixedLpNorm_mono_space q ∞ I hDE u hu).trans_lt hN)

/-- Space and time endpoint data give quantitative finite-measure embeddings. -/
theorem infinity_finite_measure_embeddings (q r : ℝ≥0∞) (hq : 1 ≤ q) (hr : 1 ≤ r)
    (I : Set ℝ) (hI : volume I < ∞) (D : Set (Space d)) (hD : volume D < ∞)
    (u : SpaceTime d → ℝ) (hu : Measurable u) :
    mixedLpNorm q r I D u ≤
      volume D ^ (1 / r.toReal) *
        (mixedLpNorm ∞ ∞ I D u * volume I ^ (1 / q.toReal)) := by
  calc
    _ ≤ volume D ^ (1 / r.toReal) * mixedLpNorm q ∞ I D u := by
      simpa using mixedLpNorm_space_embedding q r ∞ hq hr le_top I D hD u hu
    _ ≤ _ := by
      have h := mixedLpNorm_time_embedding q ∞ ∞ hq le_top I hI D u hu
      simp only [ENNReal.toReal_top, div_zero, sub_zero] at h
      gcongr

/-- Product L², integrated energy, and a space-time zero trace yield actual
zero-exterior graph sections with the concrete energy identity. -/
theorem zeroExterior_energy_section (s : ℝ) (I : Set ℝ)
    (D : Set (Space d)) (u : SpaceTime d → ℝ) (hu : Measurable u)
    (hL2 : eLpNorm u 2
      ((volume : Measure (SpaceTime d)).restrict (I ×ˢ Set.univ)) < ∞)
    (hE : (∫⁻ t in I,
      fractionalEnergy s Set.univ Set.univ (fun x => u (t, x))) < ∞)
    (hzero : u =ᵐ[(volume : Measure (SpaceTime d)).restrict (I ×ˢ Dᶜ)] 0) :
    ∀ᵐ t ∂(volume : Measure ℝ).restrict I,
      ∃ v : HsZero d s D,
        (Hs.toL2 s (v : Hs d s) : Space d → ℝ) =ᵐ[volume]
          (fun x => u (t, x)) ∧
        ‖v‖ ^ 2 = ‖Hs.toL2 s (v : Hs d s)‖ ^ 2 +
          (fractionalEnergy s Set.univ Set.univ (fun x => u (t, x))).toReal := by
  filter_upwards [ae_zeroExterior_graph_of_product_L2_and_energy
      s I D u hu hL2 hE hzero] with t ht
  obtain ⟨v, hv⟩ := ht
  refine ⟨v, hv, ?_⟩
  rw [show ‖v‖ = ‖(v : Hs d s)‖ from rfl,
    Hs.norm_sq_eq_energy s (v : Hs d s),
    fractionalEnergy_congr_ae s Set.univ Set.univ hv]

/-- The concrete first graph component is a strongly measurable L² section
under the actual product L² and integrated-energy assumptions. -/
theorem concrete_L2_graph_component (s : ℝ) (I : Set ℝ)
    (u : SpaceTime d → ℝ) (hu : Measurable u)
    (hL2 : eLpNorm u 2
      ((volume : Measure (SpaceTime d)).restrict (I ×ˢ Set.univ)) < ∞)
    (hE : (∫⁻ t in I,
      fractionalEnergy s Set.univ Set.univ (fun x => u (t, x))) < ∞) :
    StronglyMeasurable (spatialL2Section u) ∧
      ∀ᵐ t ∂(volume : Measure ℝ).restrict I,
        (spatialL2Section u t : Space d → ℝ) =ᵐ[volume]
          (fun x => u (t, x)) := by
  refine ⟨measurable_spatialL2Section u hu, ?_⟩
  filter_upwards [ae_memHs_of_product_L2_and_energy s I u hu hL2 hE]
    with t ht
  exact spatialL2Section_ae u t ht.1.eLpNorm_lt_top

end MathLeanDirichletHeatKernelBounds.Internal.MixedNorms
