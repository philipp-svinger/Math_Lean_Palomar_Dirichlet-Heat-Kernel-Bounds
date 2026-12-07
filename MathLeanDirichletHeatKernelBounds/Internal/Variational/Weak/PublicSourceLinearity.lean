/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.PublicSourceSubtraction
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.MeasureBasics
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.MixedNorms
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.Tails
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.FractionalEnergy

/-! Real linearity of the physical public equation and its full data class. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ENNReal

private theorem energyForm_const_mul_left {d : ℕ} (K : Kernel d) (t c : ℝ)
    (u v : Space d → ℝ) :
    energyForm K t (fun x => c * u x) v = c * energyForm K t u v := by
  unfold energyForm
  simp only [← mul_sub, mul_assoc, integral_const_mul]
  ring

/-- Scalar multiplication preserves every clause of the public solution
predicate and multiplies the actual source by the same real scalar. -/
theorem publicWeakSolution_const_mul_sources {d : ℕ} {s : ℝ} {K : Kernel d}
    {I : Set ℝ} {D : Set (Space d)} {u f : SpaceTime d → ℝ}
    (hu : IsWeakSolution s K I D u f) (c : ℝ) :
    IsWeakSolution s K I D (fun z => c * u z) (fun z => c * f z) := by
  rcases hu with ⟨hI, hD, hbD, hum, hfm, hinf, htwo,
    ⟨U, hU, hDU, henergy⟩, htail, heq⟩
  have humeas : Measurable (hum.mk u) := hum.measurable_mk
  have hueq : u =ᵐ[volume.restrict (I ×ˢ D)] hum.mk u :=
    ae_restrict_of_ae_restrict_of_subset
      (Set.prod_mono_right (fun _ _ => Set.mem_univ _)) hum.ae_eq_mk
  have hnorm (q : ℝ≥0∞) :
      mixedLpNorm q 2 I D (fun z => c * u z) = ‖c‖ₑ * mixedLpNorm q 2 I D u := by
    calc
      _ = mixedLpNorm q 2 I D (fun z => c * hum.mk u z) :=
        mixedLpNorm_congr_ae q 2 I D (by
          filter_upwards [hueq] with z hz
          rw [hz])
      _ = ‖c‖ₑ * mixedLpNorm q 2 I D (hum.mk u) :=
        mixedLpNorm_smul q 2 I D c (hum.mk u) humeas
      _ = _ := by rw [← mixedLpNorm_congr_ae q 2 I D hueq]
  have henergy' :
      (∫⁻ t in I, fractionalEnergy s D U (fun x => c * u (t, x))) < ∞ := by
    simp_rw [fractionalEnergy_smul]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top henergy
  have htail' :
      (∫⁻ t in I, weightedTailNorm s (fun x => c * u (t, x))) < ∞ := by
    simp_rw [weightedTailNorm_smul]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top htail
  refine ⟨hI, hD, hbD, hum.const_mul c, hfm.const_mul c, ?_, ?_,
    ⟨U, hU, hDU, henergy'⟩, htail', ?_⟩
  · rw [hnorm]
    exact ENNReal.mul_lt_top (by simp) hinf
  · rw [hnorm]
    exact ENNReal.mul_lt_top (by simp) htwo
  · intro φ φt hφ
    obtain ⟨htime, hsource, hpair, hidentity⟩ := heq φ φt hφ
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa only [mul_assoc] using htime.const_mul c
    · simpa only [mul_assoc] using hsource.const_mul c
    · simpa only [← mul_sub, mul_assoc] using hpair.const_mul c
    · simp only [mul_assoc, integral_const_mul, energyForm_const_mul_left]
      linear_combination c * hidentity

/-- Real linear combinations preserve the entire public equation, including
the original buffered energy and absolute integrability of every test pair. -/
theorem publicWeakSolution_linear_sources {d : ℕ} {s : ℝ} {K : Kernel d}
    {I : Set ℝ} {D : Set (Space d)} {u₁ u₂ f₁ f₂ : SpaceTime d → ℝ}
    (hu₁ : IsWeakSolution s K I D u₁ f₁)
    (hu₂ : IsWeakSolution s K I D u₂ f₂) (c₁ c₂ : ℝ) :
    IsWeakSolution s K I D (fun z => c₁ * u₁ z + c₂ * u₂ z)
      (fun z => c₁ * f₁ z + c₂ * f₂ z) := by
  have h₁ := publicWeakSolution_const_mul_sources hu₁ c₁
  have h₂ := publicWeakSolution_const_mul_sources hu₂ (-c₂)
  have hsub := publicWeakSolution_sub_sources h₁ h₂
  have hu : (fun z => c₁ * u₁ z - -c₂ * u₂ z) =
      (fun z => c₁ * u₁ z + c₂ * u₂ z) := by
    funext z
    ring
  have hf : (fun z => c₁ * f₁ z - -c₂ * f₂ z) =
      (fun z => c₁ * f₁ z + c₂ * f₂ z) := by
    funext z
    ring
  rw [hu, hf] at hsub
  exact hsub

end MathLeanDirichletHeatKernelBounds.Internal.Variational
