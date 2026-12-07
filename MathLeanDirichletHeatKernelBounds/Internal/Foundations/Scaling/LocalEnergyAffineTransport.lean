/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.FractionalEnergy
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.EnergyTailScaling
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.ParabolicChangeOfVariables

/-! Local energy membership under spatial affine change of variables. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open MeasureTheory
open scoped ENNReal

variable {d : ℕ}

/-- The exact regional energy scaling identity requires only a.e. measurability
on the ambient interaction set. -/
theorem fractionalEnergy_spatialAffine_aemeasurable (s : ℝ)
    (D U : Set (Space d)) (hD : MeasurableSet D) (hU : MeasurableSet U)
    (v : Space d → ℝ)
    (hv : AEMeasurable v ((volume : Measure (Space d)).restrict U))
    (x₀ : Space d) (R : ℝ) (hR : 0 < R)
    (O : Space d ≃ₗᵢ[ℝ] Space d) :
    fractionalEnergy s (spatialAffine x₀ R hR O ⁻¹' D)
      (spatialAffine x₀ R hR O ⁻¹' U)
      (fun x => v (spatialAffine x₀ R hR O x)) =
      ENNReal.ofReal (R ^ (2 * s - d)) * fractionalEnergy s D U v := by
  let S := spatialAffine x₀ R hR O
  let w := hv.mk v
  have hw : Measurable w := hv.measurable_mk
  have hpre : (fun x => v (S x)) =ᵐ[
      (volume : Measure (Space d)).restrict (S ⁻¹' U)]
      (fun x => w (S x)) := by
    exact spatialAffine_ae_pull x₀ R hR O U hv.ae_eq_mk
  calc
    fractionalEnergy s (S ⁻¹' D) (S ⁻¹' U) (fun x => v (S x)) =
        fractionalEnergy s (S ⁻¹' D) (S ⁻¹' U) (fun x => w (S x)) :=
      fractionalEnergy_congr_ae_restrict s (S ⁻¹' D) (S ⁻¹' U) hpre
    _ = ENNReal.ofReal (R ^ (2 * s - d)) * fractionalEnergy s D U w :=
      fractionalEnergy_spatialAffine s D U hD hU w hw x₀ R hR O
    _ = ENNReal.ofReal (R ^ (2 * s - d)) * fractionalEnergy s D U v := by
      rw [fractionalEnergy_congr_ae_restrict s D U hv.ae_eq_mk]

namespace MemLocalEnergy

/-- Local energy membership transports under spatial affine pullback, with any
real amplitude and with the actual ambient set carried by preimage. -/
theorem comp_spatialAffine (s a : ℝ)
    (D U : Set (Space d)) (hD : MeasurableSet D) (hU : MeasurableSet U)
    (v : Space d → ℝ) (hv : MemLocalEnergy s D U v)
    (x₀ : Space d) (R : ℝ) (hR : 0 < R)
    (O : Space d ≃ₗᵢ[ℝ] Space d) :
    MemLocalEnergy s (spatialAffine x₀ R hR O ⁻¹' D)
      (spatialAffine x₀ R hR O ⁻¹' U)
      (fun x => a * v (spatialAffine x₀ R hR O x)) := by
  let S := spatialAffine x₀ R hR O
  let μ := (volume : Measure (Space d)).restrict (S ⁻¹' D)
  let w := hv.1.mk v
  have hw : Measurable w := hv.1.measurable_mk
  have hpre : (fun x => v (S x)) =ᵐ[
      (volume : Measure (Space d)).restrict (S ⁻¹' U)]
      (fun x => w (S x)) := by
    exact spatialAffine_ae_pull x₀ R hR O U hv.1.ae_eq_mk
  have hmeas : AEMeasurable (fun x => a * v (S x))
      ((volume : Measure (Space d)).restrict (S ⁻¹' U)) := by
    have hrep : (fun x => a * v (S x)) =ᵐ[
        (volume : Measure (Space d)).restrict (S ⁻¹' U)]
        (fun x => a * w (S x)) := by
      filter_upwards [hpre] with x hx
      rw [hx]
    exact (measurable_const.mul (hw.comp S.continuous.measurable)).aemeasurable.congr
      hrep.symm
  have hmap : Measure.map S μ =
      ENNReal.ofReal ((R ^ d)⁻¹) •
        (volume : Measure (Space d)).restrict D :=
    spatialAffine_map_restrict x₀ R hR O D hD
  have hmapLp : MemLp v 2 (Measure.map S μ) := by
    rw [hmap]
    exact hv.2.1.smul_measure ENNReal.ofReal_ne_top
  have hcomp : MemLp (fun x => v (S x)) 2 μ := by
    exact MemLp.comp_of_map hmapLp S.continuous.measurable.aemeasurable
  have henergy :
      fractionalEnergy s (S ⁻¹' D) (S ⁻¹' U) (fun x => a * v (S x)) < ∞ := by
    rw [fractionalEnergy_smul s a (S ⁻¹' D) (S ⁻¹' U)
      (fun x => v (S x)),
      fractionalEnergy_spatialAffine_aemeasurable s D U hD hU v hv.1
        x₀ R hR O]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hv.2.2)
  exact ⟨hmeas, hcomp.const_mul a, henergy⟩

end MemLocalEnergy

end MathLeanDirichletHeatKernelBounds.Internal
