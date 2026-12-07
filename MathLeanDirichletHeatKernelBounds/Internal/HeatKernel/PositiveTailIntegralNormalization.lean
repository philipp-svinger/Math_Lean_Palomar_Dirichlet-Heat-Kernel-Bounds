/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.TailDecomposition
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Prod

/-! The exact positive tail integral used in the cited Harnack inequality. -/

public section

namespace MathLeanDirichletHeatKernelBounds.Internal

open MeasureTheory Filter Metric Set
open scoped ENNReal

/-- For a nonnegative profile, the time-(L^1) tail norm is the weighted
integral over the actual donor region with the same power of its radius. -/
theorem positive_tailTimeNorm_one_eq_lintegral
    {d : ℕ} (s r : ℝ) (x₀ : Space d) (I : Set ℝ) (u : SpaceTime d → ℝ)
    (hu : AEMeasurable u (volume.restrict (I ×ˢ (ball x₀ r)ᶜ)))
    (hPos : 0 ≤ᵐ[volume.restrict (I ×ˢ (ball x₀ r)ᶜ)] u) :
    tailTimeNorm 1 I s r x₀ u =
      ENNReal.ofReal (r ^ (2 * s)) *
        ∫⁻ z in I ×ˢ (ball x₀ r)ᶜ,
          ENNReal.ofReal (u z / ‖z.2 - x₀‖ ^ ((d : ℝ) + 2 * s)) := by
  let E := (ball x₀ r)ᶜ
  let μ := (volume : Measure ℝ).restrict I
  let ν := (volume : Measure (Space d)).restrict E
  let c := ENNReal.ofReal (r ^ (2 * s))
  let F (z : SpaceTime d) := ENNReal.ofReal (|u z| / ‖z.2 - x₀‖ ^ ((d : ℝ) + 2 * s))
  let G (z : SpaceTime d) := ENNReal.ofReal (u z / ‖z.2 - x₀‖ ^ ((d : ℝ) + 2 * s))
  have hProd : μ.prod ν = volume.restrict (I ×ˢ E) :=
    Measure.prod_restrict I E
  have hPow : Measurable (fun z : SpaceTime d => ‖z.2 - x₀‖ ^ ((d : ℝ) + 2 * s)) :=
    ((continuous_snd.sub continuous_const).norm.measurable).pow_const _
  have hF : AEMeasurable F (μ.prod ν) := by
    rw [hProd]
    have hAbs : AEMeasurable (fun z : SpaceTime d => |u z|)
        (volume.restrict (I ×ˢ E)) := continuous_abs.measurable.comp_aemeasurable hu
    exact (hAbs.div hPow.aemeasurable).ennreal_ofReal
  have hAE : F =ᵐ[volume.restrict (I ×ˢ E)] G := by
    filter_upwards [hPos] with z hz
    simp only [F, G, abs_of_nonneg hz]
  have hTailMeas : AEMeasurable (tail s r x₀ u) μ := by
    change AEMeasurable (fun t : ℝ => c * (∫⁻ y, F (t,y) ∂ν)) μ
    exact aemeasurable_const.mul hF.lintegral_prod_right'
  rw [tailTimeNorm, eLpNorm_one_eq_lintegral_eNorm hTailMeas.aestronglyMeasurable]
  simp only [eNorm_eq_self]
  change (∫⁻ t, c * (∫⁻ y, F (t,y) ∂ν) ∂μ) =
    c * (∫⁻ z in I ×ˢ E, G z)
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_prod F hF, hProd]
  exact congrArg (c * ·) (lintegral_congr_ae hAE)

/-- Finiteness of the positive tail makes the real donor integral well-defined. Dividing by the
interval length gives the time average. -/
theorem positive_tailTimeNorm_one_toReal_eq_integral
    {d : ℕ} (s r : ℝ) (hr : 0 < r) (x₀ : Space d) (I : Set ℝ) (u : SpaceTime d → ℝ)
    (hu : AEMeasurable u (volume.restrict (I ×ˢ (ball x₀ r)ᶜ)))
    (hPos : 0 ≤ᵐ[volume.restrict (I ×ˢ (ball x₀ r)ᶜ)] u)
    (hFinite : tailTimeNorm 1 I s r x₀ u < ⊤) :
    let A := I ×ˢ (ball x₀ r)ᶜ
    let g (z : SpaceTime d) := u z / ‖z.2 - x₀‖ ^ ((d : ℝ) + 2 * s)
    IntegrableOn g A ∧
      (tailTimeNorm 1 I s r x₀ u).toReal = r ^ (2 * s) * ∫ z in A, g z := by
  intro A g
  let μ : Measure (SpaceTime d) := volume.restrict A
  have hPosg : 0 ≤ᵐ[μ] g := by
    filter_upwards [hPos] with z hz
    exact div_nonneg hz (Real.rpow_nonneg (norm_nonneg _) _)
  have hPow : Measurable (fun z : SpaceTime d => ‖z.2 - x₀‖ ^ ((d : ℝ) + 2 * s)) :=
    ((continuous_snd.sub continuous_const).norm.measurable).pow_const _
  have hg : AEMeasurable g μ := hu.div hPow.aemeasurable
  have hEq := positive_tailTimeNorm_one_eq_lintegral s r x₀ I u hu hPos
  change tailTimeNorm 1 I s r x₀ u = ENNReal.ofReal (r ^ (2 * s)) *
      (∫⁻ z, ENNReal.ofReal (g z) ∂μ) at hEq
  have hC : 0 < ENNReal.ofReal (r ^ (2 * s)) := ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hr _)
  have hIntFin : (∫⁻ z, ENNReal.ofReal (g z) ∂μ) < ⊤ := by
    rw [hEq, ENNReal.mul_lt_top_iff] at hFinite
    rcases hFinite with h | h | h
    · exact h.2
    · exact False.elim (hC.ne' h)
    · exact h ▸ ENNReal.zero_lt_top
  have hInt : Integrable g μ :=
    ⟨hg.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hPosg).2 hIntFin⟩
  refine ⟨hInt, ?_⟩
  rw [hEq, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.rpow_nonneg hr.le _),
    integral_eq_lintegral_of_nonneg_ae hPosg hg.aestronglyMeasurable]


end MathLeanDirichletHeatKernelBounds.Internal
