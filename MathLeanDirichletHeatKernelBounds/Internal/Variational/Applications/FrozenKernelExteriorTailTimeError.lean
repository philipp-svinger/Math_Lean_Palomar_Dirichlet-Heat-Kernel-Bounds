/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications.FrozenKernelExteriorTailError
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.TailDecomposition
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications.FrozenKernelTimePairing
import MathLeanDirichletHeatKernelBounds.Internal.Interior.BufferedTailTimeNorm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The actual time-integrated exterior frozen-kernel
error. It consumes the spatial local-bound/original-tail estimate from
`FrozenKernelExteriorTailError`. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications

open MeasureTheory Set Metric
open MathLeanDirichletHeatKernelBounds.Internal
open MathLeanDirichletHeatKernelBounds.Internal.Interior
open scoped ENNReal

variable {d : ℕ}

/-- The actual far-region frozen-kernel error is integrable in time and space.
The local bound is joint AE on `I_R × B_R`; the only exterior control is the
original radius-one extended infinity-tail. Integrating the spatial free-ε
estimate contributes the factor `R^(2s)` from the time interval. -/
theorem frozenKernel_exteriorError_time_integrable_young_of_tail
    (hd : 0 < d) {s : ℝ} (hs : 0 < s) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (lambda Lambda : ℝ) (K : Kernel d),
        0 < lambda → lambda ≤ Lambda →
        IsEllipticKernel s lambda Lambda K →
        ∀ (t₀ : ℝ) (x₀ : Space d) (R U epsilon : ℝ),
          x₀ ∈ ball (0 : Space d) (1 / 2) →
          0 < R → R ≤ 1 / 8 → 0 ≤ U → 0 < epsilon →
          ∀ (u w : SpaceTime d → ℝ),
            AEStronglyMeasurable u
              ((volume : Measure (SpaceTime d)).restrict
                (Ioo (t₀ - R ^ (2 * s)) t₀ ×ˢ
                  (Set.univ : Set (Space d)))) →
            AEStronglyMeasurable w
              ((volume : Measure (SpaceTime d)).restrict
                (Ioo (t₀ - R ^ (2 * s)) t₀ ×ˢ
                  (Set.univ : Set (Space d)))) →
            (∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict
                (Ioo (t₀ - R ^ (2 * s)) t₀ ×ˢ ball x₀ R),
              |u z| ≤ U) →
            tailTimeNorm ∞ (Ioo (t₀ - R ^ (2 * s)) t₀) s 1
              (0 : Space d) u < ∞ →
            (∀ᵐ t ∂(volume : Measure ℝ).restrict
                (Ioo (t₀ - R ^ (2 * s)) t₀),
              MemHs s (fun x => w (t, x))) →
            (∀ᵐ t ∂(volume : Measure ℝ).restrict
                (Ioo (t₀ - R ^ (2 * s)) t₀),
              (fun x => w (t, x)) =ᵐ[
                (volume : Measure (Space d)).restrict (ball x₀ R)ᶜ]
                  (fun _ => 0)) →
            (∫⁻ t in Ioo (t₀ - R ^ (2 * s)) t₀,
              fractionalEnergy s Set.univ Set.univ (fun x => w (t, x))) < ∞ →
            Integrable
              (fun z : ℝ × (Space d × Space d) =>
                |u (z.1, z.2.1) - u (z.1, z.2.2)| *
                  |w (z.1, z.2.1)| *
                  |(frozenKernel K t₀ x₀ z.1 z.2.1 z.2.2).toReal -
                    (K z.1 z.2.1 z.2.2).toReal|)
              (((volume : Measure ℝ).restrict
                  (Ioo (t₀ - R ^ (2 * s)) t₀)).prod
                ((volume : Measure (Space d × Space d)).restrict
                  (ball x₀ R ×ˢ (ball (0 : Space d) 1)ᶜ))) ∧
            2 * (∫ z : ℝ × (Space d × Space d),
              |u (z.1, z.2.1) - u (z.1, z.2.2)| *
                |w (z.1, z.2.1)| *
                |(frozenKernel K t₀ x₀ z.1 z.2.1 z.2.2).toReal -
                  (K z.1 z.2.1 z.2.2).toReal|
              ∂((volume : Measure ℝ).restrict
                  (Ioo (t₀ - R ^ (2 * s)) t₀)).prod
                ((volume : Measure (Space d × Space d)).restrict
                  (ball x₀ R ×ˢ (ball (0 : Space d) 1)ᶜ))) ≤
              epsilon *
                  (∫⁻ t in Ioo (t₀ - R ^ (2 * s)) t₀,
                    fractionalEnergy s Set.univ Set.univ
                      (fun x => w (t, x))).toReal +
                (C * Lambda ^ 2 / epsilon) *
                  R ^ ((d : ℝ) + 4 * s) *
                    (U + (tailTimeNorm ∞
                      (Ioo (t₀ - R ^ (2 * s)) t₀) s 1
                        (0 : Space d) u).toReal) ^ 2 := by
  obtain ⟨C, hC, hSpatial⟩ :=
    frozenKernel_exteriorError_young_integral_of_tail hd hs
  refine ⟨C, hC, ?_⟩
  intro lambda Lambda K hlambda hlambdaLambda hK t₀ x₀ R U epsilon hx₀ hR hRsmall hU hepsilon u w
    hu hw hUlocal hOriginalTail hwHs hwzero hwEnergy
  let I : Set ℝ := Ioo (t₀ - R ^ (2 * s)) t₀
  let B : Set (Space d) := ball x₀ R
  let Y : Set (Space d) := (ball (0 : Space d) 1)ᶜ
  let μt : Measure ℝ := (volume : Measure ℝ).restrict I
  let μ4 : Measure (Space d × Space d) :=
    (volume : Measure (Space d × Space d)).restrict (B ×ˢ Y)
  let F : ℝ × (Space d × Space d) → ℝ := fun z =>
    |u (z.1, z.2.1) - u (z.1, z.2.2)| * |w (z.1, z.2.1)| *
      |(frozenKernel K t₀ x₀ z.1 z.2.1 z.2.2).toReal -
        (K z.1 z.2.1 z.2.2).toReal|
  let Ew : ℝ → ℝ := fun t =>
    (fractionalEnergy s Set.univ Set.univ (fun x => w (t, x))).toReal
  let Soriginal : ℝ :=
    (tailTimeNorm ∞ I s 1 (0 : Space d) u).toReal
  let g : ℝ → ℝ := fun t => ∫ z, F (t, z) ∂μ4
  let A : ℝ → ℝ := fun t =>
    epsilon * Ew t +
      (C * Lambda ^ 2 / epsilon) * R ^ ((d : ℝ) + 2 * s) *
        (U + Soriginal) ^ 2
  let : IsFiniteMeasure μt := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  have hUsec : ∀ᵐ t ∂μt,
      (fun x => u (t, x)) =ᵐ[volume] (fun x => hu.mk u (t, x)) := by
    simpa only [I, μt, Measure.restrict_univ, Filter.EventuallyEq] using
      ae_slices_of_ae_spacetime_restrict hu.ae_eq_mk
  have huAEMeas : ∀ᵐ t ∂μt,
      AEMeasurable (fun x => u (t, x)) (volume : Measure (Space d)) := by
    filter_upwards [hUsec] with t ht
    exact ((hu.measurable_mk.comp
      (measurable_const.prodMk measurable_id)).aemeasurable).congr ht.symm
  have hUboundSec := ae_slices_of_ae_spacetime_restrict (I := I) (D := B) hUlocal
  have htailSections := frozenKernel_ordinary_tail_sections I s 1 (0 : Space d) u hu hOriginalTail
  have hdelta : Measurable
      (fun z : ℝ × (Space d × Space d) =>
        (frozenKernel K t₀ x₀ z.1 z.2.1 z.2.2).toReal -
          (K z.1 z.2.1 z.2.2).toReal) := by
    exact (ENNReal.measurable_toReal.comp
      (frozenKernel_measurable hK t₀ x₀)).sub
        (ENNReal.measurable_toReal.comp hK.1)
  obtain ⟨hUx, hUy⟩ := frozenKernel_timePair_coordinates I (B ×ˢ Y) hu
  have hWx := (frozenKernel_timePair_coordinates I (B ×ˢ Y) hw).1
  have hFmeas : AEStronglyMeasurable F (μt.prod μ4) :=
    ((continuous_abs.comp_aestronglyMeasurable (hUx.sub hUy)).mul
      (continuous_abs.comp_aestronglyMeasurable hWx)).mul
        (continuous_abs.comp_aestronglyMeasurable hdelta.aestronglyMeasurable)
  obtain ⟨hEwInt, hEwTotal⟩ := frozenKernel_fractionalEnergy_time_integrable
    s I univ univ w hw hwEnergy
  have hintervalLength : μt.real Set.univ = R ^ (2 * s) := by
    have hpow : 0 ≤ R ^ (2 * s) := Real.rpow_nonneg hR.le _
    have hIvolume : (volume : Measure ℝ) I = ENNReal.ofReal (R ^ (2 * s)) := by
      dsimp [I]
      rw [Real.volume_Ioo]
      congr 1
      ring
    change ((((volume : Measure ℝ).restrict I) Set.univ).toReal) = _
    rw [Measure.restrict_apply_univ, hIvolume, ENNReal.toReal_ofReal hpow]
  have hRadialExterior :
      R ^ ((d : ℝ) + 2 * s) * R ^ (2 * s) =
        R ^ ((d : ℝ) + 4 * s) := by
    rw [← Real.rpow_add hR]
    congr 1
    ring
  have hAInt : Integrable A μt := by
    exact (hEwInt.const_mul epsilon).add (integrable_const _)
  have hSlice : ∀ᵐ t ∂μt, Integrable (fun z => F (t, z)) μ4 ∧ 2 * g t ≤ A t := by
    filter_upwards [huAEMeas, hUboundSec, htailSections, hwHs, hwzero]
      with t humeas hlocal htail hwhs hzero
    obtain ⟨hInt, hBound⟩ := hSpatial lambda Lambda K hlambda hlambdaLambda hK
      t₀ t x₀ R U epsilon hx₀ hR hRsmall hU hepsilon
      u (fun x => w (t, x)) humeas hlocal htail.1 hwhs hzero
    refine ⟨hInt, hBound.trans ?_⟩
    have hSq : (U + (tail s 1 (0 : Space d) u t).toReal) ^ 2 ≤ (U + Soriginal) ^ 2 :=
      (sq_le_sq₀ (by positivity) (by dsimp [Soriginal]; positivity)).2 (add_le_add le_rfl htail.2)
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hSq (by positivity))
  obtain ⟨hFInt, hTimeBound⟩ := frozenKernel_integrable_prod_of_section_bound F hFmeas
    (by intro z; dsimp [F]; positivity) (by norm_num : (1 : ℝ) ≤ 2) hAInt hSlice
  have hATotal : (∫ t, A t ∂μt) =
      epsilon * (∫⁻ t,
        fractionalEnergy s Set.univ Set.univ (fun x => w (t, x)) ∂μt).toReal +
      (C * Lambda ^ 2 / epsilon) * R ^ ((d : ℝ) + 4 * s) *
        (U + Soriginal) ^ 2 := by
    dsimp [A]
    rw [integral_add (hEwInt.const_mul _) (integrable_const _),
      integral_const_mul, integral_const, smul_eq_mul, hEwTotal,
      hintervalLength]
    calc
      _ = epsilon * (∫⁻ t,
            fractionalEnergy s Set.univ Set.univ
              (fun x => w (t, x)) ∂μt).toReal +
          (C * Lambda ^ 2 / epsilon) *
            (R ^ ((d : ℝ) + 2 * s) * R ^ (2 * s)) *
              (U + Soriginal) ^ 2 := by ring
      _ = _ := by rw [hRadialExterior]
  refine ⟨?_, ?_⟩
  · simpa only [F, μt, μ4, I, B, Y] using hFInt
  · simpa only [μt, I, Soriginal] using hTimeBound.trans_eq hATotal

end MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications
end
