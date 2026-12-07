/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.Tails
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.EnergyTruncation

/-! Exact quantitative reduction of an exterior tail after a slice vanishes
almost everywhere on the larger ball. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open MeasureTheory Metric
open scoped ENNReal

variable {d : ℕ}

/-- The radius-reduction coefficient is strictly positive for positive radii,
independently of whether the exterior tail is finite. -/
theorem tail_radius_factor_pos (s r R : ℝ) (hr : 0 < r) (hR : 0 < R) :
    0 < ENNReal.ofReal ((r / R) ^ (2 * s)) := by
  exact ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (div_pos hr hR) _)

/-- If a spatial slice vanishes almost everywhere on the larger ball, its
unweighted exterior `lintegral` is unchanged when the ball radius increases.
This equality is in `ℝ≥0∞` and includes infinite integrals. -/
private theorem tail_exterior_lintegral_eq_of_ae_zero_on_ball
    (s r R : ℝ) (hrR : r ≤ R) (x₀ : Space d)
    (v : SpaceTime d → ℝ) (t : ℝ)
    (hzero : (fun y => v (t, y)) =ᵐ[(volume : Measure (Space d)).restrict
      (ball x₀ R)] 0) :
    (∫⁻ y in (ball x₀ r)ᶜ,
      ENNReal.ofReal (|v (t, y)| / ‖y - x₀‖ ^ ((d : ℝ) + 2 * s))) =
    (∫⁻ y in (ball x₀ R)ᶜ,
      ENNReal.ofReal (|v (t, y)| / ‖y - x₀‖ ^ ((d : ℝ) + 2 * s))) := by
  let A : Set (Space d) := (ball x₀ r)ᶜ
  let B : Set (Space d) := (ball x₀ R)ᶜ
  let F : Space d → ℝ≥0∞ := fun y =>
    ENNReal.ofReal (|v (t, y)| / ‖y - x₀‖ ^ ((d : ℝ) + 2 * s))
  have hBmeas : MeasurableSet B := Metric.isOpen_ball.measurableSet.compl
  have hInter : A ∩ B = B := by
    ext y
    simp only [A, B, Set.mem_inter_iff, Set.mem_compl_iff]
    constructor
    · exact And.right
    · intro hyR
      refine ⟨?_, hyR⟩
      intro hyr
      exact hyR (Metric.ball_subset_ball hrR hyr)
  have hDiff : A \ B = ball x₀ R \ ball x₀ r := by
    ext y
    simp only [A, B, Set.mem_sdiff, Set.mem_compl_iff, not_not, and_comm]
  have hzeroAnnulus :
      (fun y => v (t, y)) =ᵐ[(volume : Measure (Space d)).restrict
        (ball x₀ R \ ball x₀ r)] 0 :=
    ae_restrict_of_ae_restrict_of_subset Set.sdiff_subset hzero
  have hAnnulusZero :
      (∫⁻ y in ball x₀ R \ ball x₀ r, F y) = 0 := by
    calc
      (∫⁻ y in ball x₀ R \ ball x₀ r, F y) =
          ∫⁻ y in ball x₀ R \ ball x₀ r, (0 : ℝ≥0∞) := by
        apply lintegral_congr_ae
        filter_upwards [hzeroAnnulus] with y hy
        simp [F, hy]
      _ = 0 := by simp
  have hsplit := lintegral_inter_add_sdiff
    (μ := (volume : Measure (Space d))) F A hBmeas
  rw [hInter, hDiff, hAnnulusZero, add_zero] at hsplit
  simpa only [A, B, F] using hsplit.symm

/-- Exact tail-radius scaling when the slice vanishes almost everywhere on
the larger ball. No global measurability, integrability, or finite-tail
assumption is needed; the exterior lintegral may be infinite. -/
theorem tail_radius_eq_of_ae_zero_on_ball
    (s r R : ℝ) (hr : 0 < r) (hrR : r ≤ R)
    (x₀ : Space d) (v : SpaceTime d → ℝ) (t : ℝ)
    (hzero : (fun y => v (t, y)) =ᵐ[(volume : Measure (Space d)).restrict
      (ball x₀ R)] 0) :
    tail s r x₀ v t =
      ENNReal.ofReal ((r / R) ^ (2 * s)) * tail s R x₀ v t := by
  have hR : 0 < R := lt_of_lt_of_le hr hrR
  have hExterior := tail_exterior_lintegral_eq_of_ae_zero_on_ball
    s r R hrR x₀ v t hzero
  have hratio : 0 < r / R := div_pos hr hR
  have hratioPowNonneg : 0 ≤ (r / R) ^ (2 * s) :=
    Real.rpow_nonneg hratio.le _
  have hfactor :
      (r / R) ^ (2 * s) * R ^ (2 * s) = r ^ (2 * s) := by
    rw [Real.div_rpow hr.le hR.le]
    exact div_mul_cancel₀ _ (Real.rpow_pos_of_pos hR _).ne'
  unfold tail
  rw [hExterior]
  calc
    _ = ENNReal.ofReal ((r / R) ^ (2 * s) * R ^ (2 * s)) *
        (∫⁻ y in (ball x₀ R)ᶜ,
          ENNReal.ofReal (|v (t, y)| / ‖y - x₀‖ ^ ((d : ℝ) + 2 * s))) := by
      rw [hfactor]
    _ = (ENNReal.ofReal ((r / R) ^ (2 * s)) *
        ENNReal.ofReal (R ^ (2 * s))) *
          (∫⁻ y in (ball x₀ R)ᶜ,
            ENNReal.ofReal (|v (t, y)| / ‖y - x₀‖ ^ ((d : ℝ) + 2 * s))) := by
      rw [ENNReal.ofReal_mul hratioPowNonneg]
    _ = ENNReal.ofReal ((r / R) ^ (2 * s)) *
        (ENNReal.ofReal (R ^ (2 * s)) *
          ∫⁻ y in (ball x₀ R)ᶜ,
            ENNReal.ofReal (|v (t, y)| / ‖y - x₀‖ ^ ((d : ℝ) + 2 * s))) :=
      mul_assoc _ _ _

/-- Exact tail-radius scaling for the negative part of a function that is
almost everywhere nonnegative on the larger ball. -/
theorem negativePart_tail_radius_eq_of_ae_nonneg_on_ball
    (s r R : ℝ) (hr : 0 < r) (hrR : r ≤ R)
    (x₀ : Space d) (u : SpaceTime d → ℝ) (t : ℝ)
    (hNonneg : ∀ᵐ y ∂(volume : Measure (Space d)).restrict (ball x₀ R),
      0 ≤ u (t, y)) :
    tail s r x₀ (fun z => negativePart (u z)) t =
      ENNReal.ofReal ((r / R) ^ (2 * s)) *
        tail s R x₀ (fun z => negativePart (u z)) t := by
  have hzero :
      (fun y => negativePart (u (t, y))) =ᵐ[
        (volume : Measure (Space d)).restrict (ball x₀ R)] 0 := by
    filter_upwards [hNonneg] with y hy
    change max (-(u (t, y))) 0 = 0
    exact max_eq_right (neg_nonpos.mpr hy)
  exact tail_radius_eq_of_ae_zero_on_ball s r R hr hrR x₀
    (fun z => negativePart (u z)) t hzero

/-- The negative-part quantitative tail identity holds for almost every time
when the function is nonnegative almost everywhere on a spacetime cylinder. -/
theorem negativePart_tail_radius_eq_ae_time_of_ae_nonneg_cylinder
    (s r R : ℝ) (hr : 0 < r) (hrR : r ≤ R)
    (x₀ : Space d) (I : Set ℝ) (u : SpaceTime d → ℝ)
    (hNonneg : ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict
      (I ×ˢ ball x₀ R), 0 ≤ u z) :
    ∀ᵐ t ∂(volume : Measure ℝ).restrict I,
      tail s r x₀ (fun z => negativePart (u z)) t =
        ENNReal.ofReal ((r / R) ^ (2 * s)) *
          tail s R x₀ (fun z => negativePart (u z)) t := by
  have hslices := ae_slices_of_ae_spacetime_restrict hNonneg
  filter_upwards [hslices] with t ht
  exact negativePart_tail_radius_eq_of_ae_nonneg_on_ball
    s r R hr hrR x₀ u t ht

end MathLeanDirichletHeatKernelBounds.Internal
