/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.Tails
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.EnergyTruncation

/-! Negative-tail comparison across radii after positivity on the larger ball.
The generic lemma only assumes that the spatial slice vanishes almost
everywhere on the larger ball; all exterior integrals remain extended. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open MeasureTheory Metric
open scoped ENNReal

variable {d : ℕ}

/-- If a slice vanishes almost everywhere on the larger ball, its ordinary
tails at two ordered positive radii compare just by their radius factors.
The exterior `lintegral` is equal at both radii, including when it is infinite. -/
theorem tail_radius_le_of_ae_zero_on_ball
    (s r R : ℝ) (hs : 0 < s) (hr : 0 < r) (hrR : r ≤ R)
    (x₀ : Space d) (v : SpaceTime d → ℝ) (t : ℝ)
    (hzero : (fun y => v (t, y)) =ᵐ[(volume : Measure (Space d)).restrict
      (ball x₀ R)] 0) :
    tail s r x₀ v t ≤ tail s R x₀ v t := by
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
  have hsplit := lintegral_inter_add_sdiff (μ := (volume : Measure (Space d))) F A hBmeas
  rw [hInter, hDiff, hAnnulusZero, add_zero] at hsplit
  have hExterior :
      (∫⁻ y in (ball x₀ r)ᶜ,
        ENNReal.ofReal (|v (t, y)| / ‖y - x₀‖ ^ ((d : ℝ) + 2 * s))) =
      ∫⁻ y in (ball x₀ R)ᶜ,
        ENNReal.ofReal (|v (t, y)| / ‖y - x₀‖ ^ ((d : ℝ) + 2 * s)) := by
    simpa only [A, B, F] using hsplit.symm
  have hpow : r ^ (2 * s) ≤ R ^ (2 * s) :=
    Real.rpow_le_rpow hr.le hrR (mul_nonneg (by norm_num) hs.le)
  unfold tail
  rw [hExterior]
  exact mul_le_mul_of_nonneg_right
    (ENNReal.ofReal_le_ofReal hpow) bot_le

/-- Nonnegativity of a slice on the larger ball makes its negative-part tail
no larger at a smaller positive radius. -/
theorem negativePart_tail_radius_le_of_ae_nonneg_on_ball
    (s r R : ℝ) (hs : 0 < s) (hr : 0 < r) (hrR : r ≤ R)
    (x₀ : Space d) (u : SpaceTime d → ℝ) (t : ℝ)
    (hNonneg : ∀ᵐ y ∂(volume : Measure (Space d)).restrict (ball x₀ R),
      0 ≤ u (t, y)) :
    tail s r x₀ (fun z => negativePart (u z)) t ≤
      tail s R x₀ (fun z => negativePart (u z)) t := by
  have hzero :
      (fun y => negativePart (u (t, y))) =ᵐ[
        (volume : Measure (Space d)).restrict (ball x₀ R)] 0 := by
    filter_upwards [hNonneg] with y hy
    change max (-(u (t, y))) 0 = 0
    exact max_eq_right (neg_nonpos.mpr hy)
  exact tail_radius_le_of_ae_zero_on_ball s r R hs hr hrR x₀
    (fun z => negativePart (u z)) t hzero

/-- A nonnegative cylinder solution has the negative-tail radius comparison
for almost every time. The solution equation is unnecessary for this purely
measure-theoretic consequence of its cylinder nonnegativity. -/
theorem negativePart_tail_radius_le_ae_time_of_ae_nonneg_cylinder
    (s r R : ℝ) (hs : 0 < s) (hr : 0 < r) (hrR : r ≤ R)
    (x₀ : Space d) (I : Set ℝ) (u : SpaceTime d → ℝ)
    (hNonneg : ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict
      (I ×ˢ ball x₀ R), 0 ≤ u z) :
    ∀ᵐ t ∂(volume : Measure ℝ).restrict I,
      tail s r x₀ (fun z => negativePart (u z)) t ≤
        tail s R x₀ (fun z => negativePart (u z)) t := by
  have hslices := ae_slices_of_ae_spacetime_restrict hNonneg
  filter_upwards [hslices] with t ht
  exact negativePart_tail_radius_le_of_ae_nonneg_on_ball
    s r R hs hr hrR x₀ u t ht

end MathLeanDirichletHeatKernelBounds.Internal
