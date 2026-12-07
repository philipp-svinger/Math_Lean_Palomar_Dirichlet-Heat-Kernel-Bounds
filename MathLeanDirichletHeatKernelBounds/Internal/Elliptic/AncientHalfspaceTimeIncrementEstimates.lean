/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.AncientHalfspaceHolderRepresentative
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.AncientParabolicWindow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The two applications of the flat parabolic estimate in the ancient
time-increment argument. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open MeasureTheory Metric Set
open scoped ENNReal

private theorem ancient_cylinder_measurable
    {d : ℕ} (s R : ℝ) : MeasurableSet (cylinder s (univ : Set (Space d)) R) :=
  (isOpen_Ioo.prod (isOpen_univ.inter isOpen_ball)).measurableSet

/-- The first parabolic estimate lowers the growth exponent of a backward
time quotient by `s` on the original cylinders. -/
theorem ancient_halfspace_time_increment_growth_exists
    {d : ℕ} {s γ C M : ℝ} (hs : 0 < s) (hC : 0 ≤ C) (hM : 0 ≤ M)
    (v : SpaceTime d → ℝ)
    (hPair : ∀ R : ℝ, 1 ≤ R →
      let Q := Ioo (-(R ^ (2 * s) / 8)) 0 ×ˢ ball (0 : Space d) (R / 32)
      ∀ z ∈ Q, ∀ w ∈ Q, |v z - v w| ≤ C * M * R ^ (γ - s) *
        (‖z.2 - w.2‖ ^ s + |z.1 - w.1| ^ (1 / 2 : ℝ))) :
    ∃ M' : ℝ, 0 ≤ M' ∧ ∀ τ ∈ Ioo (-1 : ℝ) 0,
      let w : SpaceTime d → ℝ := fun z => (v (z.1 + τ, z.2) - v z) / |τ| ^ (1 / 2 : ℝ)
      (∀ R : ℝ, 1 ≤ R → AEStronglyMeasurable w
        (volume.restrict (Ioo (-(R ^ (2 * s))) 0 ×ˢ univ))) →
      ∀ R : ℝ, 1 ≤ R →
        eLpNorm w ∞ (volume.restrict (cylinder s (univ : Set (Space d)) R)) ≤
          ENNReal.ofReal (M' * R ^ max 0 (γ - s)) := by
  obtain ⟨L, hL, hWindow⟩ := exists_ancient_enlarged_cylinder_for_backward_shifts (d := d) hs
  have hL₀ : 0 ≤ L := zero_le_one.trans hL
  let M' := C * M * L ^ (γ - s)
  have hM' : 0 ≤ M' := mul_nonneg (mul_nonneg hC hM) (Real.rpow_nonneg hL₀ _)
  refine ⟨M', hM', ?_⟩
  intro τ hτ w hMeas R hR
  let Q := cylinder s (univ : Set (Space d)) R
  have hR₀ : 0 ≤ R := zero_le_one.trans hR
  have hLR : 1 ≤ L * R := one_le_mul_of_one_le_of_one_le hL hR
  have hDen : 0 < |τ| ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos (abs_pos.mpr hτ.2.ne) _
  have hSub : Q ⊆ Ioo (-(R ^ (2 * s))) 0 ×ˢ (univ : Set (Space d)) :=
    fun _ hz => ⟨hz.1, mem_univ _⟩
  have hwMeas := (hMeas R hR).mono_measure (Measure.restrict_mono hSub le_rfl)
  rw [eLpNorm_exponent_top hwMeas]
  apply eLpNormEssSup_le_of_ae_bound
  filter_upwards [ae_restrict_mem (ancient_cylinder_measurable (d := d) s R)] with z hz
  obtain ⟨hzIn, hzShift⟩ := hWindow R hR z hz
  have hStep := hPair (L * R) hLR (z.1 + τ, z.2) (hzShift τ hτ) z hzIn
  change |v (z.1 + τ, z.2) - v z| ≤ C * M * (L * R) ^ (γ - s) *
    (‖z.2 - z.2‖ ^ s + |z.1 + τ - z.1| ^ (1 / 2 : ℝ)) at hStep
  rw [sub_self, norm_zero, Real.zero_rpow hs.ne', zero_add, add_sub_cancel_left] at hStep
  have hw : ‖w z‖ ≤ C * M * (L * R) ^ (γ - s) := by
    change |(v (z.1 + τ, z.2) - v z) / |τ| ^ (1 / 2 : ℝ)| ≤ _
    rw [abs_div, abs_of_pos hDen]
    exact (div_le_iff₀ hDen).2 hStep
  calc
    ‖w z‖ ≤ C * M * (L * R) ^ (γ - s) := hw
    _ = M' * R ^ (γ - s) := by
      rw [Real.mul_rpow hL₀ hR₀, ← mul_assoc (C * M)]
    _ ≤ M' * R ^ max 0 (γ - s) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hR (le_max_right _ _)) hM'

/-- The second parabolic estimate gives the required decay of spatial
pairs at each equal time. -/
theorem ancient_halfspace_spatial_pair_decay_exists
    {d : ℕ} {s γ C M : ℝ} (hs : 0 < s) (hC : 0 ≤ C) (hM : 0 ≤ M)
    (w : SpaceTime d → ℝ)
    (hPair : ∀ R : ℝ, 1 ≤ R →
      let Q := Ioo (-(R ^ (2 * s) / 8)) 0 ×ˢ ball (0 : Space d) (R / 32)
      ∀ z ∈ Q, ∀ z' ∈ Q, |w z - w z'| ≤ C * M * R ^ (max 0 (γ - s) - s) *
        (‖z.2 - z'.2‖ ^ s + |z.1 - z'.1| ^ (1 / 2 : ℝ))) :
    ∃ A : ℝ, ∀ R : ℝ, 1 ≤ R → ∀ t ∈ Ioo (-(R ^ (2 * s))) 0,
      ∀ x ∈ ball (0 : Space d) R, ∀ y ∈ ball (0 : Space d) R,
      |w (t, x) - w (t, y)| ≤ A * (R ^ (γ - 2 * s) + R ^ (-s)) * ‖x - y‖ ^ s := by
  obtain ⟨L, hL, hWindow⟩ := exists_ancient_enlarged_cylinder_for_backward_shifts (d := d) hs
  have hL₀ : 0 ≤ L := zero_le_one.trans hL
  let β := max 0 (γ - s)
  let A := C * M * L ^ (β - s)
  have hA : 0 ≤ A := mul_nonneg (mul_nonneg hC hM) (Real.rpow_nonneg hL₀ _)
  refine ⟨A, ?_⟩
  intro R hR t ht x hx y hy
  have hR₀ : 0 ≤ R := zero_le_one.trans hR
  have hLR : 1 ≤ L * R := one_le_mul_of_one_le_of_one_le hL hR
  have hxR : (t, x) ∈ cylinder s (univ : Set (Space d)) R := ⟨ht, mem_univ _, hx⟩
  have hyR : (t, y) ∈ cylinder s (univ : Set (Space d)) R := ⟨ht, mem_univ _, hy⟩
  have hEstimate := hPair (L * R) hLR (t, x) (hWindow R hR (t, x) hxR).1
    (t, y) (hWindow R hR (t, y) hyR).1
  change |w (t, x) - w (t, y)| ≤ C * M * (L * R) ^ (β - s) *
    (‖x - y‖ ^ s + |t - t| ^ (1 / 2 : ℝ)) at hEstimate
  rw [sub_self, abs_zero, Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0), add_zero] at hEstimate
  have hPower : R ^ (β - s) ≤ R ^ (γ - 2 * s) + R ^ (-s) := by
    by_cases hγ : γ ≤ s
    · have hβ : β - s = -s := by
        dsimp only [β]
        rw [max_eq_left (sub_nonpos.mpr hγ), zero_sub]
      rw [hβ]
      exact le_add_of_nonneg_left (Real.rpow_nonneg hR₀ _)
    · have hβ : β - s = γ - 2 * s := by
        dsimp only [β]
        rw [max_eq_right (sub_nonneg.mpr (le_of_not_ge hγ))]
        ring
      rw [hβ]
      exact le_add_of_nonneg_right (Real.rpow_nonneg hR₀ _)
  calc
    |w (t, x) - w (t, y)| ≤ C * M * (L * R) ^ (β - s) * ‖x - y‖ ^ s := hEstimate
    _ = A * R ^ (β - s) * ‖x - y‖ ^ s := by
      rw [Real.mul_rpow hL₀ hR₀, ← mul_assoc (C * M)]
    _ ≤ A * (R ^ (γ - 2 * s) + R ^ (-s)) * ‖x - y‖ ^ s :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPower hA)
        (Real.rpow_nonneg (norm_nonneg _) _)

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic
