/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications.InteriorComparisonL1Mass
import MathLeanDirichletHeatKernelBounds.Internal.Interior.ConstantTailFormula

/-! The physical local height and far tail after subtraction of the center constant. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications

open Filter MeasureTheory Metric Set
open scoped ENNReal

/-- The exact volume of a full centered backward cylinder. -/
theorem interior_cylinder_volume_eq
    {d : ℕ} (hd : 0 < d) (s t₀ : ℝ) (x₀ : Space d) {R : ℝ} (hR : 0 < R) :
    (volume : Measure (SpaceTime d)) (backwardInterval s t₀ R ×ˢ ball x₀ R) =
      ENNReal.ofReal (R ^ ((d : ℝ) + 2 * s) * (volume : Measure (Space d)).real (ball 0 1)) := by
  let I := backwardInterval s t₀ R
  let V := (volume : Measure (Space d)).real (ball 0 1)
  have hV : volume (ball (0 : Space d) 1) = ENNReal.ofReal V := by
    exact (ENNReal.ofReal_toReal measure_ball_lt_top.ne).symm
  have hI : (volume : Measure ℝ) I = ENNReal.ofReal (R ^ (2 * s)) := by
    rw [show I = Ioo (t₀ - R ^ (2 * s)) t₀ from rfl, Real.volume_Ioo, sub_sub_cancel]
  calc
    _ = volume I * volume (ball x₀ R) := by rw [spacetime_volume_eq_prod, Measure.prod_prod]
    _ = ENNReal.ofReal (R ^ ((d : ℝ) + 2 * s) * V) := by
      rw [hI, ball_volume_eq_radius_pow hd x₀ hR, hV,
        ← ENNReal.ofReal_mul (by positivity : 0 ≤ R ^ d),
        ← ENNReal.ofReal_mul (by positivity : 0 ≤ R ^ (2 * s)),
        Real.rpow_add hR, Real.rpow_natCast]
      congr 1
      ring

/-- The centered local mass bounds the size of the subtracted constant
from the original local essential height. -/
theorem interior_abs_center_constant_le
    {d : ℕ} (hd : 0 < d) {s t₀ R M E : ℝ} (hR : 0 < R) (hM : 0 ≤ M) (hE : 0 ≤ E)
    (x₀ : Space d) (u : SpaceTime d → ℝ) (a : ℝ) :
    let Q := backwardInterval s t₀ R ×ˢ ball x₀ R
    let V := (volume : Measure (Space d)).real (ball 0 1)
    AEStronglyMeasurable u (volume.restrict Q) →
    (∀ᵐ z ∂volume.restrict Q, |u z| ≤ M) →
    eLpNorm (fun z => u z - a) 1 (volume.restrict Q) ≤
      ENNReal.ofReal (R ^ ((d : ℝ) + 2 * s) * E) →
    |a| ≤ M + E / V := by
  intro Q V hu hHeight hCentered
  let μ := (volume : Measure (SpaceTime d)).restrict Q
  let U (z : SpaceTime d) := u z - a
  let P := R ^ ((d : ℝ) + 2 * s)
  have hP : 0 < P := Real.rpow_pos_of_pos hR _
  have hV : 0 < V := unit_ball_volume_real_pos hd
  have hVol : μ univ = ENNReal.ofReal (P * V) := by
    rw [show μ = volume.restrict Q from rfl, Measure.restrict_apply_univ]
    exact interior_cylinder_volume_eq hd s t₀ x₀ hR
  have hMass : eLpNorm u 1 μ ≤ ENNReal.ofReal (P * (V * M)) := by
    calc
      _ ≤ μ univ * ENNReal.ofReal M := by
        simpa only [Real.norm_eq_abs, ENNReal.toReal_one, inv_one, ENNReal.rpow_one] using
          (eLpNorm_le_of_ae_bound (p := (1 : ℝ≥0∞)) hu hHeight)
      _ = _ := by rw [hVol, ← ENNReal.ofReal_mul (by positivity), mul_assoc]
  have hA : eLpNorm (fun _ : SpaceTime d => a) 1 μ = ENNReal.ofReal (P * (V * |a|)) := by
    rw [eLpNorm_const' a one_ne_zero ENNReal.one_ne_top, ENNReal.toReal_one, div_one,
      ENNReal.rpow_one, Real.eNorm_eq_ofReal_abs, hVol, ← ENNReal.ofReal_mul (abs_nonneg _)]
    congr 1
    ring
  have hEq : (fun _ : SpaceTime d => a) = u + -U := by
    ext z
    simp only [Pi.add_apply, Pi.neg_apply, U]
    ring
  have hBound : ENNReal.ofReal (P * (V * |a|)) ≤ ENNReal.ofReal (P * (V * M + E)) := by
    rw [← hA, hEq, mul_add, ENNReal.ofReal_add (by positivity) (by positivity)]
    exact (eLpNorm_add_le (p := (1 : ℝ≥0∞)) le_rfl).trans
      (add_le_add hMass (by simpa only [eLpNorm_neg] using hCentered))
  have hBound' := ENNReal.toReal_mono ENNReal.ofReal_ne_top hBound
  rw [ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)] at hBound'
  have hMul := le_of_mul_le_mul_left hBound' hP
  calc
    |a| ≤ (V * M + E) / V := (le_div_iff₀ hV).2 (by simpa only [mul_comm |a| V] using hMul)
    _ = M + E / V := by rw [add_div, mul_comm V M, mul_div_cancel_right₀ _ hV.ne']

/-- Subtracting the actual center constant adds its exact constant tail. -/
theorem interior_tail_sub_const_le
    {d : ℕ} (hd : 0 < d) {s R T : ℝ} (hs : 0 < s) (hR : 0 < R) (hT : 0 ≤ T)
    (x₀ : Space d) (u : SpaceTime d → ℝ) (a t : ℝ)
    (hu : AEMeasurable (fun x => u (t, x)) volume)
    (hTail : tail s R x₀ u t ≤ ENNReal.ofReal T) :
    tail s R x₀ (fun z => u z - a) t ≤
      ENNReal.ofReal
        (T + |a| * ((d : ℝ) * (volume : Measure (Space d)).real (ball 0 1) / (2 * s))) := by
  have h := tail_add_le_ae s R x₀ (u := u) (v := fun _ => -a) t hu aemeasurable_const
  have hC := tail_const_eq hd hs R hR x₀ (-a) t
  rw [abs_neg] at hC
  change tail s R x₀ (fun z => u z + -a) t ≤ _
  rw [ENNReal.ofReal_add hT (by positivity)]
  exact h.trans (add_le_add hTail hC.le)

/-- A bound on the ordinary tail on almost every original time section
gives the identical bound on its essential time supremum. -/
theorem ordinaryTailTimeNorm_top_le_of_ae
    {d : ℕ} (s R : ℝ) (I : Set ℝ) (x₀ : Space d)
    (u : SpaceTime d → ℝ) (hu : AEStronglyMeasurable u (volume.restrict (I ×ˢ univ)))
    (T : ℝ≥0∞) (hT : ∀ᵐ t ∂volume.restrict I, tail s R x₀ u t ≤ T) :
    tailTimeNorm ∞ I s R x₀ u ≤ T := by
  have hEq : (fun t => tail s R x₀ u t) =ᵐ[volume.restrict I]
      fun t => tail s R x₀ (hu.mk u) t := by
    filter_upwards [ae_slices_of_ae_spacetime_restrict hu.ae_eq_mk] with t ht
    apply tail_congr_ae s R x₀ t
    change ∀ᵐ x : Space d ∂volume, u (t, x) = hu.mk u (t, x)
    simpa only [Measure.restrict_univ] using ht
  have hMeas := (measurable_tail_time s R x₀ hu.measurable_mk).aestronglyMeasurable.congr hEq.symm
  rw [tailTimeNorm, eLpNorm_exponent_top hMeas]
  apply eLpNormEssSup_le_of_ae_eNorm_bound
  simpa only [eNorm_eq_self] using hT

end MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications
