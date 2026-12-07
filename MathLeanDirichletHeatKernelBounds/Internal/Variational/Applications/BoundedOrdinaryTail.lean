/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.Tails
public import Mathlib.MeasureTheory.Function.LpSpace.Basic

/-! Joint essential boundedness gives a uniform bound and every finite-interval
time `Lp` class for the actual ordinary tail. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications

open MeasureTheory Set Metric
open scoped ENNReal
open MathLeanDirichletHeatKernelBounds.Internal

variable {d : ℕ}

private theorem ordinary_tail_bound_of_slice_bound (hd : 0 < d) {s : ℝ}
    (hs : 0 < s) {R U : ℝ} (hR : 0 < R) (hU : 0 ≤ U)
    (x₀ : Space d) (g : Space d → ℝ)
    (hbound : ∀ᵐ y ∂(volume : Measure (Space d)), |g y| ≤ U) :
    ENNReal.ofReal (R ^ (2 * s)) *
      ∫⁻ y in (ball x₀ R)ᶜ,
        ENNReal.ofReal (|g y| / ‖y - x₀‖ ^ ((d : ℝ) + 2 * s)) ≤
      ENNReal.ofReal
        (((d : ℝ) * (volume : Measure (Space d)).real (ball 0 1) / (2 * s)) * U) := by
  let beta : ℝ := -(d : ℝ) - 2 * s
  let C : ℝ := (d : ℝ) * (volume : Measure (Space d)).real (ball 0 1) / (2 * s)
  have hbeta : beta < -(d : ℝ) := by
    dsimp [beta]
    linarith
  have hrad : (∫⁻ y in (ball x₀ R)ᶜ,
      ENNReal.ofReal (‖y - x₀‖ ^ beta)) =
      ENNReal.ofReal ((d : ℝ) * (volume : Measure (Space d)).real (ball 0 1) *
        (R ^ (-2 * s) / (2 * s))) := by
    rw [lintegral_norm_rpow_compl_ball hd hbeta x₀ hR]
    have hnum : (d : ℝ) + beta = -2 * s := by dsimp [beta]; ring
    have hden : -(d : ℝ) - beta = 2 * s := by dsimp [beta]; ring
    rw [hnum, hden]
  have hpoint : ∀ᵐ y ∂(volume : Measure (Space d)).restrict (ball x₀ R)ᶜ,
      ENNReal.ofReal (|g y| / ‖y - x₀‖ ^ ((d : ℝ) + 2 * s)) ≤
        ENNReal.ofReal U * ENNReal.ofReal (‖y - x₀‖ ^ beta) := by
    filter_upwards [ae_restrict_mem isOpen_ball.measurableSet.compl,
      ae_restrict_of_ae hbound] with y hy hb
    have hdist : 0 < ‖y - x₀‖ := by
      have hnot : ¬ ‖y - x₀‖ < R := by
        simpa only [Set.mem_compl_iff, mem_ball, dist_eq_norm] using hy
      exact lt_of_lt_of_le hR (le_of_not_gt hnot)
    have hreal : |g y| / ‖y - x₀‖ ^ ((d : ℝ) + 2 * s) ≤
        U * ‖y - x₀‖ ^ beta := by
      have hexp : beta = -((d : ℝ) + 2 * s) := by dsimp [beta]; ring
      rw [hexp, Real.rpow_neg hdist.le, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right hb
        (inv_nonneg.mpr (Real.rpow_nonneg (norm_nonneg _) _))
    calc
      _ ≤ ENNReal.ofReal (U * ‖y - x₀‖ ^ beta) := ENNReal.ofReal_le_ofReal hreal
      _ = _ := ENNReal.ofReal_mul hU
  have hlin : (∫⁻ y in (ball x₀ R)ᶜ,
      ENNReal.ofReal (|g y| / ‖y - x₀‖ ^ ((d : ℝ) + 2 * s))) ≤
      ENNReal.ofReal U *
        ENNReal.ofReal ((d : ℝ) * (volume : Measure (Space d)).real (ball 0 1) *
          (R ^ (-2 * s) / (2 * s))) := by
    calc
      _ ≤ ∫⁻ y in (ball x₀ R)ᶜ,
          ENNReal.ofReal U * ENNReal.ofReal (‖y - x₀‖ ^ beta) := lintegral_mono_ae hpoint
      _ = ENNReal.ofReal U *
          (∫⁻ y in (ball x₀ R)ᶜ, ENNReal.ofReal (‖y - x₀‖ ^ beta)) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ = _ := by rw [hrad]
  have hcancel : R ^ (2 * s) * R ^ (-2 * s) = 1 := by
    rw [← Real.rpow_add hR]
    have hexp : 2 * s + -2 * s = 0 := by ring
    rw [hexp, Real.rpow_zero]
  have hRpow : 0 ≤ R ^ (2 * s) := Real.rpow_nonneg hR.le _
  have hprod : ENNReal.ofReal (R ^ (2 * s)) *
      (ENNReal.ofReal U * ENNReal.ofReal
        ((d : ℝ) * (volume : Measure (Space d)).real (ball 0 1) *
          (R ^ (-2 * s) / (2 * s)))) = ENNReal.ofReal (C * U) := by
    rw [← ENNReal.ofReal_mul hU, ← ENNReal.ofReal_mul hRpow]
    congr 1
    dsimp [C]
    rw [div_eq_mul_inv]
    calc
      R ^ (2 * s) *
          (U * ((d : ℝ) * (volume : Measure (Space d)).real (ball 0 1) *
            (R ^ (-2 * s) * (2 * s)⁻¹))) =
        (((d : ℝ) * (volume : Measure (Space d)).real (ball 0 1) / (2 * s)) * U) *
          (R ^ (2 * s) * R ^ (-2 * s)) := by ring
      _ = _ := by rw [hcancel, mul_one]
  calc
    _ ≤ ENNReal.ofReal (R ^ (2 * s)) *
        (ENNReal.ofReal U * ENNReal.ofReal
          ((d : ℝ) * (volume : Measure (Space d)).real (ball 0 1) *
            (R ^ (-2 * s) / (2 * s)))) :=
      mul_le_mul_of_nonneg_left hlin zero_le
    _ = _ := hprod

/-- A jointly a.e. bounded function has a uniformly bounded actual ordinary
tail, which belongs to every time `Lp` class on each finite open interval. The
constant is chosen before the interval, center, radius, bound, exponent, or data. -/
theorem bounded_ordinary_tail_time_memLp_all (hd : 0 < d) {s : ℝ} (hs : 0 < s) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (a b : ℝ), a < b → ∀ (x₀ : Space d) (R U : ℝ), 0 < R → 0 ≤ U →
        ∀ (p : ℝ≥0∞) (u : SpaceTime d → ℝ),
          AEStronglyMeasurable u
            ((volume : Measure (SpaceTime d)).restrict
              (Ioo a b ×ˢ (Set.univ : Set (Space d)))) →
          (∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict
              (Ioo a b ×ˢ (Set.univ : Set (Space d))), |u z| ≤ U) →
          (∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioo a b),
            tail s R x₀ u t ≤ ENNReal.ofReal (C * U)) ∧
          (∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioo a b), tail s R x₀ u t < ∞) ∧
          MemLp (fun t => (tail s R x₀ u t).toReal) p
            ((volume : Measure ℝ).restrict (Ioo a b)) := by
  let C : ℝ := (d : ℝ) * (volume : Measure (Space d)).real (ball 0 1) / (2 * s)
  have hC : 0 < C := by
    dsimp [C]
    exact div_pos
      (mul_pos (Nat.cast_pos.mpr hd) (unit_ball_volume_real_pos hd))
      (by linarith)
  refine ⟨C, hC, ?_⟩
  intro a b hab x₀ R U hR hU p u hu huBound
  let I : Set ℝ := Ioo a b
  let μI : Measure ℝ := (volume : Measure ℝ).restrict I
  let v : SpaceTime d → ℝ := hu.mk u
  have hvm : Measurable v := hu.measurable_mk
  have hrep := ae_slices_of_ae_spacetime_restrict hu.ae_eq_mk
  have hbound := ae_slices_of_ae_spacetime_restrict huBound
  have hrep' : ∀ᵐ t ∂μI,
      (fun y : Space d => u (t, y)) =ᵐ[volume] (fun y => v (t, y)) := by
    simpa only [I, μI, Measure.restrict_univ, Filter.EventuallyEq] using hrep
  have hbound' : ∀ᵐ t ∂μI,
      ∀ᵐ y ∂(volume : Measure (Space d)), |u (t, y)| ≤ U := by
    simpa only [I, μI, Measure.restrict_univ] using hbound
  have htailRepBound : ∀ᵐ t ∂μI,
      tail s R x₀ v t ≤ ENNReal.ofReal (C * U) := by
    filter_upwards [hrep', hbound'] with t ht hb
    have hbv : ∀ᵐ y ∂(volume : Measure (Space d)), |v (t, y)| ≤ U := by
      filter_upwards [ht, hb] with y hy hy'
      rw [← hy]
      exact hy'
    have hboundSlice := ordinary_tail_bound_of_slice_bound hd hs hR hU x₀
      (fun y => v (t, y)) hbv
    simpa only [tail, C] using hboundSlice
  have htailRepMeas : Measurable (fun t => tail s R x₀ v t) :=
    measurable_tail_time s R x₀ hvm
  have htailEq : (fun t => tail s R x₀ u t) =ᵐ[μI]
      (fun t => tail s R x₀ v t) := by
    filter_upwards [hrep'] with t ht
    exact tail_congr_ae s R x₀ t ht
  have htailBound : ∀ᵐ t ∂μI,
      tail s R x₀ u t ≤ ENNReal.ofReal (C * U) := by
    filter_upwards [htailEq, htailRepBound] with t ht hb
    rw [ht]
    exact hb
  have htailFinite : ∀ᵐ t ∂μI, tail s R x₀ u t < ∞ := by
    filter_upwards [htailBound] with t ht
    exact lt_of_le_of_lt ht ENNReal.ofReal_lt_top
  have htailRealMeas : AEStronglyMeasurable
      (fun t => (tail s R x₀ u t).toReal) μI := by
    apply ((ENNReal.measurable_toReal.comp htailRepMeas).aestronglyMeasurable.restrict).congr
    filter_upwards [htailEq] with t ht
    exact congrArg ENNReal.toReal ht.symm
  have htailNorm : ∀ᵐ t ∂μI,
      ‖(tail s R x₀ u t).toReal‖ ≤ C * U := by
    filter_upwards [htailBound] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
    have ht' := ENNReal.toReal_mono ENNReal.ofReal_ne_top ht
    simpa only [ENNReal.toReal_ofReal (mul_nonneg hC.le hU)] using ht'
  have : IsFiniteMeasure μI := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  exact ⟨htailBound, htailFinite, MemLp.of_bound htailRealMeas (C * U) htailNorm⟩

end MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications
