/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.PhysicalSpatialCampanatoRepresentative
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.RadialIntegrals
import Mathlib.MeasureTheory.Function.LpOrder
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Conversion of squared spatial oscillation to the linear Campanato
estimate and rescaling of its continuous representative. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open MeasureTheory Metric Set
open scoped ENNReal

/-- Cauchy–Schwarz on the actual ball gives a linear Campanato estimate
from its quadratic oscillation, with the dimensional volume factor. -/
theorem spatial_l1_oscillation_le_of_quadratic
    {d : ℕ} (hd : 0 < d) (x : Space d) {r β A : ℝ} (hr : 0 < r) (hA : 0 ≤ A)
    (u : Space d → ℝ) (hu : MemLp u 2 (volume.restrict (ball x r)))
    (hosc : (∫ y in ball x r, (u y - (⨍ z in ball x r, u z)) ^ 2) ≤
      A ^ 2 * r ^ ((d : ℝ) + 2 * β)) :
    (∫ y in ball x r, |u y - (⨍ z in ball x r, u z)|) ≤
      ((volume : Measure (Space d)).real (ball 0 1)) ^ (1 / 2 : ℝ) *
        A * r ^ ((d : ℝ) + β) := by
  let μ := (volume : Measure (Space d)).restrict (ball x r)
  let _ : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  let m : ℝ := ⨍ z in ball x r, u z
  let g : Space d → ℝ := fun y => u y - m
  let V := (volume : Measure (Space d)).real (ball 0 1)
  have hg : MemLp g 2 μ := hu.sub (memLp_const m)
  have hgabs : MemLp (fun y => |g y|) (ENNReal.ofReal 2) μ := by
    change MemLp |g| (ENNReal.ofReal 2) μ
    simpa only [ENNReal.ofReal_ofNat] using hg.abs
  have hCS := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (ae_of_all μ fun y => abs_nonneg (g y)) (ae_of_all μ fun _ => zero_le_one)
    hgabs (memLp_const (1 : ℝ))
  simp only [μ, mul_one, Real.rpow_two, sq_abs, one_pow, integral_const, smul_eq_mul,
    Measure.real_def, Measure.restrict_apply_univ] at hCS
  have hV : 0 ≤ V := ENNReal.toReal_nonneg
  have hvol := ball_volume_real_eq_radius_pow hd x hr
  have hexp : ((d : ℝ) + 2 * β) * (1 / 2 : ℝ) + (d : ℝ) * (1 / 2 : ℝ) =
      (d : ℝ) + β := by ring
  change (∫ y, |g y| ∂μ) ≤ V ^ (1 / 2 : ℝ) * A * r ^ ((d : ℝ) + β)
  calc
    _ ≤ (∫ y, g y ^ 2 ∂μ) ^ (1 / 2 : ℝ) * ((volume : Measure (Space d)).real (ball x r)) ^
        (1 / 2 : ℝ) := hCS
    _ ≤ (A ^ 2 * r ^ ((d : ℝ) + 2 * β)) ^ (1 / 2 : ℝ) *
        (r ^ d * V) ^ (1 / 2 : ℝ) := by
      rw [hvol]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow (integral_nonneg fun y => sq_nonneg (g y)) hosc (by norm_num))
        (Real.rpow_nonneg (mul_nonneg (pow_nonneg hr.le _) hV) _)
    _ = _ := by
      rw [Real.mul_rpow (sq_nonneg A) (Real.rpow_nonneg hr.le _),
        Real.mul_rpow (pow_nonneg hr.le _) hV, ← Real.sqrt_eq_rpow (A ^ 2),
        Real.sqrt_sq hA, ← Real.rpow_natCast, ← Real.rpow_mul hr.le, ← Real.rpow_mul hr.le]
      calc
        _ = V ^ (1 / 2 : ℝ) * A *
              (r ^ (((d : ℝ) + 2 * β) * (1 / 2 : ℝ)) *
                r ^ ((d : ℝ) * (1 / 2 : ℝ))) := by ring
        _ = _ := by rw [← Real.rpow_add hr, hexp]

/-- The physical spatial Campanato embedding retains a linear amplitude
bound after undoing normalization. If the amplitude vanishes, the
representative on the output ball is identically zero. -/
theorem bounded_spatial_campanato_linear_representative
    {d : ℕ} (hd : 0 < d) (β : ℝ) (hβ : 0 < β) (hβone : β < 1)
    {R r₀ : ℝ} (hR : 0 < R) (hr₀ : 0 < r₀) (hr₀le : r₀ ≤ R / 4) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : Space d) (v : Space d → ℝ), Measurable v →
      ∀ A L : ℝ, 0 ≤ A → 0 ≤ L →
      (∀ᵐ y ∂volume.restrict (ball x R), |v y| ≤ A) →
      (∀ y ∈ ball x (R / 2), ∀ r : ℝ, 0 < r → r ≤ r₀ →
        (∫ z in ball y r, |v z - (⨍ w in ball y r, v w)|) ≤ L * A * r ^ ((d : ℝ) + β)) →
      ∃ w : ball x (R / 4) → ℝ, Continuous w ∧
        (∀ᵐ y : ball x (R / 4) ∂volume.comap Subtype.val, v y.val = w y) ∧
        ∀ y z, |w y - w z| ≤ C * (1 + L) * A * ‖y.val - z.val‖ ^ β := by
  obtain ⟨C, hC, hembed⟩ :=
    bounded_spatial_campanato_holder_representative_physical hd β hβ hβone R hR r₀ hr₀ hr₀le
  refine ⟨C, hC, ?_⟩
  intro x v hv A L hA hL hbound hosc
  rcases hA.eq_or_lt with hzero | hpos
  · subst A
    refine ⟨fun _ => 0, continuous_const, ?_, ?_⟩
    · apply (ae_restrict_iff_subtype measurableSet_ball (p := fun y => v y = 0)).mp
      have hsub : ball x (R / 4) ⊆ ball x R := ball_subset_ball (by linarith)
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hbound] with y hy
      exact abs_nonpos_iff.mp hy
    · intro y z
      simp only [sub_self, abs_zero, mul_zero, zero_mul, le_refl]
  · let v₁ : Space d → ℝ := fun y => A⁻¹ * v y
    have hv₁ : Measurable v₁ := measurable_const.mul hv
    have hbound₁ : ∀ᵐ y ∂volume.restrict (ball x R), |v₁ y| ≤ 1 := by
      filter_upwards [hbound] with y hy
      dsimp only [v₁]
      rw [abs_mul, abs_of_pos (inv_pos.mpr hpos), ← inv_mul_cancel₀ hpos.ne']
      exact mul_le_mul_of_nonneg_left hy (inv_nonneg.mpr hA)
    have hint₁ : IntegrableOn v₁ (ball x R) volume := by
      let _ : IsFiniteMeasure ((volume : Measure (Space d)).restrict (ball x R)) :=
        isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
      exact (memLp_one_iff_integrable).mp (MemLp.of_bound hv₁.aestronglyMeasurable 1
        (by simpa only [Real.norm_eq_abs] using hbound₁))
    have hosc₁ (y : Space d) (hy : y ∈ ball x (R / 2)) (r : ℝ) (hr : 0 < r)
        (hrle : r ≤ r₀) :
        (∫ z in ball y r, |v₁ z - (⨍ w in ball y r, v₁ w)|) ≤ L * r ^ ((d : ℝ) + β) := by
      have hmean : (⨍ w in ball y r, v₁ w) = A⁻¹ * (⨍ w in ball y r, v w) := by
        simp only [v₁, setAverage_eq, smul_eq_mul, integral_const_mul]
        ring
      have hosc_eq : (∫ z in ball y r, |v₁ z - (⨍ w in ball y r, v₁ w)|) =
          A⁻¹ * (∫ z in ball y r, |v z - (⨍ w in ball y r, v w)|) := by
        simp only [v₁, hmean, ← mul_sub, abs_mul, abs_of_nonneg (inv_nonneg.mpr hA),
          integral_const_mul]
      rw [hosc_eq]
      refine (mul_le_mul_of_nonneg_left (hosc y hy r hr hrle) (inv_nonneg.mpr hA)).trans_eq ?_
      rw [← mul_assoc, mul_left_comm A⁻¹ L, inv_mul_cancel₀ hpos.ne', mul_one]
    obtain ⟨w, hw, hae, hpair⟩ := hembed x v₁ hv₁ hint₁ L hL hbound₁ hosc₁
    refine ⟨fun y => A * w y, continuous_const.mul hw, ?_, ?_⟩
    · filter_upwards [hae] with y hy
      rw [← hy]
      exact (mul_inv_cancel_left₀ hpos.ne' _).symm
    · intro y z
      rw [← mul_sub, abs_mul, abs_of_pos hpos]
      exact (mul_le_mul_of_nonneg_left (hpair y z) hA).trans_eq (by ring)

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic
