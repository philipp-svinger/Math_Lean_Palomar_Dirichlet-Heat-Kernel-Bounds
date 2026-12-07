/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Interior.CriticalParabolicFour
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.NormNum

/-! The diagonal parabolic L³ estimate in the branch `d ≤ 2s`.
Interpolation of the actual mixed L∞L² and L²L⁴ norms gives the cubic bound.
The lower-order L² mass is retained, and the mixed norm is identified with
the joint spacetime L³ norm. No finite-time-measure hypothesis is used. -/

@[expose] public section
noncomputable section
namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open MeasureTheory
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ENNReal NNReal

private theorem criticalThree_cube_interpolation (N A B : ℝ≥0∞)
    (h : N ≤ A ^ (1 / 3 : ℝ) * B ^ (1 - (1 / 3 : ℝ))) :
    N ^ (3 : ℕ) ≤ A * B ^ (2 : ℕ) := by
  have hpow := pow_le_pow_left₀ (by simp : (0 : ℝ≥0∞) ≤ N) h 3
  have hA : (A ^ (1 / 3 : ℝ)) ^ (3 : ℕ) = A := by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  have hB : (B ^ (1 - (1 / 3 : ℝ))) ^ (3 : ℕ) = B ^ (2 : ℕ) := by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  simpa only [mul_pow, hA, hB] using hpow

/-- The exponent-three counterpart of the existing mixed L² product-norm
identity, first proved for a globally measurable representative. -/
private theorem criticalThree_mixed_eq_prod {d : ℕ}
    (I : Set ℝ) (D : Set (Space d)) (u : SpaceTime d → ℝ) (hu : Measurable u) :
    mixedLpNorm 3 3 I D u =
      eLpNorm u 3 ((volume : Measure (SpaceTime d)).restrict (I ×ˢ D)) := by
  let μ := (volume : Measure ℝ).restrict I
  let ν := (volume : Measure (Space d)).restrict D
  have hs (t : ℝ) : AEStronglyMeasurable (fun x => u (t, x)) ν :=
    (hu.comp (Measurable.prodMk measurable_const measurable_id)).aestronglyMeasurable
  have ht : AEStronglyMeasurable
      (fun t : ℝ => eLpNorm (fun x => u (t, x)) 3 ν) μ :=
    (measurable_spatial_eLpNorm 3 D u hu).aestronglyMeasurable.mono_measure
      Measure.restrict_le_self
  have hp : AEStronglyMeasurable u (μ.prod ν) :=
    hu.aestronglyMeasurable.mono_measure (by rw [← spacetime_restrict_eq_prod I D])
  have ho := eLpNorm_nnreal_pow_eq_lintegral (p := (3 : ℝ≥0)) (by norm_num) ht
  have hi (t : ℝ) := eLpNorm_nnreal_pow_eq_lintegral
    (p := (3 : ℝ≥0)) (by norm_num) (hs t)
  have hprod := eLpNorm_nnreal_pow_eq_lintegral (p := (3 : ℝ≥0)) (by norm_num) hp
  norm_num at ho hi hprod
  apply ENNReal.rpow_left_injective (by norm_num : (3 : ℝ) ≠ 0)
  rw [mixedLpNorm, spacetime_restrict_eq_prod I D]
  change eLpNorm (fun t => eLpNorm (fun x => u (t, x)) 3 ν) 3 μ ^ (3 : ℝ) =
    eLpNorm u 3 (μ.prod ν) ^ (3 : ℝ)
  norm_num
  rw [ho, hprod]
  simp_rw [hi]
  exact (lintegral_prod _ (hu.eNorm.pow_const _).aemeasurable).symm

/-- In the branch `d ≤ 2s`, the actual parabolic energy classes give diagonal
and joint spacetime L³ finiteness and the quantitative cubic estimate.
The constant precedes the time set and function. Actual a.e. strong
measurability is sufficient, including zero norms and null time sets. -/
theorem parabolic_mixed_three_of_dim_le_two_s {d : ℕ}
    (hd : 0 < d) (s : ℝ) (hs0 : 0 < s) (hs1 : s < 1)
    (hds : (d : ℝ) ≤ 2 * s) :
    ∃ C : ℝ, 0 < C ∧ ∀ (I : Set ℝ) (u : SpaceTime d → ℝ),
      AEStronglyMeasurable u
        ((volume : Measure (SpaceTime d)).restrict (I ×ˢ Set.univ)) →
      mixedLpNorm ∞ 2 I Set.univ u < ∞ →
      mixedLpNorm 2 2 I Set.univ u < ∞ →
      (∫⁻ t in I,
        fractionalEnergy s Set.univ Set.univ (fun x => u (t, x))) < ∞ →
      mixedLpNorm 3 3 I Set.univ u < ∞ ∧
      eLpNorm u 3 ((volume : Measure (SpaceTime d)).restrict (I ×ˢ Set.univ)) < ∞ ∧
      mixedLpNorm 3 3 I Set.univ u =
        eLpNorm u 3 ((volume : Measure (SpaceTime d)).restrict (I ×ˢ Set.univ)) ∧
      (mixedLpNorm 3 3 I Set.univ u) ^ (3 : ℕ) ≤
        ENNReal.ofReal C * mixedLpNorm ∞ 2 I Set.univ u *
          ((∫⁻ t in I,
            fractionalEnergy s Set.univ Set.univ (fun x => u (t, x))) +
            (mixedLpNorm 2 2 I Set.univ u) ^ (2 : ℕ)) := by
  have four := parabolic_lower_order_mixed_four_of_dim_le_two_s hd s hs0 hs1 hds
  refine four.elim ?_
  intro C hC
  refine ⟨C, hC.1, ?_⟩
  intro I u hu hInf hTwo hEnergy
  have hFour := hC.2 I u hu hTwo hEnergy
  let um : SpaceTime d → ℝ := hu.mk u
  have hum : Measurable um := hu.measurable_mk
  have hrep : u =ᵐ[(volume : Measure (SpaceTime d)).restrict (I ×ˢ Set.univ)] um := hu.ae_eq_mk
  have hInfEq : mixedLpNorm ∞ 2 I Set.univ um = mixedLpNorm ∞ 2 I Set.univ u :=
    (mixedLpNorm_congr_ae ∞ 2 I Set.univ hrep).symm
  have hFourEq : mixedLpNorm 2 (ENNReal.ofReal 4) I Set.univ um =
      mixedLpNorm 2 (ENNReal.ofReal 4) I Set.univ u :=
    (mixedLpNorm_congr_ae 2 (ENNReal.ofReal 4) I Set.univ hrep).symm
  have hThreeEq : mixedLpNorm 3 3 I Set.univ um = mixedLpNorm 3 3 I Set.univ u :=
    (mixedLpNorm_congr_ae 3 3 I Set.univ hrep).symm
  have hInfModel : mixedLpNorm ∞ 2 I Set.univ um < ∞ := by
    rw [hInfEq]
    exact hInf
  have hFourModel : mixedLpNorm 2 (ENNReal.ofReal 4) I Set.univ um < ∞ := by
    rw [hFourEq]
    exact hFour.1
  let : ENNReal.HolderTriple
      ((∞ : ℝ≥0∞) / ENNReal.ofReal (1 / 3 : ℝ))
      ((2 : ℝ≥0∞) / ENNReal.ofReal (1 - (1 / 3 : ℝ))) 3 := by
    rw [ENNReal.holderTriple_iff,
      ENNReal.inv_div (Or.inl ENNReal.ofReal_ne_top)
        (Or.inl (ENNReal.ofReal_ne_zero_iff.mpr (by norm_num))),
      ENNReal.inv_div (Or.inl ENNReal.ofReal_ne_top) (Or.inr (by norm_num))]
    norm_num [ENNReal.ofReal_div_of_pos]
    apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
    norm_num
  let : ENNReal.HolderTriple
      ((2 : ℝ≥0∞) / ENNReal.ofReal (1 / 3 : ℝ))
      (ENNReal.ofReal 4 / ENNReal.ofReal (1 - (1 / 3 : ℝ))) 3 := by
    rw [ENNReal.holderTriple_iff,
      ENNReal.inv_div (Or.inl ENNReal.ofReal_ne_top)
        (Or.inl (ENNReal.ofReal_ne_zero_iff.mpr (by norm_num))),
      ENNReal.inv_div (Or.inl ENNReal.ofReal_ne_top) (Or.inr (by norm_num))]
    norm_num [ENNReal.ofReal_div_of_pos]
    apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
    rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
    norm_num
  have hInterpolation := mixedLpNorm_interpolation ∞ 2 3 2 (ENNReal.ofReal 4) 3
    (1 / 3 : ℝ) (by norm_num) (by norm_num)
    (by simp) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    I Set.univ um hum hInfModel hFourModel
  rw [hThreeEq, hInfEq, hFourEq] at hInterpolation
  have hThreeFinite : mixedLpNorm 3 3 I Set.univ u < ∞ :=
    hInterpolation.trans_lt (ENNReal.mul_lt_top
      (ENNReal.rpow_lt_top_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 3) hInf.ne)
      (ENNReal.rpow_lt_top_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 - (1 / 3 : ℝ)) hFour.1.ne))
  have hCubic := criticalThree_cube_interpolation _ _ _ hInterpolation
  have hBound : (mixedLpNorm 3 3 I Set.univ u) ^ (3 : ℕ) ≤
      ENNReal.ofReal C * mixedLpNorm ∞ 2 I Set.univ u *
        ((∫⁻ t in I, fractionalEnergy s Set.univ Set.univ (fun x => u (t, x))) +
          (mixedLpNorm 2 2 I Set.univ u) ^ (2 : ℕ)) := by
    calc
      _ ≤ mixedLpNorm ∞ 2 I Set.univ u *
          (mixedLpNorm 2 (ENNReal.ofReal 4) I Set.univ u) ^ (2 : ℕ) := hCubic
      _ ≤ mixedLpNorm ∞ 2 I Set.univ u *
          (ENNReal.ofReal C *
            ((∫⁻ t in I, fractionalEnergy s Set.univ Set.univ (fun x => u (t, x))) +
              (mixedLpNorm 2 2 I Set.univ u) ^ (2 : ℕ))) :=
        mul_le_mul_right hFour.2 _
      _ = _ := by ac_rfl
  have hJointEq : mixedLpNorm 3 3 I Set.univ u =
      eLpNorm u 3 ((volume : Measure (SpaceTime d)).restrict (I ×ˢ Set.univ)) := by
    calc
      _ = mixedLpNorm 3 3 I Set.univ um := hThreeEq.symm
      _ = eLpNorm um 3 ((volume : Measure (SpaceTime d)).restrict (I ×ˢ Set.univ)) :=
        criticalThree_mixed_eq_prod I Set.univ um hum
      _ = _ := (eLpNorm_congr_ae hrep).symm
  exact ⟨hThreeFinite, hJointEq ▸ hThreeFinite, hJointEq, hBound⟩

end MathLeanDirichletHeatKernelBounds.Internal.Interior
