/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.ParabolicSobolev
import MathLeanDirichletHeatKernelBounds.Internal.Interior.CriticalParabolicThree
import Mathlib.MeasureTheory.Integral.Prod

/-! The actual quadratic energy-class parabolic gain on the diagonal. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open MeasureTheory
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ENNReal NNReal

private theorem measurable_real_diagonal_mixed_eq_joint {d : ℕ}
    (q : ℝ) (hq : 0 < q) (I : Set ℝ) (u : SpaceTime d → ℝ)
    (hu : Measurable u) :
    mixedLpNorm (ENNReal.ofReal q) (ENNReal.ofReal q) I Set.univ u =
      eLpNorm u (ENNReal.ofReal q)
        ((volume : Measure (SpaceTime d)).restrict (I ×ˢ Set.univ)) := by
  let p := ENNReal.ofReal q
  let μ := (volume : Measure ℝ).restrict I
  let ν := (volume : Measure (Space d)).restrict Set.univ
  let F := fun t : ℝ => eLpNorm (fun x => u (t, x)) p ν
  have hp0 : p ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hq
  have hpTop : p ≠ ∞ := ENNReal.ofReal_ne_top
  have hpReal : p.toReal = q := by
    simp [p, ENNReal.toReal_ofReal hq.le]
  have hs (t : ℝ) : AEStronglyMeasurable (fun x => u (t, x)) ν :=
    (hu.comp (Measurable.prodMk measurable_const measurable_id)).aestronglyMeasurable
  have hF : AEStronglyMeasurable F μ := by
    exact (measurable_spatial_eLpNorm p Set.univ u hu).aestronglyMeasurable
      |>.mono_measure Measure.restrict_le_self
  have hprod : AEStronglyMeasurable u (μ.prod ν) :=
    hu.aestronglyMeasurable.mono_measure (by
      rw [← spacetime_restrict_eq_prod I Set.univ])
  have htime := eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpTop hF
  have hspace (t : ℝ) := eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpTop (hs t)
  have hjoint := eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpTop hprod
  apply ENNReal.rpow_left_injective hq.ne'
  rw [mixedLpNorm, spacetime_restrict_eq_prod I Set.univ]
  change eLpNorm F p μ ^ q = eLpNorm u p (μ.prod ν) ^ q
  rw [htime, hjoint]
  dsimp only [F]
  simp_rw [hspace]
  simp only [hpReal, ← ENNReal.rpow_mul, one_div,
    inv_mul_cancel₀ hq.ne', ENNReal.rpow_one, eNorm_eq_self]
  exact (lintegral_prod _ (hu.eNorm.pow_const q).aemeasurable).symm

/-- The finite real diagonal mixed norm agrees with the actual joint norm under
only cylinder a.e. strong measurability. The proof replaces the input by its
measurable model on that cylinder and transports both norms back. -/
theorem mixedLpNorm_real_diagonal_eq_joint {d : ℕ}
    (q : ℝ) (hq : 0 < q) (I : Set ℝ) (u : SpaceTime d → ℝ)
    (hu : AEStronglyMeasurable u
      ((volume : Measure (SpaceTime d)).restrict (I ×ˢ Set.univ))) :
    mixedLpNorm (ENNReal.ofReal q) (ENNReal.ofReal q) I Set.univ u =
      eLpNorm u (ENNReal.ofReal q)
        ((volume : Measure (SpaceTime d)).restrict (I ×ˢ Set.univ)) := by
  let um : SpaceTime d → ℝ := hu.mk u
  have hum : Measurable um := hu.measurable_mk
  have hrep : u =ᵐ[(volume : Measure (SpaceTime d)).restrict
      (I ×ˢ Set.univ)] um := hu.ae_eq_mk
  calc
    mixedLpNorm (ENNReal.ofReal q) (ENNReal.ofReal q) I Set.univ u =
        mixedLpNorm (ENNReal.ofReal q) (ENNReal.ofReal q) I Set.univ um :=
      mixedLpNorm_congr_ae _ _ _ _ hrep
    _ = eLpNorm um (ENNReal.ofReal q)
        ((volume : Measure (SpaceTime d)).restrict (I ×ˢ Set.univ)) :=
      measurable_real_diagonal_mixed_eq_joint q hq I um hum
    _ = eLpNorm u (ENNReal.ofReal q)
        ((volume : Measure (SpaceTime d)).restrict (I ×ˢ Set.univ)) :=
      (eLpNorm_congr_ae hrep).symm

/-- The diagonal gain follows from energy interpolation in subcritical dimensions and the L³
estimate in critical and supercritical dimensions. -/
theorem parabolic_diagonal_gain_exists {d : ℕ}
    (hd : 0 < d) (s : ℝ) (hs0 : 0 < s) (hs1 : s < 1) :
    ∃ q C : ℝ, 2 < q ∧ q < 4 ∧ 0 < C ∧
      ∀ (I : Set ℝ) (u : SpaceTime d → ℝ),
        AEStronglyMeasurable u
          ((volume : Measure (SpaceTime d)).restrict (I ×ˢ Set.univ)) →
        mixedLpNorm ∞ 2 I Set.univ u < ∞ →
        mixedLpNorm 2 2 I Set.univ u < ∞ →
        (∫⁻ t in I,
          fractionalEnergy s Set.univ Set.univ (fun x => u (t, x))) < ∞ →
        mixedLpNorm (ENNReal.ofReal q) (ENNReal.ofReal q) I Set.univ u < ∞ ∧
        eLpNorm u (ENNReal.ofReal q)
          ((volume : Measure (SpaceTime d)).restrict (I ×ˢ Set.univ)) < ∞ ∧
        mixedLpNorm (ENNReal.ofReal q) (ENNReal.ofReal q) I Set.univ u =
          eLpNorm u (ENNReal.ofReal q)
            ((volume : Measure (SpaceTime d)).restrict (I ×ˢ Set.univ)) ∧
        (eLpNorm u (ENNReal.ofReal q)
            ((volume : Measure (SpaceTime d)).restrict (I ×ˢ Set.univ))) ^ q ≤
          ENNReal.ofReal C * (mixedLpNorm ∞ 2 I Set.univ u) ^ (q - 2) *
            ((∫⁻ t in I,
                fractionalEnergy s Set.univ Set.univ (fun x => u (t, x))) +
              (mixedLpNorm 2 2 I Set.univ u) ^ (2 : ℕ)) := by
  by_cases hsub : 2 * s < (d : ℝ)
  · let q : ℝ := 2 + 4 * s / (d : ℝ)
    obtain ⟨K, hK, hInterpolation⟩ :=
      parabolic_mixed_energy_bound s ⟨hs0, hs1⟩ hsub
    have hdR : 0 < (d : ℝ) := by exact_mod_cast hd
    have hfracPos : 0 < 4 * s / (d : ℝ) :=
      div_pos (by positivity) hdR
    have hfracLt : 4 * s / (d : ℝ) < 2 := by
      apply (div_lt_iff₀ hdR).2
      nlinarith
    have hq2 : 2 < q := by
      dsimp [q]
      linarith
    have hq4 : q < 4 := by
      dsimp [q]
      linarith
    have hqpos : 0 < q := by linarith
    let p : ℝ≥0∞ := ENNReal.ofReal q
    have hpge : (2 : ℝ≥0∞) ≤ p := by
      simpa [p] using (ENNReal.ofReal_le_ofReal hq2.le)
    have hinv : invExponent p = 1 / q := by
      simp [invExponent, p, ENNReal.toReal_ofReal hqpos.le]
    have hqForm : q = 2 * ((d : ℝ) + 2 * s) / (d : ℝ) := by
      dsimp [q]
      field_simp [hdR.ne']
      ring
    have hline :
        (d : ℝ) * invExponent p + 2 * s * invExponent p = (d : ℝ) / 2 := by
      calc
        (d : ℝ) * invExponent p + 2 * s * invExponent p =
            ((d : ℝ) + 2 * s) / q := by rw [hinv]; ring
        _ = (d : ℝ) / 2 := by
          rw [hqForm]
          have hden : 0 < (d : ℝ) + 2 * s := by linarith [hdR, hs0]
          field_simp [hdR.ne', hden.ne']
    refine ⟨q, K, hq2, hq4, hK, ?_⟩
    intro I u hu hInf _hL2 hEnergy
    let um : SpaceTime d → ℝ := hu.mk u
    have hum : Measurable um := hu.measurable_mk
    have hrep : u =ᵐ[(volume : Measure (SpaceTime d)).restrict
        (I ×ˢ Set.univ)] um := hu.ae_eq_mk
    have hInfEq : mixedLpNorm ∞ 2 I Set.univ um =
        mixedLpNorm ∞ 2 I Set.univ u :=
      (mixedLpNorm_congr_ae ∞ 2 I Set.univ hrep).symm
    have hEnergyEq :
        (∫⁻ t in I,
          fractionalEnergy s Set.univ Set.univ (fun x => um (t, x))) =
        (∫⁻ t in I,
          fractionalEnergy s Set.univ Set.univ (fun x => u (t, x))) := by
      apply lintegral_congr_ae
      filter_upwards [ae_slices_of_ae_spacetime_restrict hrep] with t ht
      have ht' : (fun x => u (t, x)) =ᵐ[volume] (fun x => um (t, x)) := by
        simpa only [Measure.restrict_univ, Filter.EventuallyEq] using ht
      exact (fractionalEnergy_congr_ae s Set.univ Set.univ ht').symm
    have hInfModel : mixedLpNorm ∞ 2 I Set.univ um < ∞ := by
      rw [hInfEq]
      exact hInf
    have hEnergyModel :
        (∫⁻ t in I,
          fractionalEnergy s Set.univ Set.univ (fun x => um (t, x))) < ∞ := by
      rw [hEnergyEq]
      exact hEnergy
    obtain ⟨hMixedModel, hBoundModel⟩ :=
      hInterpolation p p hpge hpge hline I um hum hInfModel hEnergyModel
    have hMixedEq : mixedLpNorm p p I Set.univ um =
        mixedLpNorm p p I Set.univ u :=
      (mixedLpNorm_congr_ae p p I Set.univ hrep).symm
    have hMixedFinite : mixedLpNorm p p I Set.univ u < ∞ := by
      rw [← hMixedEq]
      exact hMixedModel
    have hJointEq := mixedLpNorm_real_diagonal_eq_joint q hqpos I u hu
    have hJointFinite :
        eLpNorm u p
          ((volume : Measure (SpaceTime d)).restrict (I ×ˢ Set.univ)) < ∞ := by
      rw [← hJointEq]
      exact hMixedFinite
    rw [hMixedEq, hInfEq, hEnergyEq] at hBoundModel
    have hα : (1 - 2 * invExponent p) * q = q - 2 := by
      rw [hinv]
      field_simp [ne_of_gt hqpos]
    have hβ : invExponent p * q = 1 := by
      rw [hinv]
      field_simp [ne_of_gt hqpos]
    have hPowerBound :
        (mixedLpNorm p p I Set.univ u) ^ q ≤
          (mixedLpNorm ∞ 2 I Set.univ u) ^ (q - 2) *
            (ENNReal.ofReal K *
              (∫⁻ t in I,
                fractionalEnergy s Set.univ Set.univ (fun x => u (t, x))) :
                ℝ≥0∞) := by
      have hpow := ENNReal.rpow_le_rpow hBoundModel hqpos.le
      calc
        _ ≤
            (mixedLpNorm ∞ 2 I Set.univ u ^
                (1 - 2 * invExponent p) *
              (ENNReal.ofReal K *
                (∫⁻ t in I,
                  fractionalEnergy s Set.univ Set.univ (fun x => u (t, x))) :
                  ℝ≥0∞) ^ invExponent p) ^ q := hpow
        _ = _ := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hqpos.le,
            ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, hα, hβ,
            ENNReal.rpow_one]
    have hPowerAdd :
        (mixedLpNorm p p I Set.univ u) ^ q ≤
          ENNReal.ofReal K * (mixedLpNorm ∞ 2 I Set.univ u) ^ (q - 2) *
            ((∫⁻ t in I,
                fractionalEnergy s Set.univ Set.univ (fun x => u (t, x))) +
              (mixedLpNorm 2 2 I Set.univ u) ^ (2 : ℕ)) := by
      calc
        _ ≤ (mixedLpNorm ∞ 2 I Set.univ u) ^ (q - 2) *
            (ENNReal.ofReal K *
              (∫⁻ t in I,
                fractionalEnergy s Set.univ Set.univ (fun x => u (t, x)))) :=
          hPowerBound
        _ = ENNReal.ofReal K *
            (mixedLpNorm ∞ 2 I Set.univ u) ^ (q - 2) *
            (∫⁻ t in I,
              fractionalEnergy s Set.univ Set.univ (fun x => u (t, x))) := by
          ac_rfl
        _ ≤ ENNReal.ofReal K *
            (mixedLpNorm ∞ 2 I Set.univ u) ^ (q - 2) *
            ((∫⁻ t in I,
                fractionalEnergy s Set.univ Set.univ (fun x => u (t, x))) +
              (mixedLpNorm 2 2 I Set.univ u) ^ (2 : ℕ)) := by
          gcongr
          exact le_add_of_nonneg_right (by positivity)
    have hJointPowerBound :
        (eLpNorm u p
          ((volume : Measure (SpaceTime d)).restrict (I ×ˢ Set.univ))) ^ q ≤
          ENNReal.ofReal K * (mixedLpNorm ∞ 2 I Set.univ u) ^ (q - 2) *
            ((∫⁻ t in I,
                fractionalEnergy s Set.univ Set.univ (fun x => u (t, x))) +
              (mixedLpNorm 2 2 I Set.univ u) ^ (2 : ℕ)) := by
      calc
        _ = (mixedLpNorm p p I Set.univ u) ^ q := by rw [← hJointEq]
        _ ≤ _ := hPowerAdd
    exact ⟨hMixedFinite, hJointFinite, hJointEq, hJointPowerBound⟩
  · have hdcrit : (d : ℝ) ≤ 2 * s := le_of_not_gt hsub
    obtain ⟨C, hC, hCritical⟩ :=
      parabolic_mixed_three_of_dim_le_two_s hd s hs0 hs1 hdcrit
    refine ⟨3, C, by norm_num, by norm_num, hC, ?_⟩
    intro I u hu hInf hL2 hEnergy
    obtain ⟨hMixed, hJoint, hEq, hBound⟩ :=
      hCritical I u hu hInf hL2 hEnergy
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa using hMixed
    · simpa using hJoint
    · simpa using hEq
    · convert hBound using 1 <;> norm_num [hEq, ENNReal.rpow_natCast]

end MathLeanDirichletHeatKernelBounds.Internal.Interior
