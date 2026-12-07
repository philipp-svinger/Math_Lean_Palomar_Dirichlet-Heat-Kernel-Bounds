/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.MixedNorms
public import MathLeanDirichletHeatKernelBounds.Internal.Interior.CriticalSobolevFour
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-! The high-order, low-dimensional spatial L⁴ estimate integrated over actual time sections. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open MeasureTheory
open scoped ENNReal NNReal

/-- In the branch `d ≤ 2s`, finite actual space-time L² mass and integrated
whole-space Hˢ energy give a finite mixed `L²_t L⁴_x` norm. The constant is
chosen before the time set and function; no finiteness of the time set is needed. -/
theorem parabolic_lower_order_mixed_four_of_dim_le_two_s {d : ℕ}
    (hd : 0 < d) (s : ℝ) (hs0 : 0 < s) (hs1 : s < 1)
    (hds : (d : ℝ) ≤ 2 * s) :
    ∃ C : ℝ, 0 < C ∧ ∀ (I : Set ℝ) (u : SpaceTime d → ℝ),
      AEStronglyMeasurable u
        ((volume : Measure (SpaceTime d)).restrict (I ×ˢ Set.univ)) →
      mixedLpNorm 2 2 I Set.univ u < ∞ →
      (∫⁻ t in I,
        fractionalEnergy s Set.univ Set.univ (fun x => u (t, x))) < ∞ →
      mixedLpNorm 2 (ENNReal.ofReal 4) I Set.univ u < ∞ ∧
      (mixedLpNorm 2 (ENNReal.ofReal 4) I Set.univ u) ^ (2 : ℕ) ≤
        ENNReal.ofReal C *
          ((∫⁻ t in I,
            fractionalEnergy s Set.univ Set.univ (fun x => u (t, x))) +
            (mixedLpNorm 2 2 I Set.univ u) ^ (2 : ℕ)) := by
  obtain ⟨C, hC, hspatial⟩ :=
    lower_order_sobolev_four_of_dim_le_two_s hd s hs0 hs1 hds
  refine ⟨C, hC, ?_⟩
  intro I u hu hL2 hE
  let μ : Measure ℝ := (volume : Measure ℝ).restrict I
  let μst : Measure (SpaceTime d) :=
    (volume : Measure (SpaceTime d)).restrict (I ×ˢ Set.univ)
  let um : SpaceTime d → ℝ := hu.mk u
  have hum : Measurable um := hu.measurable_mk
  have hrep : u =ᵐ[μst] um := hu.ae_eq_mk
  have hL2eq : mixedLpNorm 2 2 I Set.univ um =
      mixedLpNorm 2 2 I Set.univ u :=
    (mixedLpNorm_congr_ae 2 2 I Set.univ hrep).symm
  have hL2m : mixedLpNorm 2 2 I Set.univ um < ∞ := by
    rw [hL2eq]
    exact hL2
  have hslices := ae_slices_of_ae_spacetime_restrict
    (I := I) (D := Set.univ) hrep
  let E : ℝ → ℝ≥0∞ := fun t =>
    fractionalEnergy s Set.univ Set.univ (fun x => um (t, x))
  have henergyEq : E =ᵐ[μ] (fun t =>
      fractionalEnergy s Set.univ Set.univ (fun x => u (t, x))) := by
    filter_upwards [hslices] with t ht
    have hslice : (fun x => um (t, x)) =ᵐ[volume]
        (fun x => u (t, x)) := by
      have ht' : (fun x => u (t, x)) =ᵐ[volume]
          (fun x => um (t, x)) := by
        change ∀ᵐ x ∂volume, u (t, x) = um (t, x)
        simpa only [Measure.restrict_univ] using ht
      exact ht'.symm
    exact fractionalEnergy_congr_ae s Set.univ Set.univ hslice
  have hEeq : (∫⁻ t in I, E t) =
      (∫⁻ t in I, fractionalEnergy s Set.univ Set.univ
        (fun x => u (t, x))) := by
    simpa only [E, μ] using (lintegral_congr_ae henergyEq)
  have hEm : (∫⁻ t in I, E t) < ∞ := by
    rw [hEeq]
    exact hE
  have hHs := ae_memHs_of_integrated_energy s I um hum hL2m hEm
  let q₄ : ℝ≥0∞ := ENNReal.ofReal 4
  let F : ℝ → ℝ≥0∞ := fun t =>
    eLpNorm (fun x => um (t, x)) q₄ (volume : Measure (Space d))
  let G : ℝ → ℝ≥0∞ := fun t =>
    eLpNorm (fun x => um (t, x)) 2 (volume : Measure (Space d))
  have hFmeas : Measurable F := by
    simpa [F, q₄, Measure.restrict_univ] using
      measurable_spatial_eLpNorm q₄ Set.univ um hum
  have hGmeas : Measurable G := by
    simpa [G, Measure.restrict_univ] using
      measurable_spatial_eLpNorm_two Set.univ um hum
  have hEmeas : Measurable E := by
    simpa [E] using measurable_global_energy_sections s um hum
  have hsummeas : Measurable (fun t => E t + G t ^ (2 : ℕ)) :=
    hEmeas.add (hGmeas.pow_const 2)
  have hFa : AEStronglyMeasurable F μ :=
    hFmeas.aestronglyMeasurable.mono_measure Measure.restrict_le_self
  have hGa : AEStronglyMeasurable G μ :=
    hGmeas.aestronglyMeasurable.mono_measure Measure.restrict_le_self
  have hFpow := eLpNorm_nnreal_pow_eq_lintegral
    (μ := μ) (p := (2 : ℝ≥0)) (by norm_num) hFa
  have hGpow := eLpNorm_nnreal_pow_eq_lintegral
    (μ := μ) (p := (2 : ℝ≥0)) (by norm_num) hGa
  norm_num at hFpow hGpow
  have hFmix : mixedLpNorm 2 q₄ I Set.univ um = eLpNorm F 2 μ := by
    simp [mixedLpNorm, F, μ, q₄]
  have hGmix : mixedLpNorm 2 2 I Set.univ um = eLpNorm G 2 μ := by
    simp [mixedLpNorm, G, μ]
  have hpoint : ∀ᵐ t ∂μ,
      F t ^ (2 : ℕ) ≤ ENNReal.ofReal C *
        (E t + G t ^ (2 : ℕ)) := by
    filter_upwards [hHs] with t ht
    obtain ⟨hmem₄, hfinite₄, hrealBound⟩ := hspatial
      (fun x => um (t, x)) ht
    have hfiniteF : F t < ∞ := by
      simpa [F, q₄] using hfinite₄
    have hfiniteG : G t < ∞ := by
      simpa [G] using ht.1.eLpNorm_lt_top
    have hfiniteE : E t < ∞ := ht.2
    have hmassNorm : (G t).toReal ^ 2 =
        ∫ x : Space d, (um (t, x)) ^ 2 := by
      have hmassNonneg : (0 : ℝ) ≤
          ∫ x : Space d, (um (t, x)) ^ 2 :=
        integral_nonneg (fun x => sq_nonneg (um (t, x)))
      have hformula := ht.1.eLpNorm_eq_integral_rpow_norm
        (by norm_num : (2 : ℝ≥0∞) ≠ 0)
        (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
      norm_num at hformula
      dsimp [G]
      rw [hformula, ENNReal.toReal_ofReal]
      · rw [← Real.rpow_natCast, ← Real.rpow_mul hmassNonneg]
        norm_num
      · exact Real.rpow_nonneg hmassNonneg _
    have hmassENN : ENNReal.ofReal
        (∫ x : Space d, (um (t, x)) ^ 2) = G t ^ (2 : ℕ) := by
      rw [← hmassNorm, ENNReal.ofReal_pow
        (by positivity : 0 ≤ (G t).toReal), ENNReal.ofReal_toReal hfiniteG.ne]
    have hleft : ENNReal.ofReal ((F t).toReal ^ (2 : ℕ)) =
        F t ^ (2 : ℕ) := by
      rw [ENNReal.ofReal_pow
        (by positivity : 0 ≤ (F t).toReal), ENNReal.ofReal_toReal hfiniteF.ne]
    have hright : ENNReal.ofReal
        (C * ((E t).toReal + ∫ x : Space d, (um (t, x)) ^ 2)) =
        ENNReal.ofReal C * (E t + G t ^ (2 : ℕ)) := by
      rw [ENNReal.ofReal_mul hC.le,
        ENNReal.ofReal_add ENNReal.toReal_nonneg
          (integral_nonneg (fun x => sq_nonneg (um (t, x)))),
        ENNReal.ofReal_toReal hfiniteE.ne, hmassENN]
    have hrealENN := ENNReal.ofReal_le_ofReal hrealBound
    calc
      F t ^ (2 : ℕ) = ENNReal.ofReal ((F t).toReal ^ (2 : ℕ)) := hleft.symm
      _ ≤ ENNReal.ofReal
          (C * ((E t).toReal + ∫ x : Space d, (um (t, x)) ^ 2)) := hrealENN
      _ = ENNReal.ofReal C * (E t + G t ^ (2 : ℕ)) := hright
  have hboundm :
      (mixedLpNorm 2 q₄ I Set.univ um) ^ (2 : ℕ) ≤
        ENNReal.ofReal C *
          ((∫⁻ t in I, E t) +
            (mixedLpNorm 2 2 I Set.univ um) ^ (2 : ℕ)) := by
    calc
      _ = eLpNorm F 2 μ ^ (2 : ℕ) := by rw [hFmix]
      _ = ∫⁻ t, F t ^ (2 : ℕ) ∂μ := hFpow
      _ ≤ ∫⁻ t, ENNReal.ofReal C *
          (E t + G t ^ (2 : ℕ)) ∂μ := lintegral_mono_ae hpoint
      _ = ENNReal.ofReal C *
          ((∫⁻ t, E t ∂μ) + (∫⁻ t, G t ^ (2 : ℕ) ∂μ)) := by
        rw [lintegral_const_mul _ hsummeas, lintegral_add_left hEmeas]
      _ = ENNReal.ofReal C *
          ((∫⁻ t in I, E t) +
            (mixedLpNorm 2 2 I Set.univ um) ^ (2 : ℕ)) := by
        rw [← hGpow, ← hGmix]
  have hfourEq : mixedLpNorm 2 q₄ I Set.univ um =
      mixedLpNorm 2 q₄ I Set.univ u :=
    (mixedLpNorm_congr_ae 2 q₄ I Set.univ hrep).symm
  have hbound :
      (mixedLpNorm 2 q₄ I Set.univ u) ^ (2 : ℕ) ≤
        ENNReal.ofReal C *
          ((∫⁻ t in I,
            fractionalEnergy s Set.univ Set.univ (fun x => u (t, x))) +
            (mixedLpNorm 2 2 I Set.univ u) ^ (2 : ℕ)) := by
    simpa only [hfourEq, hEeq, hL2eq] using hboundm
  have hL2sq : (mixedLpNorm 2 2 I Set.univ u) ^ (2 : ℕ) < ∞ :=
    (ENNReal.pow_lt_top_iff).2 (Or.inl hL2)
  have hrightFinite : ENNReal.ofReal C *
      ((∫⁻ t in I,
        fractionalEnergy s Set.univ Set.univ (fun x => u (t, x))) +
        (mixedLpNorm 2 2 I Set.univ u) ^ (2 : ℕ)) < ∞ :=
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.add_lt_top.mpr ⟨hE, hL2sq⟩)
  have hfourSqFinite :
      (mixedLpNorm 2 q₄ I Set.univ u) ^ (2 : ℕ) < ∞ :=
    hbound.trans_lt hrightFinite
  have hfourFinite : mixedLpNorm 2 q₄ I Set.univ u < ∞ :=
    (ENNReal.pow_lt_top_iff.mp hfourSqFinite).resolve_right (by norm_num)
  exact ⟨hfourFinite, hbound⟩

end MathLeanDirichletHeatKernelBounds.Internal.Interior
