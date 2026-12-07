/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.ParabolicSobolev
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.LowDimensionGagliardoNirenberg

/-! The homogeneous diagonal parabolic energy gain in every positive dimension.
This is an analytic bridge for local boundedness, not a PDE closure theorem. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open MeasureTheory
open scoped ENNReal NNReal

private theorem allDimension_gain_ae_memHs {d : ℕ} (s : ℝ) (I : Set ℝ)
    (w : SpaceTime d → ℝ) (hw : Measurable w)
    (hA : mixedLpNorm ∞ 2 I Set.univ w < ∞)
    (hE : (∫⁻ t in I, fractionalEnergy s Set.univ Set.univ
      (fun x => w (t, x))) < ∞) :
    ∀ᵐ t ∂(volume : Measure ℝ).restrict I,
      MemHs s (fun x => w (t, x)) := by
  have hL : ∀ᵐ t ∂(volume : Measure ℝ).restrict I,
      eLpNorm (fun x => w (t, x)) 2 volume < ∞ := by
    apply ae_lt_top_of_ennreal_eLpNorm_lt_top
      ((volume : Measure ℝ).restrict I) ∞ (by simp)
    simpa only [mixedLpNorm, Measure.restrict_univ] using hA
  have hEnergy := ae_lt_top (measurable_global_energy_sections s w hw) hE.ne
  filter_upwards [hL, hEnergy] with t ht he
  exact ⟨(memLp_iff_eLpNorm_of_ne_zero (by norm_num)).2 ht, he⟩

private theorem allDimension_gain_ofReal_rpow (z : ℝ≥0∞) (hz : z < ∞)
    (a : ℝ) (ha : 0 ≤ a) : ENNReal.ofReal (z.toReal ^ a) = z ^ a := by
  rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg ha,
    ENNReal.ofReal_toReal hz.ne]

/-- Actual finite supremum-in-time L² norm and actual finite integrated global
fractional energy give the homogeneous diagonal gain with p = 2(1 + 2s/d).
The coefficient depends only on d,s and precedes every time set and function.
No exterior condition, bounded time interval, or supplied slice estimate is used. -/
theorem all_dimension_parabolic_gain_exists {d : ℕ}
    (hd : 0 < d) (s : ℝ) (hs0 : 0 < s) (hs1 : s < 1) :
    let κ : ℝ := 1 + 2 * s / (d : ℝ)
    let p : ℝ := 2 * κ
    ∃ C : ℝ, 0 < C ∧ ∀ (I : Set ℝ) (w : SpaceTime d → ℝ),
      Measurable w → mixedLpNorm ∞ 2 I Set.univ w < ∞ →
      (∫⁻ t in I, fractionalEnergy s Set.univ Set.univ
        (fun x => w (t, x))) < ∞ →
      mixedLpNorm (ENNReal.ofReal p) (ENNReal.ofReal p) I Set.univ w < ∞ ∧
      mixedLpNorm (ENNReal.ofReal p) (ENNReal.ofReal p) I Set.univ w ^ p ≤
        ENNReal.ofReal C * mixedLpNorm ∞ 2 I Set.univ w ^ (p - 2) *
          (∫⁻ t in I, fractionalEnergy s Set.univ Set.univ
            (fun x => w (t, x))) := by
  dsimp only
  set κ : ℝ := 1 + 2 * s / (d : ℝ)
  set p : ℝ := 2 * κ
  have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hκ1 : 1 < κ := by
    dsimp only [κ]
    exact lt_add_of_pos_right 1 (div_pos (mul_pos (by norm_num) hs0) hdR)
  have hκ0 : 0 < κ := lt_trans zero_lt_one hκ1
  have hp2 : 2 < p := by dsimp only [p]; linarith only [hκ1]
  have hp0 : 0 < p := lt_trans (by norm_num) hp2
  have hinv : invExponent (ENNReal.ofReal p) = p⁻¹ := by
    simp [invExponent, hp0.le]
  by_cases hsub : 2 * s < (d : ℝ)
  · obtain ⟨C, hC, hSob⟩ := parabolic_mixed_energy_bound s ⟨hs0, hs1⟩ hsub
    refine ⟨C, hC, ?_⟩
    intro I w hw hA hE
    have hpENN : (2 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
      simpa using (ENNReal.ofReal_le_ofReal hp2.le)
    have hpForm : p = 2 * ((d : ℝ) + 2 * s) / (d : ℝ) := by
      dsimp only [p, κ]
      field_simp [hdR.ne']
    have hline : (d : ℝ) * invExponent (ENNReal.ofReal p) +
        2 * s * invExponent (ENNReal.ofReal p) = (d : ℝ) / 2 := by
      calc
        _ = ((d : ℝ) + 2 * s) / p := by rw [hinv]; ring
        _ = (d : ℝ) / 2 := by
          rw [hpForm]
          have hden : 0 < (d : ℝ) + 2 * s := by linarith only [hdR, hs0]
          field_simp [hdR.ne', hden.ne']
    obtain ⟨hfinite, hbound⟩ := hSob (ENNReal.ofReal p) (ENNReal.ofReal p)
      hpENN hpENN hline I w hw hA hE
    have htime : invExponent (ENNReal.ofReal p) * p = 1 := by
      rw [hinv]
      exact inv_mul_cancel₀ hp0.ne'
    have hmass : (1 - 2 * invExponent (ENNReal.ofReal p)) * p = p - 2 := by
      rw [hinv]
      field_simp [hp0.ne']
    have hpower := ENNReal.rpow_le_rpow hbound hp0.le
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le,
      ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, htime, hmass,
      ENNReal.rpow_one] at hpower
    exact ⟨hfinite, by simpa only [mul_assoc, mul_left_comm, mul_comm] using hpower⟩
  · have hlow : (d : ℝ) ≤ 2 * s := le_of_not_gt hsub
    obtain ⟨G, hG, hGN⟩ := low_dimension_gagliardo_nirenberg_finite_exists
      hd hs0 hs1 hlow hp2
    refine ⟨G ^ κ, Real.rpow_pos_of_pos hG _, ?_⟩
    intro I w hw hA hE
    let μ := (volume : Measure ℝ).restrict I
    let A := mixedLpNorm ∞ 2 I Set.univ w
    let L := fun t : ℝ => eLpNorm (fun x => w (t, x)) 2
      (volume : Measure (Space d))
    let F := fun t : ℝ => eLpNorm (fun x => w (t, x)) (ENNReal.ofReal p)
      (volume : Measure (Space d))
    let e := fun t : ℝ => fractionalEnergy s Set.univ Set.univ
      (fun x => w (t, x))
    have hα : ((d : ℝ) / 2 - (d : ℝ) / p) / s = 1 / κ := by
      field_simp [hp0.ne', hs0.ne', hκ0.ne']
      dsimp only [p, κ]
      field_simp [hdR.ne']
      ring
    have hβ : 0 ≤ 1 - 1 / κ := by
      have hle : 1 / κ ≤ 1 := (div_le_one hκ0).mpr hκ1.le
      exact sub_nonneg.mpr hle
    have hEL : ∀ᵐ t ∂μ, MemHs s (fun x => w (t, x)) :=
      allDimension_gain_ae_memHs s I w hw hA hE
    have hLm : Measurable L := by
      simpa only [L, Measure.restrict_univ] using
        measurable_spatial_eLpNorm_two Set.univ w hw
    have hLA : ∀ᵐ t ∂μ, L t ≤ A := by
      have hm : AEStronglyMeasurable L μ :=
        hLm.aestronglyMeasurable.mono_measure Measure.restrict_le_self
      have hsup : eLpNorm L ∞ μ = A := by
        simp only [A, L, mixedLpNorm, Measure.restrict_univ, μ]
      rw [← hsup, eLpNorm_exponent_top hm]
      simpa only [eNorm_eq_self] using (ae_le_eLpNormEssSup (f := L) (μ := μ))
    have hFm : Measurable F := by
      simpa only [F, Measure.restrict_univ] using
        measurable_spatial_eLpNorm (ENNReal.ofReal p) Set.univ w hw
    have hF : AEStronglyMeasurable F μ :=
      hFm.aestronglyMeasurable.mono_measure Measure.restrict_le_self
    have he : Measurable e := measurable_global_energy_sections s w hw
    have hpoint : ∀ᵐ t ∂μ, F t ^ p ≤
        ENNReal.ofReal (G ^ κ) * A ^ (p - 2) * e t := by
      filter_upwards [hEL, hLA] with t ht htA
      obtain ⟨hmem, hgn⟩ := hGN (fun x => w (t, x)) ht
      rw [hα, ← eLpNorm_two_toReal_sq_eq_integral_sq _ ht.1] at hgn
      simp only [← Real.rpow_natCast] at hgn
      rw [← Real.rpow_mul ENNReal.toReal_nonneg] at hgn
      have h := ENNReal.ofReal_le_ofReal hgn
      rw [ENNReal.ofReal_mul (mul_nonneg hG.le
          (Real.rpow_nonneg ENNReal.toReal_nonneg _)),
        ENNReal.ofReal_mul hG.le,
        allDimension_gain_ofReal_rpow _ hmem.eLpNorm_lt_top _ (by norm_num),
        allDimension_gain_ofReal_rpow _ ht.2 _ (by positivity),
        allDimension_gain_ofReal_rpow _ ht.1.eLpNorm_lt_top _ (mul_nonneg (by norm_num) hβ)] at h
      have hpow := ENNReal.rpow_le_rpow h hκ0.le
      simp only [ENNReal.mul_rpow_of_nonneg _ _ hκ0.le] at hpow
      have htime : (1 / κ) * κ = 1 := by field_simp [hκ0.ne']
      have hmass : (2 * (1 - 1 / κ)) * κ = p - 2 := by
        dsimp only [p]
        field_simp [hκ0.ne']
      norm_num only [Nat.cast_ofNat] at hpow
      rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
        htime] at hpow
      rw [hmass, ENNReal.rpow_one,
        ENNReal.ofReal_rpow_of_nonneg hG.le hκ0.le] at hpow
      change F t ^ p ≤ ENNReal.ofReal (G ^ κ) * e t * L t ^ (p - 2) at hpow
      calc
        F t ^ p ≤ ENNReal.ofReal (G ^ κ) * e t * L t ^ (p - 2) := hpow
        _ ≤ ENNReal.ofReal (G ^ κ) * e t * A ^ (p - 2) :=
          mul_le_mul' le_rfl (ENNReal.rpow_le_rpow htA (by linarith only [hp2]))
        _ = _ := by ac_rfl
    have hpow : eLpNorm F (ENNReal.ofReal p) μ ^ p = ∫⁻ t, F t ^ p ∂μ := by
      let pn : ℝ≥0 := ⟨p, hp0.le⟩
      have hpn : pn ≠ 0 := by
        intro h
        exact hp0.ne' (congrArg (fun z : ℝ≥0 => (z : ℝ)) h)
      have hnorm := eLpNorm_nnreal_pow_eq_lintegral (p := pn) hpn hF
      change eLpNorm F (pn : ℝ≥0∞) μ ^ p = ∫⁻ t, ‖F t‖ₑ ^ p ∂μ at hnorm
      have hcast : ENNReal.ofReal p = (pn : ℝ≥0∞) :=
        ENNReal.ofReal_eq_coe_nnreal hp0.le
      rw [hcast]
      simpa only [eNorm_eq_self] using hnorm
    have hbound : mixedLpNorm (ENNReal.ofReal p) (ENNReal.ofReal p)
        I Set.univ w ^ p ≤ ENNReal.ofReal (G ^ κ) * A ^ (p - 2) *
          (∫⁻ t in I, e t) := by
      unfold mixedLpNorm
      simp only [Measure.restrict_univ]
      change eLpNorm F (ENNReal.ofReal p) μ ^ p ≤ _
      rw [hpow]
      calc
        (∫⁻ t, F t ^ p ∂μ) ≤ ∫⁻ t,
            ENNReal.ofReal (G ^ κ) * A ^ (p - 2) * e t ∂μ :=
          lintegral_mono_ae hpoint
        _ = _ := by rw [lintegral_const_mul _ he]
    have hright : ENNReal.ofReal (G ^ κ) * A ^ (p - 2) *
        (∫⁻ t in I, e t) < ∞ := by
      exact ENNReal.mul_lt_top
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
          (ENNReal.rpow_lt_top_of_nonneg (by linarith only [hp2]) hA.ne)) hE
    exact ⟨(ENNReal.rpow_lt_top_iff_of_pos hp0).mp (hbound.trans_lt hright), hbound⟩

end MathLeanDirichletHeatKernelBounds.Internal
