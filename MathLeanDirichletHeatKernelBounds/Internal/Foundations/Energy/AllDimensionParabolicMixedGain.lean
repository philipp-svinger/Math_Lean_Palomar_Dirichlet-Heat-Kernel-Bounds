/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.ParabolicSobolev
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.LowDimensionGagliardoNirenberg

/-! The homogeneous mixed parabolic energy gain in every positive dimension.
This is an analytic bridge for local boundedness, not a PDE closure theorem. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open MeasureTheory
open scoped ENNReal NNReal

private theorem allDimension_mixedGain_ae_memHs {d : ℕ} (s : ℝ) (I : Set ℝ)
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

private theorem allDimension_mixedGain_ofReal_rpow (z : ℝ≥0∞) (hz : z < ∞)
    (a : ℝ) (ha : 0 ≤ a) : ENNReal.ofReal (z.toReal ^ a) = z ^ a := by
  rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg ha,
    ENNReal.ofReal_toReal hz.ne]

/-- Finite exponents on the exact parabolic energy line give a homogeneous
mixed gain in every positive dimension. The coefficient depends only on the
fixed d,s,Q,P and precedes every time set and measurable function. Slice Hˢ
membership and the essential L² bound are derived from the two actual finite
energy norms; no support or time-set regularity assumption is needed. -/
theorem all_dimension_parabolic_mixed_gain_exists {d : ℕ}
    (hd : 0 < d) (s : ℝ) (hs0 : 0 < s) (hs1 : s < 1)
    (Q P : ℝ) (hQ2 : 2 < Q) (hP2 : 2 < P)
    (hline : (d : ℝ) / P + 2 * s / Q = (d : ℝ) / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (I : Set ℝ) (w : SpaceTime d → ℝ),
      Measurable w → mixedLpNorm ∞ 2 I Set.univ w < ∞ →
      (∫⁻ t in I, fractionalEnergy s Set.univ Set.univ
        (fun x => w (t, x))) < ∞ →
      mixedLpNorm (ENNReal.ofReal Q) (ENNReal.ofReal P) I Set.univ w < ∞ ∧
      mixedLpNorm (ENNReal.ofReal Q) (ENNReal.ofReal P) I Set.univ w ^ Q ≤
        ENNReal.ofReal C * mixedLpNorm ∞ 2 I Set.univ w ^ (Q - 2) *
          (∫⁻ t in I, fractionalEnergy s Set.univ Set.univ
            (fun x => w (t, x))) := by
  have hQ0 : 0 < Q := lt_trans (by norm_num) hQ2
  have hP0 : 0 < P := lt_trans (by norm_num) hP2
  have hinvQ : invExponent (ENNReal.ofReal Q) = Q⁻¹ := by
    simp [invExponent, hQ0.le]
  have hinvP : invExponent (ENNReal.ofReal P) = P⁻¹ := by
    simp [invExponent, hP0.le]
  by_cases hsub : 2 * s < (d : ℝ)
  · obtain ⟨C, hC, hSob⟩ := parabolic_mixed_energy_bound s ⟨hs0, hs1⟩ hsub
    refine ⟨C, hC, ?_⟩
    intro I w hw hA hE
    have hQENN : (2 : ℝ≥0∞) ≤ ENNReal.ofReal Q := by
      simpa using (ENNReal.ofReal_le_ofReal hQ2.le)
    have hPENN : (2 : ℝ≥0∞) ≤ ENNReal.ofReal P := by
      simpa using (ENNReal.ofReal_le_ofReal hP2.le)
    have hlineENN : (d : ℝ) * invExponent (ENNReal.ofReal P) +
        2 * s * invExponent (ENNReal.ofReal Q) = (d : ℝ) / 2 := by
      simpa only [hinvP, hinvQ, div_eq_mul_inv] using hline
    obtain ⟨hfinite, hbound⟩ := hSob (ENNReal.ofReal Q) (ENNReal.ofReal P)
      hQENN hPENN hlineENN I w hw hA hE
    have htime : invExponent (ENNReal.ofReal Q) * Q = 1 := by
      rw [hinvQ]
      exact inv_mul_cancel₀ hQ0.ne'
    have hmass : (1 - 2 * invExponent (ENNReal.ofReal Q)) * Q = Q - 2 := by
      rw [hinvQ]
      field_simp [hQ0.ne']
    have hpower := ENNReal.rpow_le_rpow hbound hQ0.le
    rw [ENNReal.mul_rpow_of_nonneg _ _ hQ0.le,
      ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, htime, hmass,
      ENNReal.rpow_one] at hpower
    exact ⟨hfinite, by simpa only [mul_assoc, mul_left_comm, mul_comm] using hpower⟩
  · have hlow : (d : ℝ) ≤ 2 * s := le_of_not_gt hsub
    obtain ⟨G, hG, hGN⟩ := low_dimension_gagliardo_nirenberg_finite_exists
      hd hs0 hs1 hlow hP2
    let k : ℝ := Q / 2
    have hk0 : 0 < k := div_pos hQ0 (by norm_num)
    refine ⟨G ^ k, Real.rpow_pos_of_pos hG _, ?_⟩
    intro I w hw hA hE
    let μ := (volume : Measure ℝ).restrict I
    let A := mixedLpNorm ∞ 2 I Set.univ w
    let L := fun t : ℝ => eLpNorm (fun x => w (t, x)) 2
      (volume : Measure (Space d))
    let F := fun t : ℝ => eLpNorm (fun x => w (t, x)) (ENNReal.ofReal P)
      (volume : Measure (Space d))
    let e := fun t : ℝ => fractionalEnergy s Set.univ Set.univ
      (fun x => w (t, x))
    have hα : ((d : ℝ) / 2 - (d : ℝ) / P) / s = 2 / Q := by
      have hdiff : (d : ℝ) / 2 - (d : ℝ) / P = 2 * s / Q := by
        linarith only [hline]
      rw [hdiff]
      field_simp [hs0.ne', hQ0.ne']
    have hβ : 0 ≤ 1 - 2 / Q := by
      exact sub_nonneg.mpr ((div_le_one hQ0).mpr hQ2.le)
    have hEL : ∀ᵐ t ∂μ, MemHs s (fun x => w (t, x)) :=
      allDimension_mixedGain_ae_memHs s I w hw hA hE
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
        measurable_spatial_eLpNorm (ENNReal.ofReal P) Set.univ w hw
    have hF : AEStronglyMeasurable F μ :=
      hFm.aestronglyMeasurable.mono_measure Measure.restrict_le_self
    have he : Measurable e := measurable_global_energy_sections s w hw
    have hpoint : ∀ᵐ t ∂μ, F t ^ Q ≤
        ENNReal.ofReal (G ^ k) * A ^ (Q - 2) * e t := by
      filter_upwards [hEL, hLA] with t ht htA
      obtain ⟨hmem, hgn⟩ := hGN (fun x => w (t, x)) ht
      rw [hα, ← eLpNorm_two_toReal_sq_eq_integral_sq _ ht.1] at hgn
      simp only [← Real.rpow_natCast] at hgn
      rw [← Real.rpow_mul ENNReal.toReal_nonneg] at hgn
      have h := ENNReal.ofReal_le_ofReal hgn
      rw [ENNReal.ofReal_mul (mul_nonneg hG.le
          (Real.rpow_nonneg ENNReal.toReal_nonneg _)),
        ENNReal.ofReal_mul hG.le,
        allDimension_mixedGain_ofReal_rpow _ hmem.eLpNorm_lt_top _ (by norm_num),
        allDimension_mixedGain_ofReal_rpow _ ht.2 _ (by positivity),
        allDimension_mixedGain_ofReal_rpow _ ht.1.eLpNorm_lt_top _
          (mul_nonneg (by norm_num) hβ)] at h
      have hpow := ENNReal.rpow_le_rpow h hk0.le
      simp only [ENNReal.mul_rpow_of_nonneg _ _ hk0.le] at hpow
      have htime : (2 / Q) * k = 1 := by
        dsimp only [k]
        field_simp [hQ0.ne']
      have hleft : 2 * k = Q := by
        dsimp only [k]
        ring
      have hmass : (2 * (1 - 2 / Q)) * k = Q - 2 := by
        calc
          (2 * (1 - 2 / Q)) * k = Q - 2 * (Q⁻¹ * Q) := by
            dsimp only [k]
            ring
          _ = Q - 2 := by rw [inv_mul_cancel₀ hQ0.ne', mul_one]
      norm_num only [Nat.cast_ofNat] at hpow
      rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
        hleft, htime] at hpow
      rw [hmass, ENNReal.rpow_one,
        ENNReal.ofReal_rpow_of_nonneg hG.le hk0.le] at hpow
      change F t ^ Q ≤ ENNReal.ofReal (G ^ k) * e t * L t ^ (Q - 2) at hpow
      calc
        F t ^ Q ≤ ENNReal.ofReal (G ^ k) * e t * L t ^ (Q - 2) := hpow
        _ ≤ ENNReal.ofReal (G ^ k) * e t * A ^ (Q - 2) :=
          mul_le_mul' le_rfl (ENNReal.rpow_le_rpow htA (by linarith only [hQ2]))
        _ = _ := by ac_rfl
    have hpow : eLpNorm F (ENNReal.ofReal Q) μ ^ Q = ∫⁻ t, F t ^ Q ∂μ := by
      let pn : ℝ≥0 := ⟨Q, hQ0.le⟩
      have hpn : pn ≠ 0 := by
        intro h
        exact hQ0.ne' (congrArg (fun z : ℝ≥0 => (z : ℝ)) h)
      have hnorm := eLpNorm_nnreal_pow_eq_lintegral (p := pn) hpn hF
      change eLpNorm F (pn : ℝ≥0∞) μ ^ Q = ∫⁻ t, ‖F t‖ₑ ^ Q ∂μ at hnorm
      have hcast : ENNReal.ofReal Q = (pn : ℝ≥0∞) :=
        ENNReal.ofReal_eq_coe_nnreal hQ0.le
      rw [hcast]
      simpa only [eNorm_eq_self] using hnorm
    have hbound : mixedLpNorm (ENNReal.ofReal Q) (ENNReal.ofReal P)
        I Set.univ w ^ Q ≤ ENNReal.ofReal (G ^ k) * A ^ (Q - 2) *
          (∫⁻ t in I, e t) := by
      unfold mixedLpNorm
      simp only [Measure.restrict_univ]
      change eLpNorm F (ENNReal.ofReal Q) μ ^ Q ≤ _
      rw [hpow]
      calc
        (∫⁻ t, F t ^ Q ∂μ) ≤ ∫⁻ t,
            ENNReal.ofReal (G ^ k) * A ^ (Q - 2) * e t ∂μ :=
          lintegral_mono_ae hpoint
        _ = _ := by rw [lintegral_const_mul _ he]
    have hright : ENNReal.ofReal (G ^ k) * A ^ (Q - 2) *
        (∫⁻ t in I, e t) < ∞ := by
      exact ENNReal.mul_lt_top
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
          (ENNReal.rpow_lt_top_of_nonneg (by linarith only [hQ2]) hA.ne)) hE
    exact ⟨(ENNReal.rpow_lt_top_iff_of_pos hQ0).mp (hbound.trans_lt hright), hbound⟩

end MathLeanDirichletHeatKernelBounds.Internal
