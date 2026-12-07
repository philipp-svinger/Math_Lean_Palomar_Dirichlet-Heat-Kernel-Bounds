/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.MixedNorms
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.SupercriticalInfinityGain
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.EnergyLowerOrder
import Mathlib.MeasureTheory.Function.L2Space

/-! The actual whole-space supercritical parabolic endpoint energy gain.
The spatial infinity exponent is retained, including in the low dimensions. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open MeasureTheory
open scoped ENNReal NNReal

private theorem supercritical_parabolic_infinity_ae_memHs {d : ℕ}
    (s : ℝ) (I : Set ℝ) (w : SpaceTime d → ℝ) (hw : Measurable w)
    (hA : mixedLpNorm ∞ 2 I Set.univ w < ∞)
    (hE : (∫⁻ t in I, fractionalEnergy s Set.univ Set.univ
      (fun x => w (t, x))) < ∞) :
    ∀ᵐ t ∂(volume : Measure ℝ).restrict I,
      MemHs s (fun x => w (t, x)) := by
  have hL : ∀ᵐ t ∂(volume : Measure ℝ).restrict I,
      eLpNorm (fun x => w (t, x)) 2 (volume : Measure (Space d)) < ∞ := by
    apply ae_lt_top_of_ennreal_eLpNorm_lt_top
      ((volume : Measure ℝ).restrict I) ∞ (by simp)
    simpa only [mixedLpNorm, Measure.restrict_univ] using hA
  have hEnergy := ae_lt_top (measurable_global_energy_sections s w hw) hE.ne
  filter_upwards [hL, hEnergy] with t ht he
  exact ⟨(memLp_iff_eLpNorm_of_ne_zero (by norm_num)).2 ht, he⟩

private theorem supercritical_parabolic_infinity_ofReal_rpow
    (z : ℝ≥0∞) (hz : z < ∞) (a : ℝ) (ha : 0 ≤ a) :
    ENNReal.ofReal (z.toReal ^ a) = z ^ a := by
  rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg ha,
    ENNReal.ofReal_toReal hz.ne]

/-- The actual supercritical parabolic endpoint on an arbitrary time set.
The constant depends only on d and s and precedes the time set and data.
Cylinder a.e. strong measurability is the only measurability premise. -/
theorem supercritical_parabolic_infinity_gain_exists {d : ℕ}
    (hd : 0 < d) (s : ℝ) (hs0 : 0 < s) (hs1 : s < 1)
    (hsc : (d : ℝ) < 2 * s) :
    ∃ C : ℝ, 0 < C ∧ ∀ (I : Set ℝ) (w : SpaceTime d → ℝ),
      AEStronglyMeasurable w
        ((volume : Measure (SpaceTime d)).restrict (I ×ˢ Set.univ)) →
      mixedLpNorm ∞ 2 I Set.univ w < ∞ →
      (∫⁻ t in I, fractionalEnergy s Set.univ Set.univ
        (fun x => w (t, x))) < ∞ →
      mixedLpNorm (ENNReal.ofReal (4 * s / (d : ℝ))) ∞
          I Set.univ w < ∞ ∧
        mixedLpNorm (ENNReal.ofReal (4 * s / (d : ℝ))) ∞
            I Set.univ w ^ (4 * s / (d : ℝ)) ≤
          ENNReal.ofReal C * mixedLpNorm ∞ 2 I Set.univ w ^
              (4 * s / (d : ℝ) - 2) *
            (∫⁻ t in I, fractionalEnergy s Set.univ Set.univ
              (fun x => w (t, x))) := by
  obtain ⟨G, hG, hGN⟩ :=
    supercritical_global_gagliardo_nirenberg_infinity_exists
      hd hs0 hs1 hsc
  let Q : ℝ := 4 * s / (d : ℝ)
  let α : ℝ := (d : ℝ) / (2 * s)
  let k : ℝ := Q / 2
  have hdR : 0 < (d : ℝ) := by exact_mod_cast hd
  have hQ2 : 2 < Q := by
    dsimp only [Q]
    apply (lt_div_iff₀ hdR).2
    nlinarith only [hsc]
  have hQ0 : 0 < Q := lt_trans (by norm_num) hQ2
  have hk0 : 0 < k := div_pos hQ0 (by norm_num)
  have hα0 : 0 < α := by
    dsimp only [α]
    positivity
  have hα1 : α < 1 := by
    dsimp only [α]
    apply (div_lt_one (by positivity : 0 < 2 * s)).2
    nlinarith only [hsc]
  have htime : α * k = 1 := by
    dsimp only [α, k, Q]
    field_simp [hdR.ne', hs0.ne']
    ring
  have hleft : 2 * k = Q := by
    dsimp only [k]
    ring
  have hmass : (2 * (1 - α)) * k = Q - 2 := by
    dsimp only [α, k, Q]
    field_simp [hdR.ne', hs0.ne']
    ring
  refine ⟨G ^ k, Real.rpow_pos_of_pos hG _, ?_⟩
  intro I w hw hA hE
  let wm : SpaceTime d → ℝ := hw.mk w
  have hwm : Measurable wm := hw.measurable_mk
  have hrep : w =ᵐ[(volume : Measure (SpaceTime d)).restrict
      (I ×ˢ Set.univ)] wm := hw.ae_eq_mk
  have hAeq : mixedLpNorm ∞ 2 I Set.univ wm =
      mixedLpNorm ∞ 2 I Set.univ w :=
    mixedLpNorm_congr_ae ∞ 2 I Set.univ hrep.symm
  have hNrep : mixedLpNorm (ENNReal.ofReal Q) ∞ I Set.univ wm =
      mixedLpNorm (ENNReal.ofReal Q) ∞ I Set.univ w :=
    mixedLpNorm_congr_ae (ENNReal.ofReal Q) ∞ I Set.univ hrep.symm
  let μ := (volume : Measure ℝ).restrict I
  have hsections := ae_slices_of_ae_spacetime_restrict hrep
  have hEeq :
      (∫⁻ t in I, fractionalEnergy s Set.univ Set.univ
        (fun x => wm (t, x))) =
      (∫⁻ t in I, fractionalEnergy s Set.univ Set.univ
        (fun x => w (t, x))) := by
    apply lintegral_congr_ae
    filter_upwards [hsections] with t ht
    have ht' : (fun x => w (t, x)) =ᵐ[(volume : Measure (Space d))]
        (fun x => wm (t, x)) := by
      simpa only [Measure.restrict_univ, Filter.EventuallyEq] using ht
    exact (fractionalEnergy_congr_ae s Set.univ Set.univ ht').symm
  have hAmodel : mixedLpNorm ∞ 2 I Set.univ wm < ∞ := by
    rw [hAeq]
    exact hA
  have hEmodel :
      (∫⁻ t in I, fractionalEnergy s Set.univ Set.univ
        (fun x => wm (t, x))) < ∞ := by
    rw [hEeq]
    exact hE
  have hHs := supercritical_parabolic_infinity_ae_memHs
    s I wm hwm hAmodel hEmodel
  let A := mixedLpNorm ∞ 2 I Set.univ wm
  let L := fun t : ℝ => eLpNorm (fun x => wm (t, x)) 2
    (volume : Measure (Space d))
  let F := fun t : ℝ => eLpNorm (fun x => wm (t, x)) ∞
    (volume : Measure (Space d))
  let e := fun t : ℝ => fractionalEnergy s Set.univ Set.univ
    (fun x => wm (t, x))
  let E := ∫⁻ t in I, e t
  have hLm : Measurable L := by
    simpa only [L, Measure.restrict_univ] using
      measurable_spatial_eLpNorm_two Set.univ wm hwm
  have hFm : Measurable F := by
    simpa only [F, Measure.restrict_univ] using
      measurable_spatial_eLpNorm ∞ Set.univ wm hwm
  have hF : AEStronglyMeasurable F μ :=
    hFm.aestronglyMeasurable.mono_measure Measure.restrict_le_self
  have he : Measurable e :=
    measurable_global_energy_sections s wm hwm
  have hLA : ∀ᵐ t ∂μ, L t ≤ A := by
    have hm : AEStronglyMeasurable L μ :=
      hLm.aestronglyMeasurable.mono_measure Measure.restrict_le_self
    have hsup : eLpNorm L ∞ μ = A := by
      simp only [A, L, mixedLpNorm, Measure.restrict_univ, μ]
    rw [← hsup, eLpNorm_exponent_top hm]
    simpa only [eNorm_eq_self] using
      (ae_le_eLpNormEssSup (f := L) (μ := μ))
  have hpoint : ∀ᵐ t ∂μ, F t ^ Q ≤
      ENNReal.ofReal (G ^ k) * A ^ (Q - 2) * e t := by
    filter_upwards [hHs, hLA] with t ht htA
    obtain ⟨hInf, hgn⟩ := hGN (fun x => wm (t, x)) ht
    have hgnReal := hgn
    rw [← eLpNorm_two_toReal_sq_eq_integral_sq _ ht.1] at hgnReal
    simp only [← Real.rpow_natCast] at hgnReal
    rw [← Real.rpow_mul ENNReal.toReal_nonneg] at hgnReal
    change (F t).toReal ^ (2 : ℝ) ≤
      G * (e t).toReal ^ α * (L t).toReal ^ (2 * (1 - α)) at hgnReal
    have hgnENN : F t ^ (2 : ℝ) ≤
        ENNReal.ofReal G * e t ^ α * L t ^ (2 * (1 - α)) := by
      have h := ENNReal.ofReal_le_ofReal hgnReal
      rw [ENNReal.ofReal_mul (mul_nonneg hG.le
            (Real.rpow_nonneg ENNReal.toReal_nonneg _)),
        ENNReal.ofReal_mul hG.le,
        supercritical_parabolic_infinity_ofReal_rpow (e t) ht.2 α hα0.le,
        supercritical_parabolic_infinity_ofReal_rpow (L t) ht.1.eLpNorm_lt_top
          (2 * (1 - α)) (by positivity),
        supercritical_parabolic_infinity_ofReal_rpow (F t) hInf.eLpNorm_lt_top
          2 (by norm_num)] at h
      exact h
    have hpow := ENNReal.rpow_le_rpow hgnENN hk0.le
    simp only [ENNReal.mul_rpow_of_nonneg _ _ hk0.le] at hpow
    rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
      hleft, htime, hmass, ENNReal.rpow_one,
      ENNReal.ofReal_rpow_of_nonneg hG.le hk0.le] at hpow
    change F t ^ Q ≤ ENNReal.ofReal (G ^ k) * e t * L t ^ (Q - 2)
      at hpow
    calc
      F t ^ Q ≤ ENNReal.ofReal (G ^ k) * e t * L t ^ (Q - 2) := hpow
      _ ≤ ENNReal.ofReal (G ^ k) * e t * A ^ (Q - 2) :=
        mul_le_mul' le_rfl (ENNReal.rpow_le_rpow htA (by linarith only [hQ2]))
      _ = ENNReal.ofReal (G ^ k) * A ^ (Q - 2) * e t := by ac_rfl
  have hpow : eLpNorm F (ENNReal.ofReal Q) μ ^ Q =
      ∫⁻ t, F t ^ Q ∂μ := by
    let pn : ℝ≥0 := ⟨Q, hQ0.le⟩
    have hpn : pn ≠ 0 := by
      intro h
      exact hQ0.ne' (congrArg (fun z : ℝ≥0 => (z : ℝ)) h)
    have hnorm := eLpNorm_nnreal_pow_eq_lintegral (p := pn) hpn hF
    change eLpNorm F (pn : ℝ≥0∞) μ ^ Q =
      ∫⁻ t, ‖F t‖ₑ ^ Q ∂μ at hnorm
    have hcast : ENNReal.ofReal Q = (pn : ℝ≥0∞) :=
      ENNReal.ofReal_eq_coe_nnreal hQ0.le
    rw [hcast]
    simpa only [eNorm_eq_self] using hnorm
  have hbound : mixedLpNorm (ENNReal.ofReal Q) ∞ I Set.univ wm ^ Q ≤
      ENNReal.ofReal (G ^ k) * A ^ (Q - 2) * E := by
    unfold mixedLpNorm
    simp only [Measure.restrict_univ]
    change eLpNorm F (ENNReal.ofReal Q) μ ^ Q ≤ _
    rw [hpow]
    calc
      (∫⁻ t, F t ^ Q ∂μ) ≤
          ∫⁻ t, ENNReal.ofReal (G ^ k) * A ^ (Q - 2) * e t ∂μ :=
        lintegral_mono_ae hpoint
      _ = ENNReal.ofReal (G ^ k) * A ^ (Q - 2) * E := by
        rw [lintegral_const_mul _ he]
  have hright : ENNReal.ofReal (G ^ k) * A ^ (Q - 2) * E < ∞ := by
    exact ENNReal.mul_lt_top
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (ENNReal.rpow_lt_top_of_nonneg (by linarith only [hQ2]) hAmodel.ne))
      (by simpa only [E, e] using hEmodel)
  have hfinite : mixedLpNorm (ENNReal.ofReal Q) ∞ I Set.univ wm < ∞ := by
    exact (ENNReal.rpow_lt_top_iff_of_pos hQ0).mp (hbound.trans_lt hright)
  refine ⟨?_, ?_⟩
  · rw [← hNrep]
    exact hfinite
  · rw [← hNrep, ← hAeq, ← hEeq]
    exact hbound

end MathLeanDirichletHeatKernelBounds.Internal
