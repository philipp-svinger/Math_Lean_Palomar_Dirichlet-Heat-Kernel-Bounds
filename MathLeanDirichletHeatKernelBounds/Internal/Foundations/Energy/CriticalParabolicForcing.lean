/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.ParabolicSobolev
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.CriticalPhysicalFiniteBound

/-! Critical-dimensional analytic forcing bound, with actual zero exterior data.
The actual energy and zero exterior data supply every slice hypothesis. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open MeasureTheory
open scoped ENNReal NNReal

private theorem critical_forcing_conjugate_inverse (a b : ℝ≥0∞)
    [ENNReal.HolderConjugate a b] : invExponent b = 1 - invExponent a := by
  have ha : a ≠ 0 := ne_of_gt
    (zero_lt_one.trans_le (ENNReal.HolderConjugate.one_le a b))
  have hb : b ≠ 0 := ne_of_gt
    (zero_lt_one.trans_le (ENNReal.HolderConjugate.one_le b a))
  have h := congrArg ENNReal.toReal
    (ENNReal.HolderTriple.inv_add_inv_eq_inv a b 1)
  rw [ENNReal.toReal_add (ENNReal.inv_ne_top.mpr ha)
    (ENNReal.inv_ne_top.mpr hb)] at h
  simp only [inv_one, ENNReal.toReal_one] at h
  dsimp only [invExponent]
  linarith only [h]

private theorem critical_forcing_inverse_antitone {a b : ℝ≥0∞}
    (ha : 0 < a) (hab : a ≤ b) : invExponent b ≤ invExponent a := by
  exact ENNReal.toReal_mono (ENNReal.inv_ne_top.mpr ha.ne')
    (ENNReal.inv_le_inv.mpr hab)

private theorem critical_forcing_time_measure (s t₀ : ℝ) {R : ℝ}
    (hR : 0 < R) {b : ℝ} (hb : 0 ≤ b) :
    volume (Set.Ioo (t₀ - R ^ (2 * s)) t₀) ^ b =
      ENNReal.ofReal (R ^ (2 * s * b)) := by
  have hm : volume (Set.Ioo (t₀ - R ^ (2 * s)) t₀) =
      ENNReal.ofReal (R ^ (2 * s)) := by
    rw [Real.volume_Ioo]
    congr 1
    ring
  rw [hm, ENNReal.ofReal_rpow_of_nonneg (by positivity) hb,
    ← Real.rpow_mul hR.le]

/-- The actual energy class gives actual Hs sections. Supremum-in-time L2
is used directly, so this lemma does not require a finite time interval. -/
theorem critical_forcing_ae_memHs {d : ℕ} (s : ℝ) (I : Set ℝ)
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

/-- Integration of the physical finite-p zero-exterior estimate. The slice
membership and exterior condition are consequences of the actual input data.
The energy remains extended-valued until its almost-everywhere finiteness
has been established. -/
theorem critical_forcing_mixed_two_finite_bound {d : ℕ}
    (hd : 0 < d) {s p : ℝ} (hs : 0 < s ∧ s < 1)
    (heq : (d : ℝ) = 2 * s) (hp : 2 < p) :
    ∃ K : ℝ, 0 < K ∧ ∀ R : ℝ, 0 < R → ∀ (x₀ : Space d)
      (I : Set ℝ) (w : SpaceTime d → ℝ), Measurable w →
      mixedLpNorm ∞ 2 I Set.univ w < ∞ →
      (∫⁻ t in I, fractionalEnergy s Set.univ Set.univ
        (fun x => w (t, x))) < ∞ →
      w =ᵐ[(volume : Measure (SpaceTime d)).restrict
        (I ×ˢ (Metric.ball x₀ R)ᶜ)] 0 →
      mixedLpNorm 2 (ENNReal.ofReal p) I Set.univ w ≤
        ENNReal.ofReal (K * R ^ ((d : ℝ) / p)) *
          (∫⁻ t in I, fractionalEnergy s Set.univ Set.univ
            (fun x => w (t, x))) ^ (1 / 2 : ℝ) := by
  obtain ⟨C, hC, hsp⟩ := critical_physical_zeroExterior_finite_bound_exists
    hd hs.1 hs.2 heq.le hp
  refine ⟨C ^ (1 / 2 : ℝ), Real.rpow_pos_of_pos hC _, ?_⟩
  intro R hR x₀ I w hw hA hE hz
  let μ := (volume : Measure ℝ).restrict I
  let F := fun t : ℝ => eLpNorm (fun x => w (t, x)) (ENNReal.ofReal p)
    (volume : Measure (Space d))
  let E := ∫⁻ t in I, fractionalEnergy s Set.univ Set.univ (fun x => w (t, x))
  have hHs := critical_forcing_ae_memHs s I w hw hA hE
  have hzero := ae_slices_of_ae_spacetime_restrict hz
  have hm : Measurable F := by
    simpa only [F, Measure.restrict_univ] using
      measurable_spatial_eLpNorm (ENNReal.ofReal p) Set.univ w hw
  have hF : AEStronglyMeasurable F μ :=
    hm.aestronglyMeasurable.mono_measure Measure.restrict_le_self
  have hpoint : ∀ᵐ t ∂μ, F t ^ 2 ≤
      ENNReal.ofReal (C * R ^ (2 * (d : ℝ) / p)) *
        fractionalEnergy s Set.univ Set.univ (fun x => w (t, x)) := by
    filter_upwards [hHs, hzero] with t ht hzt
    obtain ⟨hmem, hbound⟩ := hsp R hR x₀ (fun x => w (t, x)) ht hzt
    have hexp : 2 * s - (d : ℝ) + 2 * (d : ℝ) / p = 2 * (d : ℝ) / p := by
      rw [heq]
      ring
    rw [hexp] at hbound
    have h := ENNReal.ofReal_le_ofReal hbound
    rw [ENNReal.ofReal_pow ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal hmem.eLpNorm_ne_top,
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal ht.2.ne] at h
    exact h
  have hpow := eLpNorm_nnreal_pow_eq_lintegral (p := (2 : ℝ≥0))
    (by norm_num) hF
  norm_num at hpow
  have hsq : mixedLpNorm 2 (ENNReal.ofReal p) I Set.univ w ^ 2 ≤
      ENNReal.ofReal (C * R ^ (2 * (d : ℝ) / p)) * E := by
    change (eLpNorm (fun t => eLpNorm (fun x => w (t, x))
      (ENNReal.ofReal p) (volume.restrict Set.univ)) 2 μ) ^ 2 ≤ _
    simp only [Measure.restrict_univ]
    change eLpNorm F 2 μ ^ 2 ≤ _
    rw [hpow]
    calc
      (∫⁻ t, F t ^ 2 ∂μ) ≤ ∫⁻ t,
          ENNReal.ofReal (C * R ^ (2 * (d : ℝ) / p)) *
            fractionalEnergy s Set.univ Set.univ (fun x => w (t, x)) ∂μ :=
        lintegral_mono_ae hpoint
      _ = _ := by
        rw [lintegral_const_mul _ (measurable_global_energy_sections s w hw)]
  have hroot := ENNReal.rpow_le_rpow hsq (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have hleft : (mixedLpNorm 2 (ENNReal.ofReal p) I Set.univ w ^ 2) ^
      (1 / 2 : ℝ) = mixedLpNorm 2 (ENNReal.ofReal p) I Set.univ w := by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  have hcoef : (C * R ^ (2 * (d : ℝ) / p)) ^ (1 / 2 : ℝ) =
      C ^ (1 / 2 : ℝ) * R ^ ((d : ℝ) / p) := by
    have hexp : (2 * (d : ℝ) / p) * (1 / 2 : ℝ) = (d : ℝ) / p := by ring
    rw [Real.mul_rpow hC.le (Real.rpow_nonneg hR.le _), ← Real.rpow_mul hR.le]
    rw [hexp]
  rw [hleft, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), hcoef] at hroot
  exact hroot

/-- Critical-dimensional counterpart of `parabolic_forcing_cylinder_bound`.
The only additional geometric input is actual joint AE zero exterior on
the time cylinder. All radii, including radii greater than one, are allowed. -/
theorem critical_parabolic_forcing_cylinder_bound {d : ℕ} (s : ℝ)
    (hs : 0 < s ∧ s < 1) (hd : 0 < d) (heq : (d : ℝ) = 2 * s)
    (q q' r r' : ℝ≥0∞) [ENNReal.HolderConjugate q q']
    [ENNReal.HolderConjugate r r']
    (hforcing : 2 * s * invExponent q + (d : ℝ) * invExponent r < 2 * s) :
    ∃ C : ℝ, 0 < C ∧ ∀ (R : ℝ), 0 < R → ∀ (t₀ : ℝ) (x₀ : Space d)
      (D : Set (Space d)), D ⊆ Metric.ball x₀ R → ∀ (w : SpaceTime d → ℝ),
      let I := Set.Ioo (t₀ - R ^ (2 * s)) t₀
      Measurable w → mixedLpNorm ∞ 2 I Set.univ w < ∞ →
      (∫⁻ t in I, fractionalEnergy s Set.univ Set.univ
        (fun x => w (t, x))) < ∞ →
      w =ᵐ[(volume : Measure (SpaceTime d)).restrict
        (I ×ˢ (Metric.ball x₀ R)ᶜ)] 0 →
      mixedLpNorm q' r' I D w < ∞ ∧
      mixedLpNorm q' r' I D w ≤
        ENNReal.ofReal (C * R ^ ((d : ℝ) / 2 + 2 * s -
          (d : ℝ) * invExponent r - 2 * s * invExponent q)) *
          (mixedLpNorm ∞ 2 I Set.univ w + (∫⁻ t in I,
            fractionalEnergy s Set.univ Set.univ (fun x => w (t, x))) ^ (1 / 2 : ℝ)) := by
  have hq' : 1 ≤ q' := ENNReal.HolderConjugate.one_le q' q
  have hr' : 1 ≤ r' := ENNReal.HolderConjugate.one_le r' r
  have hqi := critical_forcing_conjugate_inverse q q'
  have hri := critical_forcing_conjugate_inverse r r'
  have hα : 0 ≤ invExponent q := ENNReal.toReal_nonneg
  have hβ : 0 ≤ invExponent r := ENNReal.toReal_nonneg
  have hgap : invExponent q + invExponent r < 1 := by
    rw [heq] at hforcing
    nlinarith only [hforcing, hs.1]
  have hqpos : 0 < invExponent q' := by linarith only [hqi, hgap, hβ]
  have hrpos : 0 < invExponent r' := by linarith only [hri, hgap, hα]
  have hqfin : q' ≠ ∞ := by
    intro h
    simp only [h, invExponent_top] at hqpos
    exact (lt_irrefl 0) hqpos
  have hrfin : r' ≠ ∞ := by
    intro h
    simp only [h, invExponent_top] at hrpos
    exact (lt_irrefl 0) hrpos
  by_cases hsmall : r' ≤ 2
  · let a := invExponent r' - 1 / 2
    let b := invExponent q'
    have ha : 0 ≤ a := by
      have h := critical_forcing_inverse_antitone
        (zero_lt_one.trans_le hr') hsmall
      simpa only [a, invExponent_two, sub_nonneg] using h
    have hb : 0 ≤ b := ENNReal.toReal_nonneg
    let V := (volume : Measure (Space d)).real (Metric.ball (0 : Space d) 1)
    have hV : 0 < V := unit_ball_volume_real_pos hd
    refine ⟨V ^ a, Real.rpow_pos_of_pos hV _, ?_⟩
    intro R hR t₀ x₀ D hD w I hw hA hE _hz
    have hI : volume I < ∞ := by
      dsimp only [I]
      rw [Real.volume_Ioo]
      exact ENNReal.ofReal_lt_top
    have hDfin : volume D < ∞ := (measure_mono hD).trans_lt measure_ball_lt_top
    have ht := mixedLpNorm_time_embedding q' ∞ 2 hq' le_top I hI D w hw
    have hx := mixedLpNorm_space_embedding q' r' 2 hq' hr' hsmall I D hDfin w hw
    have hrestrict := mixedLpNorm_mono_space ∞ 2 I (Set.subset_univ D) w hw
    have ht' : mixedLpNorm q' 2 I D w ≤
        mixedLpNorm ∞ 2 I Set.univ w * volume I ^ b := by
      simpa only [b, invExponent, ENNReal.toReal_inv, one_div,
        ENNReal.toReal_top, inv_zero, sub_zero] using
        ht.trans (mul_le_mul' hrestrict le_rfl)
    have hx' : mixedLpNorm q' r' I D w ≤
        volume D ^ a * (mixedLpNorm ∞ 2 I Set.univ w * volume I ^ b) := by
      apply hx.trans
      simpa only [a, invExponent, ENNReal.toReal_inv, one_div,
        ENNReal.toReal_ofNat] using mul_le_mul' le_rfl ht'
    have hm := parabolic_cylinder_measure_factor hd s t₀ x₀ hR D hD a b ha hb
    have hscale : (d : ℝ) * a + 2 * s * b =
        (d : ℝ) / 2 + 2 * s - (d : ℝ) * invExponent r -
          2 * s * invExponent q := by
      dsimp only [a, b]
      rw [hqi, hri]
      ring
    rw [hscale] at hm
    have hbnd : mixedLpNorm q' r' I D w ≤
        ENNReal.ofReal (V ^ a * R ^ ((d : ℝ) / 2 + 2 * s -
          (d : ℝ) * invExponent r - 2 * s * invExponent q)) *
          (mixedLpNorm ∞ 2 I Set.univ w + (∫⁻ t in I,
            fractionalEnergy s Set.univ Set.univ (fun x => w (t, x))) ^ (1 / 2 : ℝ)) := by
      calc
        mixedLpNorm q' r' I D w ≤ (volume D ^ a * volume I ^ b) *
            mixedLpNorm ∞ 2 I Set.univ w := by
          convert hx' using 1; ring
        _ ≤ _ := mul_le_mul' hm le_self_add
    refine ⟨hbnd.trans_lt ?_, hbnd⟩
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.add_lt_top.mpr ⟨hA,
        ENNReal.rpow_lt_top_of_nonneg (by norm_num) hE.ne⟩)
  · have hrgt : 2 < r' := lt_of_not_ge hsmall
    have hr0 : r' ≠ 0 := ne_of_gt (zero_lt_one.trans_le hr')
    have hp : 2 < r'.toReal := by
      have h := (ENNReal.toReal_lt_toReal (by norm_num : (2 : ℝ≥0∞) ≠ ∞) hrfin).mpr hrgt
      simpa only [ENNReal.toReal_ofNat] using h
    have hrinv : invExponent r' < 1 / 2 := by
      have h := (ENNReal.toReal_lt_toReal (ENNReal.inv_ne_top.mpr hr0)
        (by norm_num : (2 : ℝ≥0∞)⁻¹ ≠ ∞)).mpr (ENNReal.inv_lt_inv.mpr hrgt)
      simpa only [invExponent, ENNReal.toReal_inv, ENNReal.toReal_ofNat, one_div] using h
    have hqinv : 1 / 2 < invExponent q' := by
      linarith only [hgap, hqi, hri, hrinv]
    have hqle : q' ≤ 2 := by
      have hreal : ((2 : ℝ≥0∞)⁻¹).toReal ≤ (q'⁻¹).toReal := by
        simpa only [invExponent, ENNReal.toReal_inv, ENNReal.toReal_ofNat, one_div]
          using hqinv.le
      have hinv : (2 : ℝ≥0∞)⁻¹ ≤ q'⁻¹ :=
        (ENNReal.toReal_le_toReal (by norm_num)
          (ENNReal.inv_ne_top.mpr (ne_of_gt (zero_lt_one.trans_le hq')))).mp hreal
      exact ENNReal.inv_le_inv.mp hinv
    obtain ⟨K, hK, htwo⟩ := critical_forcing_mixed_two_finite_bound
      hd hs heq hp
    refine ⟨K, hK, ?_⟩
    intro R hR t₀ x₀ D hD w I hw hA hE hz
    have hI : volume I < ∞ := by
      dsimp only [I]
      rw [Real.volume_Ioo]
      exact ENNReal.ofReal_lt_top
    have hpId : ENNReal.ofReal r'.toReal = r' := ENNReal.ofReal_toReal hrfin
    have htwo' := htwo R hR x₀ I w hw hA hE hz
    rw [hpId] at htwo'
    have ht := mixedLpNorm_time_embedding q' 2 r' hq' hqle I hI Set.univ w hw
    let b := invExponent q' - 1 / 2
    have hb : 0 ≤ b := sub_nonneg.mpr hqinv.le
    have ht' : mixedLpNorm q' r' I Set.univ w ≤
        mixedLpNorm 2 r' I Set.univ w * volume I ^ b := by
      simpa only [b, invExponent, ENNReal.toReal_inv, one_div,
        ENNReal.toReal_ofNat] using ht
    have hm : volume I ^ b = ENNReal.ofReal (R ^ (2 * s * b)) :=
      critical_forcing_time_measure s t₀ hR hb
    have hscale : (d : ℝ) / r'.toReal + 2 * s * b =
        (d : ℝ) / 2 + 2 * s - (d : ℝ) * invExponent r -
          2 * s * invExponent q := by
      have hri' : 1 / r'.toReal = invExponent r' := by
        simp only [invExponent, ENNReal.toReal_inv, one_div]
      rw [div_eq_mul_one_div, hri']
      dsimp only [b]
      rw [hqi, hri, heq]
      ring
    have hcoef : ENNReal.ofReal (K * R ^ ((d : ℝ) / r'.toReal)) * volume I ^ b =
        ENNReal.ofReal (K * R ^ ((d : ℝ) / 2 + 2 * s -
          (d : ℝ) * invExponent r - 2 * s * invExponent q)) := by
      rw [hm, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [mul_assoc, ← Real.rpow_add hR, hscale]
    have hbnd : mixedLpNorm q' r' I D w ≤
        ENNReal.ofReal (K * R ^ ((d : ℝ) / 2 + 2 * s -
          (d : ℝ) * invExponent r - 2 * s * invExponent q)) *
          (mixedLpNorm ∞ 2 I Set.univ w + (∫⁻ t in I,
            fractionalEnergy s Set.univ Set.univ (fun x => w (t, x))) ^ (1 / 2 : ℝ)) := by
      calc
        mixedLpNorm q' r' I D w ≤ mixedLpNorm q' r' I Set.univ w :=
          mixedLpNorm_mono_space q' r' I (Set.subset_univ D) w hw
        _ ≤ (ENNReal.ofReal (K * R ^ ((d : ℝ) / r'.toReal)) *
              (∫⁻ t in I, fractionalEnergy s Set.univ Set.univ
                (fun x => w (t, x))) ^ (1 / 2 : ℝ)) * volume I ^ b :=
          ht'.trans (mul_le_mul' htwo' le_rfl)
        _ = (ENNReal.ofReal (K * R ^ ((d : ℝ) / r'.toReal)) * volume I ^ b) *
            (∫⁻ t in I, fractionalEnergy s Set.univ Set.univ
              (fun x => w (t, x))) ^ (1 / 2 : ℝ) := by ring
        _ ≤ _ := by
          rw [hcoef]
          exact mul_le_mul' le_rfl le_add_self
    refine ⟨hbnd.trans_lt ?_, hbnd⟩
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.add_lt_top.mpr ⟨hA,
        ENNReal.rpow_lt_top_of_nonneg (by norm_num) hE.ne⟩)

end MathLeanDirichletHeatKernelBounds.Internal
