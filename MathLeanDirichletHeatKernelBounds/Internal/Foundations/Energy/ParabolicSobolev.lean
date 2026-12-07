/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.MixedNorms
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.FractionalSobolev

/-! Parabolic energy interpolation and the scaled analytic forcing estimate. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open MeasureTheory
open scoped ENNReal NNReal

/-- A space-time a.e. zero exterior trace identifies every global mixed
norm with its norm on the spatial domain, also at infinite exponents. -/
theorem mixedLpNorm_univ_eq_of_zero_exterior {d : ℕ} (q r : ℝ≥0∞)
    (I : Set ℝ) (D : Set (Space d)) (hD : MeasurableSet D)
    (u : SpaceTime d → ℝ)
    (hzero : u =ᵐ[(volume : Measure (SpaceTime d)).restrict (I ×ˢ Dᶜ)] 0) :
    mixedLpNorm q r I Set.univ u = mixedLpNorm q r I D u := by
  have hslices := ae_slices_of_ae_spacetime_restrict hzero
  unfold mixedLpNorm
  simp only [Measure.restrict_univ]
  apply eLpNorm_congr_ae
  filter_upwards [hslices] with t ht
  rw [← eLpNorm_indicator_eq_eLpNorm_restrict hD.nullMeasurableSet]
  apply eLpNorm_congr_ae
  have hz := (ae_restrict_iff' hD.compl).mp ht
  filter_upwards [hz] with x hx
  by_cases hxd : x ∈ D
  · simp [hxd]
  · simpa [hxd] using hx hxd

/-- The critical mixed bound from a.e. energy slices, on an arbitrary time
set. No finite time measure or integrable spatial L² mass is required. -/
theorem parabolic_critical_mixed_sq_of_energy_slices {d : ℕ} (s : ℝ)
    (hs : 0 < s ∧ s < 1) (hd : 2 * s < (d : ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (I : Set ℝ) (u : SpaceTime d → ℝ),
      Measurable u →
      (∀ᵐ t ∂(volume : Measure ℝ).restrict I, MemHs s (fun x => u (t, x))) →
      (mixedLpNorm 2
        (ENNReal.ofReal (2 * (d : ℝ) / ((d : ℝ) - 2 * s)))
        I Set.univ u) ^ 2 ≤
        ENNReal.ofReal C *
          (∫⁻ t in I, fractionalEnergy s Set.univ Set.univ
            (fun x => u (t, x))) := by
  obtain ⟨C, hC, hSob⟩ := fractionalSobolev s hs hd
  refine ⟨C, hC, ?_⟩
  intro I u hu hslice
  let p := ENNReal.ofReal (2 * (d : ℝ) / ((d : ℝ) - 2 * s))
  let μ := (volume : Measure ℝ).restrict I
  let F := fun t : ℝ => eLpNorm (fun x => u (t, x)) p
    (volume : Measure (Space d))
  have hm : Measurable F := by
    simpa only [F, p, Measure.restrict_univ] using
      measurable_spatial_eLpNorm p Set.univ u hu
  have hF : AEStronglyMeasurable F μ :=
    hm.aestronglyMeasurable.mono_measure Measure.restrict_le_self
  have hpow := eLpNorm_nnreal_pow_eq_lintegral (p := (2 : ℝ≥0))
    (by norm_num) hF
  norm_num at hpow
  have hpoint : ∀ᵐ t ∂μ,
      F t ^ 2 ≤ ENNReal.ofReal C *
        fractionalEnergy s Set.univ Set.univ (fun x => u (t, x)) := by
    filter_upwards [hslice] with t ht
    exact (hSob (fun x => u (t, x)) ht).2
  simp only [mixedLpNorm, Measure.restrict_univ]
  change eLpNorm F 2 μ ^ 2 ≤ _
  rw [hpow]
  calc
    (∫⁻ t, F t ^ 2 ∂μ) ≤
        ∫⁻ t, ENNReal.ofReal C *
          fractionalEnergy s Set.univ Set.univ (fun x => u (t, x)) ∂μ :=
      lintegral_mono_ae hpoint
    _ = ENNReal.ofReal C *
        (∫⁻ t, fractionalEnergy s Set.univ Set.univ
          (fun x => u (t, x)) ∂μ) := by
      rw [lintegral_const_mul _ (measurable_global_energy_sections s u hu)]

/-- The sharp spatial Sobolev bound integrated over time. The constant is
chosen before the interval and data. Its energy is the whole-space energy
of each concrete spatial section. -/
theorem parabolic_critical_mixed_sq {d : ℕ} (s : ℝ)
    (hs : 0 < s ∧ s < 1) (hd : 2 * s < (d : ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (I : Set ℝ) (u : SpaceTime d → ℝ),
      Measurable u → mixedLpNorm 2 2 I Set.univ u < ∞ →
      (∫⁻ t in I, fractionalEnergy s Set.univ Set.univ
          (fun x => u (t, x))) < ∞ →
      (mixedLpNorm 2
        (ENNReal.ofReal (2 * (d : ℝ) / ((d : ℝ) - 2 * s)))
        I Set.univ u) ^ 2 ≤
        ENNReal.ofReal C *
          (∫⁻ t in I, fractionalEnergy s Set.univ Set.univ
            (fun x => u (t, x))) := by
  obtain ⟨C, hC, hSob⟩ := fractionalSobolev s hs hd
  refine ⟨C, hC, ?_⟩
  intro I u hu hL2 hE
  let p := ENNReal.ofReal (2 * (d : ℝ) / ((d : ℝ) - 2 * s))
  let μ := (volume : Measure ℝ).restrict I
  let F := fun t : ℝ => eLpNorm (fun x => u (t, x)) p
    (volume : Measure (Space d))
  have hm : Measurable F := by
    simpa only [F, p, Measure.restrict_univ] using
      measurable_spatial_eLpNorm p Set.univ u hu
  have hF : AEStronglyMeasurable F μ :=
    hm.aestronglyMeasurable.mono_measure Measure.restrict_le_self
  have hpow := eLpNorm_nnreal_pow_eq_lintegral (p := (2 : ℝ≥0))
    (by norm_num) hF
  norm_num at hpow
  have hslice := ae_memHs_of_integrated_energy s I u hu hL2 hE
  have hpoint : ∀ᵐ t ∂μ,
      F t ^ 2 ≤ ENNReal.ofReal C *
        fractionalEnergy s Set.univ Set.univ (fun x => u (t, x)) := by
    filter_upwards [hslice] with t ht
    exact (hSob (fun x => u (t, x)) ht).2
  simp only [mixedLpNorm, Measure.restrict_univ]
  change eLpNorm F 2 μ ^ 2 ≤ _
  rw [hpow]
  calc
    (∫⁻ t, F t ^ 2 ∂μ) ≤
        ∫⁻ t, ENNReal.ofReal C *
          fractionalEnergy s Set.univ Set.univ (fun x => u (t, x)) ∂μ :=
      lintegral_mono_ae hpoint
    _ = ENNReal.ofReal C *
        (∫⁻ t, fractionalEnergy s Set.univ Set.univ
          (fun x => u (t, x)) ∂μ) := by
      rw [lintegral_const_mul _ (measurable_global_energy_sections s u hu)]

/-- The integrated sharp Sobolev estimate also supplies the finite mixed
norm needed as an input to mixed-norm interpolation. -/
theorem parabolic_critical_mixed_finite {d : ℕ} (s : ℝ)
    (hs : 0 < s ∧ s < 1) (hd : 2 * s < (d : ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (I : Set ℝ) (u : SpaceTime d → ℝ),
      Measurable u → mixedLpNorm 2 2 I Set.univ u < ∞ →
      (∫⁻ t in I, fractionalEnergy s Set.univ Set.univ
          (fun x => u (t, x))) < ∞ →
      mixedLpNorm 2
        (ENNReal.ofReal (2 * (d : ℝ) / ((d : ℝ) - 2 * s))) I Set.univ u < ∞ ∧
      (mixedLpNorm 2
        (ENNReal.ofReal (2 * (d : ℝ) / ((d : ℝ) - 2 * s))) I Set.univ u) ^ 2 ≤
        ENNReal.ofReal C *
          (∫⁻ t in I, fractionalEnergy s Set.univ Set.univ
            (fun x => u (t, x))) := by
  obtain ⟨C, hC, hSob⟩ := parabolic_critical_mixed_sq s hs hd
  refine ⟨C, hC, ?_⟩
  intro I u hu hL2 hE
  have hBound := hSob I u hu hL2 hE
  have hSq : (mixedLpNorm 2
      (ENNReal.ofReal (2 * (d : ℝ) / ((d : ℝ) - 2 * s))) I Set.univ u) ^ 2 < ∞ :=
    hBound.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hE)
  exact ⟨(ENNReal.pow_lt_top_iff.mp hSq).resolve_right (by norm_num), hBound⟩

/-- Interpolation between the temporal essential supremum of the spatial L²
norm and the integrated whole-space Sobolev energy. Reciprocal identities
include both endpoints; no positivity of either data norm is required. -/
theorem parabolic_energy_interpolation {d : ℕ} (s : ℝ)
    (hs : 0 < s ∧ s < 1) (hd : 2 * s < (d : ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (θ : ℝ) (q r : ℝ≥0∞),
      0 ≤ θ → θ ≤ 1 → 1 ≤ q → 1 ≤ r →
      q⁻¹ = ENNReal.ofReal θ / 2 →
      r⁻¹ = ENNReal.ofReal (1 - θ) / 2 + ENNReal.ofReal θ /
        ENNReal.ofReal (2 * (d : ℝ) / ((d : ℝ) - 2 * s)) →
      ∀ (I : Set ℝ) (u : SpaceTime d → ℝ),
      Measurable u → mixedLpNorm ∞ 2 I Set.univ u < ∞ →
      (∫⁻ t in I, fractionalEnergy s Set.univ Set.univ
        (fun x => u (t, x))) < ∞ →
      mixedLpNorm q r I Set.univ u ≤
        mixedLpNorm ∞ 2 I Set.univ u ^ (1 - θ) *
          (ENNReal.ofReal C * (∫⁻ t in I,
            fractionalEnergy s Set.univ Set.univ (fun x => u (t, x)))) ^ (θ / 2) := by
  obtain ⟨C, hC, hSob⟩ := parabolic_critical_mixed_sq_of_energy_slices s hs hd
  refine ⟨C, hC, ?_⟩
  intro θ q r hθ hθ1 hq hr hqt hrt I u hu hA hE
  let p := ENNReal.ofReal (2 * (d : ℝ) / ((d : ℝ) - 2 * s))
  have hp0 : 0 < 2 * (d : ℝ) / ((d : ℝ) - 2 * s) :=
    div_pos (by linarith [hs.1]) (by linarith)
  have hp : 1 ≤ p := by
    apply ENNReal.one_le_ofReal.mpr
    apply (le_div_iff₀ (by linarith : 0 < (d : ℝ) - 2 * s)).mpr
    linarith [hs.1]
  have hL2ae : ∀ᵐ t ∂(volume : Measure ℝ).restrict I,
      eLpNorm (fun x => u (t, x)) 2 (volume : Measure (Space d)) < ∞ := by
    apply ae_lt_top_of_ennreal_eLpNorm_lt_top _ ∞ (by simp)
    simpa only [mixedLpNorm, Measure.restrict_univ] using hA
  have hEae := ae_lt_top (measurable_global_energy_sections s u hu) hE.ne
  have hslices : ∀ᵐ t ∂(volume : Measure ℝ).restrict I,
      MemHs s (fun x => u (t, x)) := by
    filter_upwards [hL2ae, hEae] with t ht he
    exact ⟨(memLp_iff_eLpNorm_of_ne_zero (by norm_num)).2 ht, he⟩
  have hSq := hSob I u hu hslices
  have hN : mixedLpNorm 2 p I Set.univ u < ∞ := by
    have h := hSq.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hE)
    exact (ENNReal.pow_lt_top_iff.mp h).resolve_right (by norm_num)
  have hpower : mixedLpNorm 2 p I Set.univ u ^ θ ≤
      (ENNReal.ofReal C * (∫⁻ t in I,
        fractionalEnergy s Set.univ Set.univ (fun x => u (t, x)))) ^ (θ / 2) := by
    have h := ENNReal.rpow_le_rpow hSq (show 0 ≤ θ / 2 by positivity)
    simpa only [← ENNReal.rpow_two, ← ENNReal.rpow_mul,
      show (2 : ℝ) * (θ / 2) = θ by ring] using h
  rcases eq_or_lt_of_le hθ with hzero | hpos
  · have hθzero : θ = 0 := hzero.symm
    have hqeq : q = ∞ := by simpa [hθzero] using hqt
    have hreq : r = 2 := by
      apply inv_injective
      simpa [hθzero, one_div] using hrt
    simp [hθzero, hqeq, hreq]
  rcases eq_or_lt_of_le hθ1 with hone | hlt
  · have hqeq : q = 2 := by
      apply inv_injective
      simpa [hone, one_div] using hqt
    have hreq : r = p := by
      apply inv_injective
      simpa [hone, one_div, p] using hrt
    simpa [hone, hqeq, hreq] using hpower
  have hapos : 0 < 1 - θ := by linarith
  have htrq : ENNReal.HolderTriple (∞ / ENNReal.ofReal (1 - θ))
      (2 / ENNReal.ofReal (1 - (1 - θ))) q := by
    rw [ENNReal.holderTriple_iff,
      ENNReal.inv_div (Or.inl ENNReal.ofReal_ne_top)
        (Or.inl (ENNReal.ofReal_ne_zero_iff.mpr hapos)),
      ENNReal.inv_div (Or.inl ENNReal.ofReal_ne_top) (Or.inr (by norm_num))]
    simpa [show 1 - (1 - θ) = θ by ring] using hqt.symm
  have htrr : ENNReal.HolderTriple (2 / ENNReal.ofReal (1 - θ))
      (p / ENNReal.ofReal (1 - (1 - θ))) r := by
    rw [ENNReal.holderTriple_iff,
      ENNReal.inv_div (Or.inl ENNReal.ofReal_ne_top) (Or.inr (by norm_num)),
      ENNReal.inv_div (Or.inl ENNReal.ofReal_ne_top)
        (Or.inr (ENNReal.ofReal_ne_zero_iff.mpr hp0))]
    simpa [show 1 - (1 - θ) = θ by ring, p] using hrt.symm
  have h := mixedLpNorm_interpolation ∞ 2 q 2 p r (1 - θ) hapos
    (by linarith) (by simp) (by norm_num) hq (by norm_num) hp hr
    I Set.univ u hu hA hN
  simp only [show 1 - (1 - θ) = θ by ring] at h
  exact h.trans (mul_le_mul' le_rfl hpower)

/-- The geometric parabolic line supplies the reciprocal identities used by
mixed interpolation, including the infinite temporal endpoint. -/
theorem parabolic_interpolation_reciprocals {d : ℕ} {s : ℝ}
    (hs : 0 < s) (hd : 2 * s < (d : ℝ)) (q r : ℝ≥0∞)
    (hq : 2 ≤ q) (hr : 2 ≤ r)
    (hline : (d : ℝ) * invExponent r + 2 * s * invExponent q = (d : ℝ) / 2) :
    let θ := 2 * invExponent q
    0 ≤ θ ∧ θ ≤ 1 ∧ q⁻¹ = ENNReal.ofReal θ / 2 ∧
      r⁻¹ = ENNReal.ofReal (1 - θ) / 2 + ENNReal.ofReal θ /
        ENNReal.ofReal (2 * (d : ℝ) / ((d : ℝ) - 2 * s)) := by
  have hq0 : q ≠ 0 := ne_of_gt (lt_of_lt_of_le (by norm_num) hq)
  have hr0 : r ≠ 0 := ne_of_gt (lt_of_lt_of_le (by norm_num) hr)
  have hqi : q⁻¹ ≠ ∞ := ENNReal.inv_ne_top.mpr hq0
  have hri : r⁻¹ ≠ ∞ := ENNReal.inv_ne_top.mpr hr0
  have hhalf : invExponent q ≤ 1 / 2 := by
    have h := ENNReal.toReal_mono (by norm_num : (2 : ℝ≥0∞)⁻¹ ≠ ∞)
      (ENNReal.inv_le_inv.mpr hq)
    simpa [invExponent] using h
  have hn : 0 ≤ invExponent q := ENNReal.toReal_nonneg
  have ht : 2 * invExponent q ≤ 1 := by linarith
  have hp0 : 0 < 2 * (d : ℝ) / ((d : ℝ) - 2 * s) :=
    div_pos (by linarith) (by linarith)
  refine ⟨by positivity, ht, ?_, ?_⟩
  · apply (ENNReal.toReal_eq_toReal_iff' hqi (by finiteness)).mp
    simp [ENNReal.toReal_div, invExponent]
  · have hfin : ENNReal.ofReal (1 - 2 * invExponent q) / 2 +
        ENNReal.ofReal (2 * invExponent q) /
          ENNReal.ofReal (2 * (d : ℝ) / ((d : ℝ) - 2 * s)) ≠ ∞ := by
      apply ENNReal.add_ne_top.mpr
      constructor
      · finiteness
      · exact ENNReal.div_ne_top ENNReal.ofReal_ne_top
          (ENNReal.ofReal_ne_zero_iff.mpr hp0)
    apply (ENNReal.toReal_eq_toReal_iff' hri hfin).mp
    rw [ENNReal.toReal_add (by finiteness)
      (ENNReal.div_ne_top ENNReal.ofReal_ne_top (ENNReal.ofReal_ne_zero_iff.mpr hp0))]
    simp only [ENNReal.toReal_div, ENNReal.toReal_ofNat,
      ENNReal.toReal_ofReal (show 0 ≤ 1 - 2 * invExponent q by linarith),
      ENNReal.toReal_ofReal (show 0 ≤ 2 * invExponent q by positivity),
      ENNReal.toReal_ofReal hp0.le]
    change invExponent r = _
    have hd0 : (d : ℝ) ≠ 0 := ne_of_gt (by linarith)
    field_simp
    nlinarith [hline]

/-- The parabolic mixed norm is finite and satisfies the multiplicative energy
bound on the entire interpolation line. The coefficient is fixed before all
exponents, intervals, and data. -/
theorem parabolic_mixed_energy_bound {d : ℕ} (s : ℝ)
    (hs : 0 < s ∧ s < 1) (hd : 2 * s < (d : ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q r : ℝ≥0∞), 2 ≤ q → 2 ≤ r →
      (d : ℝ) * invExponent r + 2 * s * invExponent q = (d : ℝ) / 2 →
      ∀ (I : Set ℝ) (u : SpaceTime d → ℝ),
      Measurable u → mixedLpNorm ∞ 2 I Set.univ u < ∞ →
      (∫⁻ t in I, fractionalEnergy s Set.univ Set.univ
        (fun x => u (t, x))) < ∞ →
      mixedLpNorm q r I Set.univ u < ∞ ∧
      mixedLpNorm q r I Set.univ u ≤
        mixedLpNorm ∞ 2 I Set.univ u ^ (1 - 2 * invExponent q) *
          (ENNReal.ofReal C * (∫⁻ t in I,
            fractionalEnergy s Set.univ Set.univ (fun x => u (t, x)))) ^ invExponent q := by
  obtain ⟨C, hC, h⟩ := parabolic_energy_interpolation s hs hd
  refine ⟨C, hC, ?_⟩
  intro q r hq hr hline I u hu hA hE
  obtain ⟨hθ, hθ1, hqt, hrt⟩ :=
    parabolic_interpolation_reciprocals hs.1 hd q r hq hr hline
  have hbound := h (2 * invExponent q) q r hθ hθ1
    (le_trans (by norm_num) hq) (le_trans (by norm_num) hr) hqt hrt I u hu hA hE
  rw [show 2 * invExponent q / 2 = invExponent q by ring] at hbound
  refine ⟨hbound.trans_lt ?_, hbound⟩
  exact ENNReal.mul_lt_top
    (ENNReal.rpow_lt_top_of_nonneg (by linarith) hA.ne)
    (ENNReal.rpow_lt_top_of_nonneg ENNReal.toReal_nonneg
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hE).ne)

/-- Real form of parabolic interpolation, with one positive coefficient
uniform over the whole exponent line. Here the energy norm is the square
root of the integrated whole-space energy, including when it vanishes. -/
theorem parabolic_mixed_energy_real {d : ℕ} (s : ℝ)
    (hs : 0 < s ∧ s < 1) (hd : 2 * s < (d : ℝ)) :
    ∃ K : ℝ, 0 < K ∧ ∀ (q r : ℝ≥0∞), 2 ≤ q → 2 ≤ r →
      (d : ℝ) * invExponent r + 2 * s * invExponent q = (d : ℝ) / 2 →
      ∀ (I : Set ℝ) (u : SpaceTime d → ℝ),
      Measurable u → mixedLpNorm ∞ 2 I Set.univ u < ∞ →
      (∫⁻ t in I, fractionalEnergy s Set.univ Set.univ
        (fun x => u (t, x))) < ∞ →
      mixedLpNorm q r I Set.univ u < ∞ ∧
      (mixedLpNorm q r I Set.univ u).toReal ≤
        K * (mixedLpNorm ∞ 2 I Set.univ u).toReal ^ (1 - 2 * invExponent q) *
          ((∫⁻ t in I, fractionalEnergy s Set.univ Set.univ
            (fun x => u (t, x))).toReal ^ (1 / 2 : ℝ)) ^ (2 * invExponent q) := by
  obtain ⟨C, hC, h⟩ := parabolic_mixed_energy_bound s hs hd
  refine ⟨1 + C, by linarith, ?_⟩
  intro q r hq hr hline I u hu hA hE
  obtain ⟨hfinite, hbound⟩ := h q r hq hr hline I u hu hA hE
  obtain ⟨hθ, hθ1, _, _⟩ := parabolic_interpolation_reciprocals hs.1 hd q r hq hr hline
  have hn : 0 ≤ invExponent q := ENNReal.toReal_nonneg
  have hfin : mixedLpNorm ∞ 2 I Set.univ u ^ (1 - 2 * invExponent q) *
      (ENNReal.ofReal C * (∫⁻ t in I,
        fractionalEnergy s Set.univ Set.univ (fun x => u (t, x)))) ^ invExponent q ≠ ∞ :=
    (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by linarith) hA.ne)
      (ENNReal.rpow_lt_top_of_nonneg hn (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hE).ne)).ne
  have hreal := ENNReal.toReal_mono hfin hbound
  simp only [ENNReal.toReal_mul, ← ENNReal.toReal_rpow,
    ENNReal.toReal_ofReal hC.le] at hreal
  have hc : C ^ invExponent q ≤ 1 + C := by
    calc
      C ^ invExponent q ≤ (1 + C) ^ invExponent q :=
        Real.rpow_le_rpow hC.le (by linarith) hn
      _ ≤ 1 + C := Real.rpow_le_self_of_one_le (by linarith) (by linarith)
  rw [Real.mul_rpow hC.le ENNReal.toReal_nonneg] at hreal
  refine ⟨hfinite, hreal.trans ?_⟩
  rw [← Real.rpow_mul ENNReal.toReal_nonneg,
    show (1 / 2 : ℝ) * (2 * invExponent q) = invExponent q by ring]
  calc
    (mixedLpNorm ∞ 2 I Set.univ u).toReal ^ (1 - 2 * invExponent q) *
        (C ^ invExponent q * (∫⁻ t in I,
          fractionalEnergy s Set.univ Set.univ (fun x => u (t, x))).toReal ^ invExponent q) ≤
        (mixedLpNorm ∞ 2 I Set.univ u).toReal ^ (1 - 2 * invExponent q) *
        ((1 + C) * (∫⁻ t in I,
          fractionalEnergy s Set.univ Set.univ (fun x => u (t, x))).toReal ^ invExponent q) := by
      gcongr
    _ = _ := by ring

/-- A single coefficient bounds all parabolic interpolation exponents by
the sum of the supremum L² norm and the square root of integrated energy. -/
theorem parabolic_mixed_energy_add {d : ℕ} (s : ℝ)
    (hs : 0 < s ∧ s < 1) (hd : 2 * s < (d : ℝ)) :
    ∃ K : ℝ, 0 < K ∧ ∀ (q r : ℝ≥0∞), 2 ≤ q → 2 ≤ r →
      (d : ℝ) * invExponent r + 2 * s * invExponent q = (d : ℝ) / 2 →
      ∀ (I : Set ℝ) (u : SpaceTime d → ℝ),
      Measurable u → mixedLpNorm ∞ 2 I Set.univ u < ∞ →
      (∫⁻ t in I, fractionalEnergy s Set.univ Set.univ
        (fun x => u (t, x))) < ∞ →
      mixedLpNorm q r I Set.univ u < ∞ ∧
      mixedLpNorm q r I Set.univ u ≤ ENNReal.ofReal K *
        (mixedLpNorm ∞ 2 I Set.univ u + (∫⁻ t in I,
          fractionalEnergy s Set.univ Set.univ (fun x => u (t, x))) ^ (1 / 2 : ℝ)) := by
  obtain ⟨C, hC, h⟩ := parabolic_mixed_energy_bound s hs hd
  refine ⟨1 + C ^ (1 / 2 : ℝ), by positivity, ?_⟩
  intro q r hq hr hline I u hu hA hE
  obtain ⟨hfinite, hbound⟩ := h q r hq hr hline I u hu hA hE
  refine ⟨hfinite, ?_⟩
  let A := mixedLpNorm ∞ 2 I Set.univ u
  let E := ∫⁻ t in I, fractionalEnergy s Set.univ Set.univ (fun x => u (t, x))
  let b := (ENNReal.ofReal C * E) ^ (1 / 2 : ℝ)
  let θ := 2 * invExponent q
  obtain ⟨hθ, hθ1, _, _⟩ := parabolic_interpolation_reciprocals hs.1 hd q r hq hr hline
  have ha : 0 ≤ 1 - θ := by dsimp [θ]; linarith
  have hb : (ENNReal.ofReal C * E) ^ invExponent q = b ^ θ := by
    dsimp [b, θ]
    rw [← ENNReal.rpow_mul]
    congr 1
    ring
  change mixedLpNorm q r I Set.univ u ≤ A ^ (1 - θ) *
    (ENNReal.ofReal C * E) ^ invExponent q at hbound
  rw [hb] at hbound
  have hgeom : A ^ (1 - θ) * b ^ θ ≤ A + b := by
    calc
      A ^ (1 - θ) * b ^ θ ≤ (A + b) ^ (1 - θ) * (A + b) ^ θ :=
        mul_le_mul' (ENNReal.rpow_le_rpow le_self_add ha)
          (ENNReal.rpow_le_rpow le_add_self hθ)
      _ = A + b := by
        rw [← ENNReal.rpow_add_of_nonneg _ _ ha hθ]
        rw [show 1 - θ + θ = 1 by ring, ENNReal.rpow_one]
  have hbeq : b = ENNReal.ofReal (C ^ (1 / 2 : ℝ)) * E ^ (1 / 2 : ℝ) := by
    dsimp [b]
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
      ENNReal.ofReal_rpow_of_nonneg hC.le (by norm_num)]
  have hK : ENNReal.ofReal (1 + C ^ (1 / 2 : ℝ)) =
      1 + ENNReal.ofReal (C ^ (1 / 2 : ℝ)) := by
    rw [ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one]
  calc
    mixedLpNorm q r I Set.univ u ≤ A + b := hbound.trans hgeom
    _ ≤ ENNReal.ofReal (1 + C ^ (1 / 2 : ℝ)) * (A + E ^ (1 / 2 : ℝ)) := by
      rw [hbeq, hK, mul_add]
      apply add_le_add
      · calc
          A = 1 * A := (one_mul _).symm
          _ ≤ (1 + ENNReal.ofReal (C ^ (1 / 2 : ℝ))) * A := mul_le_mul' le_self_add le_rfl
      · exact mul_le_mul' le_add_self le_rfl

/-- Finite-cylinder embedding of the parabolic energy estimate. Both
measure factors are retained, including zero-measure domains. -/
theorem parabolic_energy_finite_measure {d : ℕ} (s : ℝ)
    (hs : 0 < s ∧ s < 1) (hd : 2 * s < (d : ℝ)) :
    ∃ K : ℝ, 0 < K ∧ ∀ (q r Q P : ℝ≥0∞),
      1 ≤ q → 1 ≤ r → q ≤ Q → r ≤ P → 2 ≤ Q → 2 ≤ P →
      (d : ℝ) * invExponent P + 2 * s * invExponent Q = (d : ℝ) / 2 →
      ∀ (I : Set ℝ) (D : Set (Space d)) (u : SpaceTime d → ℝ),
      volume I < ∞ → volume D < ∞ → Measurable u →
      mixedLpNorm ∞ 2 I Set.univ u < ∞ →
      (∫⁻ t in I, fractionalEnergy s Set.univ Set.univ
        (fun x => u (t, x))) < ∞ →
      mixedLpNorm q r I D u < ∞ ∧
      mixedLpNorm q r I D u ≤
        ENNReal.ofReal K * volume D ^ (invExponent r - invExponent P) *
          volume I ^ (invExponent q - invExponent Q) *
          (mixedLpNorm ∞ 2 I Set.univ u + (∫⁻ t in I,
            fractionalEnergy s Set.univ Set.univ (fun x => u (t, x))) ^ (1 / 2 : ℝ)) := by
  obtain ⟨K, hK, h⟩ := parabolic_mixed_energy_add s hs hd
  refine ⟨K, hK, ?_⟩
  intro q r Q P hq hr hqQ hrP hQ hP hline I D u hI hD hu hA hE
  obtain ⟨hfinite, hbound⟩ := h Q P hQ hP hline I u hu hA hE
  have ht := mixedLpNorm_time_embedding q Q r hq hqQ I hI D u hu
  have hx := mixedLpNorm_space_embedding Q r P (le_trans (by norm_num) hQ)
    hr hrP I D hD u hu
  have hm := mixedLpNorm_mono_space Q P I (Set.subset_univ D) u hu
  have hqt : 0 ≤ invExponent q - invExponent Q := by
    apply sub_nonneg.mpr
    exact ENNReal.toReal_mono (ENNReal.inv_ne_top.mpr
      (ne_of_gt (zero_lt_one.trans_le hq))) (ENNReal.inv_le_inv.mpr hqQ)
  have hrt : 0 ≤ invExponent r - invExponent P := by
    apply sub_nonneg.mpr
    exact ENNReal.toReal_mono (ENNReal.inv_ne_top.mpr
      (ne_of_gt (zero_lt_one.trans_le hr))) (ENNReal.inv_le_inv.mpr hrP)
  simp only [invExponent, ENNReal.toReal_inv, one_div] at ht hx hqt hrt ⊢
  have hfinal := ht.trans (mul_le_mul' (hx.trans
    (mul_le_mul' le_rfl (hm.trans hbound))) le_rfl)
  have heq : volume D ^ (r.toReal⁻¹ - P.toReal⁻¹) *
      (ENNReal.ofReal K * (mixedLpNorm ∞ 2 I Set.univ u +
        (∫⁻ t in I, fractionalEnergy s Set.univ Set.univ
          (fun x => u (t, x))) ^ (1 / 2 : ℝ))) *
      volume I ^ (q.toReal⁻¹ - Q.toReal⁻¹) =
      ENNReal.ofReal K * volume D ^ (r.toReal⁻¹ - P.toReal⁻¹) *
        volume I ^ (q.toReal⁻¹ - Q.toReal⁻¹) *
        (mixedLpNorm ∞ 2 I Set.univ u + (∫⁻ t in I,
          fractionalEnergy s Set.univ Set.univ (fun x => u (t, x))) ^ (1 / 2 : ℝ)) := by
    ring
  rw [heq] at hfinal
  simp only [one_div] at hfinal
  refine ⟨hfinal.trans_lt ?_, hfinal⟩
  apply ENNReal.mul_lt_top
  · apply ENNReal.mul_lt_top
    · exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (ENNReal.rpow_lt_top_of_nonneg hrt hD.ne)
    · exact ENNReal.rpow_lt_top_of_nonneg hqt hI.ne
  · exact ENNReal.add_lt_top.mpr ⟨hA,
      ENNReal.rpow_lt_top_of_nonneg (by norm_num) hE.ne⟩

/-- The reciprocal time exponent on the parabolic interpolation line.
The input `α` is the reciprocal forcing time exponent. -/
def parabolicTheta (α : ℝ) : ℝ := min 1 (2 * (1 - α))

/-- The reciprocal spatial exponent corresponding to `parabolicTheta`. -/
def parabolicSpatialReciprocal (d : ℕ) (s α : ℝ) : ℝ :=
  ((d : ℝ) - 2 * s * parabolicTheta α) / (2 * (d : ℝ))

/-- A forcing pair strictly below the scaling threshold admits interpolation
exponents dominating both conjugate exponents. All inequalities are written
in reciprocals, so the endpoint `q = ∞` or `r = ∞` needs no division by zero. -/
theorem parabolic_forcing_exponent_choice {d : ℕ} {s α β : ℝ}
    (hs : 0 < s) (hd : 2 * s < (d : ℝ))
    (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hforcing : 2 * s * α + (d : ℝ) * β < 2 * s) :
    0 < parabolicTheta α ∧ parabolicTheta α ≤ 1 ∧
    0 < parabolicSpatialReciprocal d s α ∧
    parabolicSpatialReciprocal d s α ≤ 1 / 2 ∧
    ((d : ℝ) - 2 * s) / (2 * (d : ℝ)) ≤
      parabolicSpatialReciprocal d s α ∧
    parabolicTheta α / 2 ≤ 1 - α ∧
    parabolicSpatialReciprocal d s α ≤ 1 - β ∧
    (d : ℝ) * (1 - β - parabolicSpatialReciprocal d s α) +
        2 * s * (1 - α - parabolicTheta α / 2) =
      (d : ℝ) / 2 + 2 * s - (d : ℝ) * β - 2 * s * α := by
  have hd0 : (0 : ℝ) < d := by linarith
  have hα1 : α < 1 := by nlinarith [mul_nonneg hd0.le hβ]
  have hθ0 : 0 < parabolicTheta α := by
    simp only [parabolicTheta, lt_min_iff]
    constructor <;> nlinarith
  have hθ1 : parabolicTheta α ≤ 1 := min_le_left _ _
  have hθbound : parabolicTheta α ≤ 2 * (1 - α) := min_le_right _ _
  have hρ0 : 0 < parabolicSpatialReciprocal d s α := by
    unfold parabolicSpatialReciprocal
    apply div_pos _ (by positivity)
    nlinarith [mul_nonneg hs.le (sub_nonneg.mpr hθ1)]
  have hρhalf : parabolicSpatialReciprocal d s α ≤ 1 / 2 := by
    unfold parabolicSpatialReciprocal
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith [mul_nonneg hs.le hθ0.le]
  have hρcritical : ((d : ℝ) - 2 * s) / (2 * (d : ℝ)) ≤
      parabolicSpatialReciprocal d s α := by
    unfold parabolicSpatialReciprocal
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith [mul_nonneg hs.le (sub_nonneg.mpr hθ1)]
  have hθconj : parabolicTheta α / 2 ≤ 1 - α := by linarith
  have hρconj : parabolicSpatialReciprocal d s α ≤ 1 - β := by
    unfold parabolicSpatialReciprocal parabolicTheta
    rcases le_total 1 (2 * (1 - α)) with h | h
    · rw [min_eq_left h]
      apply (div_le_iff₀ (by positivity)).mpr
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ d) hβ,
        mul_nonneg (by linarith : (0 : ℝ) ≤ s) hα]
    · rw [min_eq_right h]
      apply (div_le_iff₀ (by positivity)).mpr
      nlinarith
  refine ⟨hθ0, hθ1, hρ0, hρhalf, hρcritical, hθconj, hρconj, ?_⟩
  unfold parabolicSpatialReciprocal
  field_simp
  ring

/-- Finite interpolation exponents selected from the strict forcing condition.
Their lower bounds include the forcing conjugates, and their upper spatial
bound is the sharp fractional Sobolev exponent. -/
theorem parabolic_forcing_exponent_values {d : ℕ} {s α β : ℝ}
    (hs : 0 < s) (hd : 2 * s < (d : ℝ))
    (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hforcing : 2 * s * α + (d : ℝ) * β < 2 * s) :
    ∃ Q P : ℝ, 2 ≤ Q ∧ 1 / (1 - α) ≤ Q ∧
      2 ≤ P ∧ 1 / (1 - β) ≤ P ∧
      P ≤ 2 * (d : ℝ) / ((d : ℝ) - 2 * s) ∧
      (d : ℝ) / P + 2 * s / Q = (d : ℝ) / 2 ∧
      (d : ℝ) * (1 - β - 1 / P) +
        2 * s * (1 - α - 1 / Q) =
        (d : ℝ) / 2 + 2 * s - (d : ℝ) * β - 2 * s * α := by
  let θ := parabolicTheta α
  let ρ := parabolicSpatialReciprocal d s α
  obtain ⟨hθ0, hθ1, hρ0, hρhalf, hρcritical, hθconj, hρconj, hscale⟩ :=
    parabolic_forcing_exponent_choice hs hd hα hβ hforcing
  have hd0 : (0 : ℝ) < d := by linarith
  have hα1 : α < 1 := by nlinarith [mul_nonneg hd0.le hβ]
  have hβ1 : β < 1 := by nlinarith [mul_nonneg hs.le hα]
  have hθbound : θ ≤ 2 * (1 - α) := by
    simpa only [θ, parabolicTheta] using min_le_right (1 : ℝ) (2 * (1 - α))
  refine ⟨2 / θ, 1 / ρ, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (le_div_iff₀ hθ0).mpr (by nlinarith)
  · exact (div_le_div_iff₀ (by linarith : 0 < 1 - α) hθ0).mpr
      (by nlinarith)
  · exact (le_div_iff₀ hρ0).mpr (by nlinarith)
  · exact (div_le_div_iff₀ (by linarith : 0 < 1 - β) hρ0).mpr
      (by nlinarith)
  · apply (div_le_div_iff₀ hρ0 (by linarith : 0 < (d : ℝ) - 2 * s)).mpr
    have h := (div_le_iff₀ (by positivity : 0 < 2 * (d : ℝ))).mp hρcritical
    nlinarith
  · have hQ : 1 / (2 / θ) = θ / 2 := by field_simp
    have hP : 1 / (1 / ρ) = ρ := by field_simp
    rw [div_eq_mul_inv (d : ℝ) (1 / ρ), div_eq_mul_inv (2 * s) (2 / θ)]
    rw [show (1 / ρ)⁻¹ = ρ by field_simp,
      show (2 / θ)⁻¹ = θ / 2 by field_simp]
    dsimp [ρ, parabolicSpatialReciprocal]
    field_simp
    ring
  · have hQ : 1 / (2 / θ) = θ / 2 := by field_simp
    have hP : 1 / (1 / ρ) = ρ := by field_simp
    rw [hQ, hP]
    exact hscale

/-- Under the strict forcing condition, the actual Hölder conjugates are
below a pair on the parabolic line. Infinite forcing exponents are allowed. -/
theorem parabolic_forcing_conjugate_exponents {d : ℕ} {s : ℝ}
    (hs : 0 < s) (hd : 2 * s < (d : ℝ))
    (q q' r r' : ℝ≥0∞) [ENNReal.HolderConjugate q q']
    [ENNReal.HolderConjugate r r']
    (hforcing : 2 * s * invExponent q + (d : ℝ) * invExponent r < 2 * s) :
    ∃ Q P : ℝ≥0∞, 2 ≤ Q ∧ q' ≤ Q ∧ 2 ≤ P ∧ r' ≤ P ∧
      P ≤ ENNReal.ofReal (2 * (d : ℝ) / ((d : ℝ) - 2 * s)) ∧ Q < ∞ ∧
      (d : ℝ) * invExponent P + 2 * s * invExponent Q = (d : ℝ) / 2 ∧
      (d : ℝ) * (invExponent r' - invExponent P) +
        2 * s * (invExponent q' - invExponent Q) =
        (d : ℝ) / 2 + 2 * s - (d : ℝ) * invExponent r - 2 * s * invExponent q := by
  have hconj (a b : ℝ≥0∞) [ENNReal.HolderConjugate a b] :
      invExponent b = 1 - invExponent a := by
    have ha : a ≠ 0 := ne_of_gt (zero_lt_one.trans_le (ENNReal.HolderConjugate.one_le a b))
    have hb : b ≠ 0 := ne_of_gt (zero_lt_one.trans_le (ENNReal.HolderConjugate.one_le b a))
    have h := congrArg ENNReal.toReal (ENNReal.HolderTriple.inv_add_inv_eq_inv a b 1)
    rw [ENNReal.toReal_add (ENNReal.inv_ne_top.mpr ha) (ENNReal.inv_ne_top.mpr hb)] at h
    simp only [inv_one, ENNReal.toReal_one] at h
    dsimp [invExponent]
    linarith
  have hq' := hconj q q'
  have hr' := hconj r r'
  have hα : 0 ≤ invExponent q := ENNReal.toReal_nonneg
  have hβ : 0 ≤ invExponent r := ENNReal.toReal_nonneg
  have hd0 : (0 : ℝ) < d := by linarith
  have hα1 : invExponent q < 1 := by nlinarith [mul_nonneg hd0.le hβ]
  have hβ1 : invExponent r < 1 := by nlinarith [mul_nonneg hs.le hα]
  obtain ⟨Q, P, hQ, hqQ, hP, hrP, hPc, hline, hscale⟩ :=
    parabolic_forcing_exponent_values hs hd hα hβ hforcing
  have hQ0 : 0 < Q := by linarith
  have hP0 : 0 < P := by linarith
  have hval (a : ℝ≥0∞) (α : ℝ) (ha : invExponent a = 1 - α) (hα : α < 1) :
      a = ENNReal.ofReal (1 / (1 - α)) := by
    apply inv_injective
    rw [← ENNReal.ofReal_inv_of_pos (by positivity : 0 < 1 / (1 - α))]
    simp only [one_div, inv_inv]
    have hai : a⁻¹ ≠ ∞ := by
      apply ENNReal.inv_ne_top.mpr
      intro hz
      simp [hz, invExponent] at ha
      linarith
    apply (ENNReal.toReal_eq_toReal_iff' hai ENNReal.ofReal_ne_top).mp
    rw [ENNReal.toReal_ofReal (by linarith)]
    exact ha
  refine ⟨ENNReal.ofReal Q, ENNReal.ofReal P, ?_, ?_, ?_, ?_,
    ENNReal.ofReal_le_ofReal hPc, ENNReal.ofReal_lt_top, ?_, ?_⟩
  · exact_mod_cast ENNReal.ofReal_le_ofReal hQ
  · rw [hval q' (invExponent q) hq' hα1]
    exact ENNReal.ofReal_le_ofReal hqQ
  · exact_mod_cast ENNReal.ofReal_le_ofReal hP
  · rw [hval r' (invExponent r) hr' hβ1]
    exact ENNReal.ofReal_le_ofReal hrP
  · simpa [invExponent, ENNReal.toReal_inv, ENNReal.toReal_ofReal hQ0.le,
      ENNReal.toReal_ofReal hP0.le, div_eq_mul_inv] using hline
  · rw [hq', hr']
    simpa only [invExponent, ENNReal.toReal_inv,
      ENNReal.toReal_ofReal hQ0.le, ENNReal.toReal_ofReal hP0.le, one_div] using hscale

/-- The two finite-measure embedding losses on a radius `R` cylinder
combine into their precise parabolic power. -/
theorem parabolic_cylinder_measure_factor {d : ℕ} (hd : 0 < d)
    (s t₀ : ℝ) (x₀ : Space d) {R : ℝ} (hR : 0 < R)
    (D : Set (Space d)) (hD : D ⊆ Metric.ball x₀ R)
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    volume D ^ a * volume (Set.Ioo (t₀ - R ^ (2 * s)) t₀) ^ b ≤
      ENNReal.ofReal (((volume : Measure (Space d)).real
        (Metric.ball (0 : Space d) 1)) ^ a *
          R ^ ((d : ℝ) * a + 2 * s * b)) := by
  have hV : 0 ≤ (volume : Measure (Space d)).real (Metric.ball (0 : Space d) 1) :=
    ENNReal.toReal_nonneg
  have hball : (volume : Measure (Space d)) (Metric.ball x₀ R) =
      ENNReal.ofReal (R ^ d *
        (volume : Measure (Space d)).real (Metric.ball (0 : Space d) 1)) := by
    rw [← ball_volume_real_eq_radius_pow hd x₀ hR, Measure.real_def,
      ENNReal.ofReal_toReal measure_ball_lt_top.ne]
  have htime : volume (Set.Ioo (t₀ - R ^ (2 * s)) t₀) =
      ENNReal.ofReal (R ^ (2 * s)) := by
    rw [Real.volume_Ioo]
    congr 1
    ring
  calc
    volume D ^ a * volume (Set.Ioo (t₀ - R ^ (2 * s)) t₀) ^ b ≤
        volume (Metric.ball x₀ R) ^ a * volume (Set.Ioo (t₀ - R ^ (2 * s)) t₀) ^ b :=
      mul_le_mul' (ENNReal.rpow_le_rpow (measure_mono hD) ha) le_rfl
    _ = _ := by
      rw [hball, htime, ENNReal.ofReal_rpow_of_nonneg (by positivity) ha,
        ENNReal.ofReal_rpow_of_nonneg (by positivity) hb,
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [Real.mul_rpow (pow_nonneg hR.le _) hV,
        ← Real.rpow_natCast R d, ← Real.rpow_mul hR.le,
        ← Real.rpow_mul hR.le]
      rw [mul_comm (R ^ ((d : ℝ) * a)), mul_assoc, ← Real.rpow_add hR]

/-- The strict forcing condition yields the scaled conjugate mixed-norm
estimate on every radius `R` cylinder. All constants and exponent choices
precede the radius, domain and test function. -/
theorem parabolic_forcing_cylinder_bound {d : ℕ} (s : ℝ)
    (hs : 0 < s ∧ s < 1) (hd : 2 * s < (d : ℝ))
    (q q' r r' : ℝ≥0∞) [ENNReal.HolderConjugate q q']
    [ENNReal.HolderConjugate r r']
    (hforcing : 2 * s * invExponent q + (d : ℝ) * invExponent r < 2 * s) :
    ∃ C : ℝ, 0 < C ∧ ∀ (R : ℝ), 0 < R → ∀ (t₀ : ℝ) (x₀ : Space d)
      (D : Set (Space d)), D ⊆ Metric.ball x₀ R → ∀ (u : SpaceTime d → ℝ),
      let I := Set.Ioo (t₀ - R ^ (2 * s)) t₀
      Measurable u → mixedLpNorm ∞ 2 I Set.univ u < ∞ →
      (∫⁻ t in I, fractionalEnergy s Set.univ Set.univ
        (fun x => u (t, x))) < ∞ →
      mixedLpNorm q' r' I D u < ∞ ∧
      mixedLpNorm q' r' I D u ≤
        ENNReal.ofReal (C * R ^ ((d : ℝ) / 2 + 2 * s -
          (d : ℝ) * invExponent r - 2 * s * invExponent q)) *
          (mixedLpNorm ∞ 2 I Set.univ u + (∫⁻ t in I,
            fractionalEnergy s Set.univ Set.univ (fun x => u (t, x))) ^ (1 / 2 : ℝ)) := by
  obtain ⟨K, hK, hbound⟩ := parabolic_energy_finite_measure s hs hd
  obtain ⟨Q, P, hQ, hqQ, hP, hrP, _hPc, _hQfin, hline, hscale⟩ :=
    parabolic_forcing_conjugate_exponents hs.1 hd q q' r r' hforcing
  let a := invExponent r' - invExponent P
  let b := invExponent q' - invExponent Q
  have hq' : 1 ≤ q' := ENNReal.HolderConjugate.one_le q' q
  have hr' : 1 ≤ r' := ENNReal.HolderConjugate.one_le r' r
  have ha : 0 ≤ a := sub_nonneg.mpr
    (ENNReal.toReal_mono (ENNReal.inv_ne_top.mpr (ne_of_gt (zero_lt_one.trans_le hr')))
      (ENNReal.inv_le_inv.mpr hrP))
  have hb : 0 ≤ b := sub_nonneg.mpr
    (ENNReal.toReal_mono (ENNReal.inv_ne_top.mpr (ne_of_gt (zero_lt_one.trans_le hq')))
      (ENNReal.inv_le_inv.mpr hqQ))
  have hdpos : 0 < d := dimension_pos_of_two_mul_s_lt hs.1 hd
  let V := (volume : Measure (Space d)).real (Metric.ball (0 : Space d) 1)
  have hV : 0 < V := unit_ball_volume_real_pos hdpos
  refine ⟨K * V ^ a, mul_pos hK (Real.rpow_pos_of_pos hV _), ?_⟩
  intro R hR t₀ x₀ D hD u I hu hA hE
  have hI : volume I < ∞ := by
    dsimp [I]
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_lt_top
  have hDfin : volume D < ∞ := (measure_mono hD).trans_lt measure_ball_lt_top
  obtain ⟨hfin, h⟩ := hbound q' r' Q P hq' hr' hqQ hrP hQ hP hline I D u
    hI hDfin hu hA hE
  refine ⟨hfin, h.trans ?_⟩
  have hm := parabolic_cylinder_measure_factor hdpos s t₀ x₀ hR D hD a b ha hb
  change volume D ^ a * volume I ^ b ≤ _ at hm
  rw [hscale] at hm
  have hcoef := mul_le_mul' (le_refl (ENNReal.ofReal K)) hm
  rw [← ENNReal.ofReal_mul hK.le] at hcoef
  have hceq : K * (V ^ a * R ^ ((d : ℝ) / 2 + 2 * s -
      (d : ℝ) * invExponent r - 2 * s * invExponent q)) =
      K * V ^ a * R ^ ((d : ℝ) / 2 + 2 * s -
      (d : ℝ) * invExponent r - 2 * s * invExponent q) := by ring
  change ENNReal.ofReal K * (volume D ^ a * volume I ^ b) ≤
    ENNReal.ofReal (K * (V ^ a * R ^ _)) at hcoef
  rw [hceq, ← mul_assoc] at hcoef
  exact mul_le_mul' hcoef le_rfl

/-- The strict forcing condition makes the cylinder scale positive, and
squaring its norm factor produces exactly the exponent of the `I₅` error. -/
theorem parabolic_forcing_scale_sq {d : ℕ} {s α β R : ℝ}
    (hR : 0 < R)
    (hforcing : 2 * s * α + (d : ℝ) * β < 2 * s) :
    0 < (d : ℝ) / 2 + 2 * s - (d : ℝ) * β - 2 * s * α ∧
      (R ^ ((d : ℝ) / 2 + 2 * s - (d : ℝ) * β - 2 * s * α)) ^ 2 =
        R ^ ((d : ℝ) + 4 * s - 2 * (d : ℝ) * β - 4 * s * α) := by
  constructor
  · have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg _
    nlinarith
  · rw [← Real.rpow_natCast, ← Real.rpow_mul hR.le]
    congr 1
    ring

/-- Young's inequality with the coefficient chosen before the forcing size
and both energy quantities. The squared sum keeps the two energy terms. -/
theorem parabolic_forcing_young (ε K F A B : ℝ)
    (hε : 0 < ε) :
    F * (K * (A + B)) ≤
      ε * (A ^ 2 + B ^ 2) + K ^ 2 / ε * F ^ 2 := by
  have h1 := sq_nonneg (ε * A - K * F)
  have h2 := sq_nonneg (ε * B - K * F)
  have hmain : ε * (F * (K * (A + B))) ≤
      ε ^ 2 * (A ^ 2 + B ^ 2) + K ^ 2 * F ^ 2 := by
    nlinarith [sq_nonneg A, sq_nonneg B]
  calc
    F * (K * (A + B)) ≤
        (ε ^ 2 * (A ^ 2 + B ^ 2) + K ^ 2 * F ^ 2) / ε :=
      (le_div_iff₀ hε).mpr (by nlinarith [hmain])
    _ = _ := by field_simp

/-- A cylinder interpolation bound and Young's inequality control the forcing pairing by a small
energy term and a scaled forcing error. -/
theorem parabolic_forcing_absorb {d : ℕ} {s α β R ε C F A B I T : ℝ}
    (hR : 0 < R) (hε : 0 < ε) (hF : 0 ≤ F)
    (hforcing : 2 * s * α + (d : ℝ) * β < 2 * s)
    (hpair : I ≤ F * T)
    (hT : T ≤ C * R ^ ((d : ℝ) / 2 + 2 * s - (d : ℝ) * β - 2 * s * α) *
      (A + B)) :
    I ≤ ε * (A ^ 2 + B ^ 2) +
      (C ^ 2 / ε) *
        R ^ ((d : ℝ) + 4 * s - 2 * (d : ℝ) * β - 4 * s * α) * F ^ 2 := by
  let γ := (d : ℝ) / 2 + 2 * s - (d : ℝ) * β - 2 * s * α
  let K := C * R ^ γ
  have hY := parabolic_forcing_young ε K F A B hε
  have hscale := (parabolic_forcing_scale_sq hR hforcing).2
  have hKT : T ≤ K * (A + B) := hT
  calc
    I ≤ F * T := hpair
    _ ≤ F * (K * (A + B)) := mul_le_mul_of_nonneg_left hKT hF
    _ ≤ ε * (A ^ 2 + B ^ 2) + K ^ 2 / ε * F ^ 2 := hY
    _ = ε * (A ^ 2 + B ^ 2) +
        (C ^ 2 / ε) * R ^ ((d : ℝ) + 4 * s -
          2 * (d : ℝ) * β - 4 * s * α) * F ^ 2 := by
      dsimp [K, γ]
      rw [show (C * R ^ ((d : ℝ) / 2 + 2 * s -
          (d : ℝ) * β - 2 * s * α)) ^ 2 =
        C ^ 2 * (R ^ ((d : ℝ) / 2 + 2 * s -
          (d : ℝ) * β - 2 * s * α)) ^ 2 by ring, hscale]
      ring

/-- The analytic `I₅` estimate: the forcing/test product is integrable, and
its pairing absorbs into an arbitrarily small energy coefficient. The error
coefficient is selected before the cylinder, forcing, and test function. -/
theorem parabolic_forcing_pairing {d : ℕ} (s : ℝ)
    (hs : 0 < s ∧ s < 1) (hd : 2 * s < (d : ℝ))
    (q q' r r' : ℝ≥0∞) [ENNReal.HolderConjugate q q']
    [ENNReal.HolderConjugate r r']
    (hforcing : 2 * s * invExponent q + (d : ℝ) * invExponent r < 2 * s)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ (R : ℝ), 0 < R → ∀ (t₀ : ℝ) (x₀ : Space d)
      (D : Set (Space d)), D ⊆ Metric.ball x₀ R →
      ∀ (f w : SpaceTime d → ℝ),
      let I := Set.Ioo (t₀ - R ^ (2 * s)) t₀
      Measurable f → Measurable w → mixedLpNorm q r I D f < ∞ →
      mixedLpNorm ∞ 2 I Set.univ w < ∞ →
      (∫⁻ t in I, fractionalEnergy s Set.univ Set.univ
        (fun x => w (t, x))) < ∞ →
      IntegrableOn (fun z => f z * w z) (I ×ˢ D) volume ∧
      |∫ z in I ×ˢ D, f z * w z| ≤
        ε * ((mixedLpNorm ∞ 2 I Set.univ w).toReal ^ 2 +
          (∫⁻ t in I, fractionalEnergy s Set.univ Set.univ
            (fun x => w (t, x))).toReal) +
        K * R ^ ((d : ℝ) + 4 * s - 2 * (d : ℝ) * invExponent r -
          4 * s * invExponent q) * (mixedLpNorm q r I D f).toReal ^ 2 := by
  obtain ⟨C, hC, hbound⟩ := parabolic_forcing_cylinder_bound s hs hd q q' r r' hforcing
  refine ⟨C ^ 2 / ε, div_pos (sq_pos_of_pos hC) hε, ?_⟩
  intro R hR t₀ x₀ D hD f w I hf hw hfN hA hE
  obtain ⟨hwN, hT⟩ := hbound R hR t₀ x₀ D hD w hw hA hE
  refine ⟨integrableOn_mul_of_mixedLpNorm q q' r r' I D f w hf hw hfN hwN, ?_⟩
  have hpairENN := (eNorm_integral_le_lintegral_eNorm
    (μ := (volume : Measure (SpaceTime d)).restrict (I ×ˢ D))
    (fun z => f z * w z)).trans
      (mixedLpNorm_holder q q' r r' I D f w hf hw hfN hwN)
  have hpair := ENNReal.toReal_mono (ENNReal.mul_lt_top hfN hwN).ne hpairENN
  simp only [toReal_eNorm, Real.norm_eq_abs, ENNReal.toReal_mul] at hpair
  have hRHSfin : ENNReal.ofReal (C * R ^ ((d : ℝ) / 2 + 2 * s -
      (d : ℝ) * invExponent r - 2 * s * invExponent q)) *
      (mixedLpNorm ∞ 2 I Set.univ w + (∫⁻ t in I,
        fractionalEnergy s Set.univ Set.univ (fun x => w (t, x))) ^ (1 / 2 : ℝ)) ≠ ∞ := by
    exact (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.add_lt_top.mpr ⟨hA, ENNReal.rpow_lt_top_of_nonneg (by norm_num) hE.ne⟩)).ne
  have hTreal := ENNReal.toReal_mono hRHSfin hT
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_add hA.ne
      (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hE.ne).ne,
    ← ENNReal.toReal_rpow] at hTreal
  have hfinal := parabolic_forcing_absorb (d := d) (s := s)
    (α := invExponent q) (β := invExponent r) hR hε
    ENNReal.toReal_nonneg hforcing hpair hTreal
  have hsquare : ((∫⁻ t in I, fractionalEnergy s Set.univ Set.univ
      (fun x => w (t, x))).toReal ^ (1 / 2 : ℝ)) ^ 2 =
      (∫⁻ t in I, fractionalEnergy s Set.univ Set.univ (fun x => w (t, x))).toReal := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ENNReal.toReal_nonneg]
    norm_num
  simpa only [hsquare] using hfinal

end MathLeanDirichletHeatKernelBounds.Internal
