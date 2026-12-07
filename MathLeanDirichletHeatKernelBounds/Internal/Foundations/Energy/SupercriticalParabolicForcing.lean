/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.ParabolicSobolev
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.SupercriticalZeroExteriorBound

/-! Supercritical parabolic forcing bounds from fractional energy and zero exterior values. -/

@[expose] public section
noncomputable section
namespace MathLeanDirichletHeatKernelBounds.Internal
open MeasureTheory
open scoped ENNReal NNReal

private theorem supercritical_forcing_ae_memHs {d : ℕ} (s : ℝ) (I : Set ℝ)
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

/-- The genuine L²-time/L∞-space endpoint on an arbitrary time set. -/
private theorem supercritical_forcing_mixed_two_infinity_bound {d : ℕ}
    (hd : 0 < d) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hsc : (d : ℝ) < 2 * s) :
    ∃ K : ℝ, 0 < K ∧ ∀ R : ℝ, 0 < R → ∀ (x₀ : Space d)
      (I : Set ℝ) (w : SpaceTime d → ℝ), Measurable w →
      mixedLpNorm ∞ 2 I Set.univ w < ∞ →
      (∫⁻ t in I, fractionalEnergy s Set.univ Set.univ
        (fun x => w (t, x))) < ∞ →
      w =ᵐ[(volume : Measure (SpaceTime d)).restrict
        (I ×ˢ (Metric.ball x₀ R)ᶜ)] 0 →
      mixedLpNorm 2 ∞ I Set.univ w ≤
        ENNReal.ofReal (K * R ^ (s - (d : ℝ) / 2)) *
          (∫⁻ t in I, fractionalEnergy s Set.univ Set.univ
            (fun x => w (t, x))) ^ (1 / 2 : ℝ) := by
  obtain ⟨K, hK, hsp⟩ :=
    supercritical_zeroExterior_ball_infinity_bound_exists hd hs0 hs1 hsc
  refine ⟨K, hK, ?_⟩
  intro R hR x₀ I w hw hA hE hz
  let μ := (volume : Measure ℝ).restrict I
  let F := fun t : ℝ => eLpNorm (fun x => w (t, x)) ∞
    (volume : Measure (Space d))
  let E := ∫⁻ t in I, fractionalEnergy s Set.univ Set.univ (fun x => w (t, x))
  let k := K * R ^ (s - (d : ℝ) / 2)
  have hk : 0 < k := mul_pos hK (Real.rpow_pos_of_pos hR _)
  have hHs := supercritical_forcing_ae_memHs s I w hw hA hE
  have hzero := ae_slices_of_ae_spacetime_restrict hz
  have hm : Measurable F := by
    simpa only [F, Measure.restrict_univ] using
      measurable_spatial_eLpNorm ∞ Set.univ w hw
  have hF : AEStronglyMeasurable F μ :=
    hm.aestronglyMeasurable.mono_measure Measure.restrict_le_self
  have hpoint : ∀ᵐ t ∂μ, F t ^ 2 ≤ ENNReal.ofReal (k ^ 2) *
      fractionalEnergy s Set.univ Set.univ (fun x => w (t, x)) := by
    filter_upwards [hHs, hzero] with t ht hzt
    obtain ⟨hb, _hfin⟩ := hsp R hR x₀ (fun x => w (t, x)) ht hzt
    have hsqrt : ENNReal.ofReal (Real.sqrt
        (fractionalEnergy s Set.univ Set.univ (fun x => w (t, x))).toReal) =
        fractionalEnergy s Set.univ Set.univ (fun x => w (t, x)) ^
          (1 / 2 : ℝ) := by
      rw [Real.sqrt_eq_rpow,
        ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by norm_num),
        ENNReal.ofReal_toReal ht.2.ne]
    rw [ENNReal.ofReal_mul hk.le, hsqrt] at hb
    have hh := pow_le_pow_left' hb 2
    have hepow : (fractionalEnergy s Set.univ Set.univ
        (fun x => w (t, x)) ^ (1 / 2 : ℝ)) ^ 2 =
        fractionalEnergy s Set.univ Set.univ (fun x => w (t, x)) := by
      rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
      norm_num
    rw [mul_pow, ← ENNReal.ofReal_pow hk.le, hepow] at hh
    exact hh
  have hpow := eLpNorm_nnreal_pow_eq_lintegral (p := (2 : ℝ≥0))
    (by norm_num) hF
  norm_num at hpow
  have hsq : mixedLpNorm 2 ∞ I Set.univ w ^ 2 ≤
      ENNReal.ofReal (k ^ 2) * E := by
    change (eLpNorm (fun t => eLpNorm (fun x => w (t, x))
      ∞ (volume.restrict Set.univ)) 2 μ) ^ 2 ≤ _
    simp only [Measure.restrict_univ]
    change eLpNorm F 2 μ ^ 2 ≤ _
    rw [hpow]
    calc
      (∫⁻ t, F t ^ 2 ∂μ) ≤ ∫⁻ t, ENNReal.ofReal (k ^ 2) *
          fractionalEnergy s Set.univ Set.univ (fun x => w (t, x)) ∂μ :=
        lintegral_mono_ae hpoint
      _ = _ := by
        rw [lintegral_const_mul _ (measurable_global_energy_sections s w hw)]
  have hroot := ENNReal.rpow_le_rpow hsq (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have hleft : (mixedLpNorm 2 ∞ I Set.univ w ^ 2) ^ (1 / 2 : ℝ) =
      mixedLpNorm 2 ∞ I Set.univ w := by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  have hkroot : (k ^ 2) ^ (1 / 2 : ℝ) = k := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hk.le]
    norm_num
  rw [hleft, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), hkroot] at hroot
  exact hroot

private theorem supercritical_forcing_conjugate_inverse (a b : ℝ≥0∞)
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

private theorem supercritical_forcing_inverse_antitone {a b : ℝ≥0∞}
    (ha : 0 < a) (hab : a ≤ b) : invExponent b ≤ invExponent a := by
  exact ENNReal.toReal_mono (ENNReal.inv_ne_top.mpr ha.ne')
    (ENNReal.inv_le_inv.mpr hab)

private theorem supercritical_forcing_time_measure (s t₀ : ℝ) {R : ℝ}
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

/-- Monotonicity to the sum bounds the weighted product, including zero
endpoints; finite norms are already established by the caller. -/
private theorem supercritical_forcing_weighted_product (A B : ℝ≥0∞)
    (_hA : A < ∞) (_hB : B < ∞) {θ : ℝ} (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    A ^ (1 - θ) * B ^ θ ≤ A + B := by
  calc
    A ^ (1 - θ) * B ^ θ ≤ (A + B) ^ (1 - θ) * (A + B) ^ θ :=
      mul_le_mul' (ENNReal.rpow_le_rpow le_self_add (sub_nonneg.mpr hθ1))
        (ENNReal.rpow_le_rpow le_add_self hθ)
    _ = A + B := by
      rw [← ENNReal.rpow_add_of_nonneg _ _ (sub_nonneg.mpr hθ1) hθ]
      simp only [sub_add_cancel, ENNReal.rpow_one]

private theorem supercritical_forcing_interpolate_finite {d : ℕ}
    (I : Set ℝ) (w : SpaceTime d → ℝ) (hw : Measurable w) {r' Q : ℝ≥0∞}
    (hr' : 1 ≤ r') (hQ : 1 ≤ Q) {θ k : ℝ} (hθ : 0 < θ) (hθlt : θ < 1)
    (hi : invExponent r' = (1 - θ) / 2) (hQi : invExponent Q = θ / 2) (hk : 0 < k)
    (hA : mixedLpNorm ∞ 2 I Set.univ w < ∞) {B : ℝ≥0∞} (hB : B < ∞)
    (hNbound : mixedLpNorm 2 ∞ I Set.univ w ≤ ENNReal.ofReal k * B) :
    mixedLpNorm Q r' I Set.univ w ≤
      ENNReal.ofReal (k ^ θ) * (mixedLpNorm ∞ 2 I Set.univ w + B) := by
  let A := mixedLpNorm ∞ 2 I Set.univ w
  let N := mixedLpNorm 2 ∞ I Set.univ w
  have hr0 := ne_of_gt (zero_lt_one.trans_le hr')
  have hQ0 := ne_of_gt (zero_lt_one.trans_le hQ)
  have hN : N < ∞ := hNbound.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hB)
  have hapos : 0 < 1 - θ := sub_pos.mpr hθlt
  have hqt : Q⁻¹ = ENNReal.ofReal θ / 2 := by
    calc
      Q⁻¹ = ENNReal.ofReal (invExponent Q) :=
        (ENNReal.ofReal_toReal (ENNReal.inv_ne_top.mpr hQ0)).symm
      _ = ENNReal.ofReal (θ / 2) := congrArg ENNReal.ofReal hQi
      _ = _ := by rw [ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num
  have hrt : r'⁻¹ = ENNReal.ofReal (1 - θ) / 2 := by
    calc
      r'⁻¹ = ENNReal.ofReal (invExponent r') :=
        (ENNReal.ofReal_toReal (ENNReal.inv_ne_top.mpr hr0)).symm
      _ = ENNReal.ofReal ((1 - θ) / 2) := congrArg ENNReal.ofReal hi
      _ = _ := by rw [ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num
  have htrq : ENNReal.HolderTriple (∞ / ENNReal.ofReal (1 - θ))
      (2 / ENNReal.ofReal (1 - (1 - θ))) Q := by
    rw [ENNReal.holderTriple_iff,
      ENNReal.inv_div (Or.inl ENNReal.ofReal_ne_top)
        (Or.inl (ENNReal.ofReal_ne_zero_iff.mpr hapos)),
      ENNReal.inv_div (Or.inl ENNReal.ofReal_ne_top) (Or.inr (by norm_num))]
    simpa [show 1 - (1 - θ) = θ by ring] using hqt.symm
  have htrr : ENNReal.HolderTriple (2 / ENNReal.ofReal (1 - θ))
      (∞ / ENNReal.ofReal (1 - (1 - θ))) r' := by
    rw [ENNReal.holderTriple_iff,
      ENNReal.inv_div (Or.inl ENNReal.ofReal_ne_top) (Or.inr (by norm_num)),
      ENNReal.inv_div (Or.inl ENNReal.ofReal_ne_top)
        (Or.inl (ENNReal.ofReal_ne_zero_iff.mpr (by linarith only [hθ])))]
    simpa only [ENNReal.div_top, add_zero] using hrt.symm
  have hinterp := mixedLpNorm_interpolation ∞ 2 Q 2 ∞ r'
    (1 - θ) hapos (by linarith only [hθ]) (by simp) (by norm_num)
    hQ (by norm_num) (by simp) hr' I Set.univ w hw hA hN
  simp only [show 1 - (1 - θ) = θ by ring] at hinterp
  calc
    mixedLpNorm Q r' I Set.univ w ≤ A ^ (1 - θ) * N ^ θ := hinterp
    _ ≤ A ^ (1 - θ) * (ENNReal.ofReal k * B) ^ θ :=
      mul_le_mul' le_rfl (ENNReal.rpow_le_rpow hNbound hθ.le)
    _ = ENNReal.ofReal (k ^ θ) * (A ^ (1 - θ) * B ^ θ) := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ hθ.le,
        ENNReal.ofReal_rpow_of_nonneg hk.le hθ.le]
      ring
    _ ≤ _ := mul_le_mul' le_rfl
      (supercritical_forcing_weighted_product A B hA hB hθ.le hθlt.le)

/-- Supercritical counterpart of the original analytic forcing cylinder bound.
The zero exterior condition is joint AE on the actual cylinder, and constants
are selected before the radius, location, domain and function. -/
theorem supercritical_parabolic_forcing_cylinder_bound {d : ℕ} (s : ℝ)
    (hd : 0 < d) (hs0 : 0 < s) (hs1 : s < 1) (hsc : (d : ℝ) < 2 * s)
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
  have hqi := supercritical_forcing_conjugate_inverse q q'
  have hri := supercritical_forcing_conjugate_inverse r r'
  by_cases hsmall : r' ≤ 2
  · let a := invExponent r' - 1 / 2
    let b := invExponent q'
    have ha : 0 ≤ a := by
      have h := supercritical_forcing_inverse_antitone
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
    have hrinv : invExponent r' < 1 / 2 := by
      have h := (ENNReal.toReal_lt_toReal (ENNReal.inv_ne_top.mpr hr0)
        (by norm_num : (2 : ℝ≥0∞)⁻¹ ≠ ∞)).mpr (ENNReal.inv_lt_inv.mpr hrgt)
      simpa only [invExponent, ENNReal.toReal_inv, ENNReal.toReal_ofNat, one_div] using h
    let θ := 1 - 2 * invExponent r'
    have hθ : 0 < θ := by dsimp only [θ]; linarith only [hrinv]
    have hθ1 : θ ≤ 1 := by
      have hi : 0 ≤ invExponent r' := ENNReal.toReal_nonneg
      dsimp only [θ]
      linarith only [hi]
    have hθr : θ = 2 * invExponent r - 1 := by
      dsimp only [θ]
      rw [hri]
      ring
    let Q := ENNReal.ofReal (2 / θ)
    have hQreal : 0 < 2 / θ := div_pos (by norm_num) hθ
    have hQ0 : Q ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hQreal
    have _hQfin : Q ≠ ∞ := ENNReal.ofReal_ne_top
    have hQtwo : 2 ≤ Q := by
      have hh : (2 : ℝ) ≤ 2 / θ := by
        apply (le_div_iff₀ hθ).mpr
        linarith only [hθ1]
      simpa only [ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal hh
    have hQ : 1 ≤ Q := (by norm_num : (1 : ℝ≥0∞) ≤ 2).trans hQtwo
    have hQi : invExponent Q = θ / 2 := by
      simp only [invExponent, ENNReal.toReal_inv, Q,
        ENNReal.toReal_ofReal hQreal.le]
      field_simp
    have hirle : invExponent r ≤ 1 := by
      have h := supercritical_forcing_inverse_antitone
        (show (0 : ℝ≥0∞) < 1 by norm_num)
        (ENNReal.HolderConjugate.one_le r r')
      simpa only [invExponent, inv_one, ENNReal.toReal_one] using h
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (Nat.succ_le_iff.mpr hd)
    have htimegap : θ / 2 < invExponent q' := by
      have hc := mul_nonneg (sub_nonneg.mpr hsc.le) (sub_nonneg.mpr hirle)
      have hh : 0 < 2 * s * (invExponent q' - θ / 2) := by
        rw [hθr, hqi]
        nlinarith only [hforcing, hc, hd1, hs1]
      exact sub_pos.mp ((mul_pos_iff_of_pos_left (by positivity : 0 < 2 * s)).mp hh)
    have hqQ : q' ≤ Q := by
      have hh : (Q⁻¹).toReal ≤ (q'⁻¹).toReal := by
        change invExponent Q ≤ invExponent q'
        rw [hQi]
        exact htimegap.le
      exact ENNReal.inv_le_inv.mp
        ((ENNReal.toReal_le_toReal (ENNReal.inv_ne_top.mpr hQ0)
          (ENNReal.inv_ne_top.mpr
            (ne_of_gt (zero_lt_one.trans_le hq')))).mp hh)
    obtain ⟨K, hK, htwo⟩ :=
      supercritical_forcing_mixed_two_infinity_bound hd hs0 hs1 hsc
    refine ⟨K ^ θ, Real.rpow_pos_of_pos hK _, ?_⟩
    intro R hR t₀ x₀ D hD w I hw hA hE hz
    let A := mixedLpNorm ∞ 2 I Set.univ w
    let B := (∫⁻ t in I, fractionalEnergy s Set.univ Set.univ
      (fun x => w (t, x))) ^ (1 / 2 : ℝ)
    let N := mixedLpNorm 2 ∞ I Set.univ w
    let k := K * R ^ (s - (d : ℝ) / 2)
    have hk : 0 < k := mul_pos hK (Real.rpow_pos_of_pos hR _)
    have hB : B < ∞ := ENNReal.rpow_lt_top_of_nonneg (by norm_num) hE.ne
    have hNbound : N ≤ ENNReal.ofReal k * B := htwo R hR x₀ I w hw hA hE hz
    have hQbound : mixedLpNorm Q r' I Set.univ w ≤
        ENNReal.ofReal (k ^ θ) * (A + B) := by
      by_cases hrinf : r' = ∞
      · have hθeq : θ = 1 := by simp only [θ, hrinf, invExponent_top]; ring
        have hQeq : Q = 2 := by norm_num [Q, hθeq]
        rw [hrinf, hQeq, hθeq, Real.rpow_one]
        exact hNbound.trans (mul_le_mul' le_rfl le_add_self)
      · have hriPos : 0 < invExponent r' :=
          ENNReal.toReal_pos (ENNReal.inv_ne_zero.mpr hrinf)
            (ENNReal.inv_ne_top.mpr hr0)
        have hθlt : θ < 1 := by
          dsimp only [θ]
          linarith only [hriPos]
        exact supercritical_forcing_interpolate_finite I w hw hr' hQ hθ hθlt
          (by dsimp only [θ]; ring) hQi hk hA hB hNbound
    have _hQnorm : mixedLpNorm Q r' I Set.univ w < ∞ := hQbound.trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.add_lt_top.mpr ⟨hA, hB⟩))
    have hI : volume I < ∞ := by
      dsimp only [I]
      rw [Real.volume_Ioo]
      exact ENNReal.ofReal_lt_top
    let b := invExponent q' - θ / 2
    have hb : 0 ≤ b := sub_nonneg.mpr htimegap.le
    have ht := mixedLpNorm_time_embedding q' Q r' hq' hqQ I hI Set.univ w hw
    have ht' : mixedLpNorm q' r' I Set.univ w ≤
        mixedLpNorm Q r' I Set.univ w * volume I ^ b := by
      simpa only [b, ← hQi, invExponent, ENNReal.toReal_inv, one_div] using ht
    have hm : volume I ^ b = ENNReal.ofReal (R ^ (2 * s * b)) :=
      supercritical_forcing_time_measure s t₀ hR hb
    have hscale : θ * (s - (d : ℝ) / 2) + 2 * s * b =
        (d : ℝ) / 2 + 2 * s - (d : ℝ) * invExponent r -
          2 * s * invExponent q := by
      dsimp only [b]
      rw [hθr, hqi]
      ring
    have hcoef : ENNReal.ofReal (k ^ θ) * volume I ^ b =
        ENNReal.ofReal (K ^ θ * R ^ ((d : ℝ) / 2 + 2 * s -
          (d : ℝ) * invExponent r - 2 * s * invExponent q)) := by
      rw [hm, ← ENNReal.ofReal_mul (Real.rpow_nonneg hk.le _)]
      congr 1
      dsimp only [k]
      have he : (s - (d : ℝ) / 2) * θ + 2 * s * b =
          (d : ℝ) / 2 + 2 * s - (d : ℝ) * invExponent r -
            2 * s * invExponent q := by
        convert hscale using 1; ring
      rw [Real.mul_rpow hK.le (Real.rpow_nonneg hR.le _),
        ← Real.rpow_mul hR.le, mul_assoc, ← Real.rpow_add hR, he]
    have hbnd : mixedLpNorm q' r' I D w ≤
        ENNReal.ofReal (K ^ θ * R ^ ((d : ℝ) / 2 + 2 * s -
          (d : ℝ) * invExponent r - 2 * s * invExponent q)) * (A + B) := by
      calc
        mixedLpNorm q' r' I D w ≤ mixedLpNorm q' r' I Set.univ w :=
          mixedLpNorm_mono_space q' r' I (Set.subset_univ D) w hw
        _ ≤ (ENNReal.ofReal (k ^ θ) * (A + B)) * volume I ^ b :=
          ht'.trans (mul_le_mul' hQbound le_rfl)
        _ = (ENNReal.ofReal (k ^ θ) * volume I ^ b) * (A + B) := by ring
        _ = _ := by rw [hcoef]
    refine ⟨hbnd.trans_lt ?_, hbnd⟩
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.add_lt_top.mpr ⟨hA, hB⟩)

end MathLeanDirichletHeatKernelBounds.Internal
