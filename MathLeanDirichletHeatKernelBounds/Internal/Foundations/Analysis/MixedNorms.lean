/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.MeasureBasics
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.FractionalEnergy

/-! Elementary representative and restriction properties of the public mixed norm. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open MeasureTheory
open scoped ENNReal NNReal

variable {d : ℕ}

/-- Spatial a.e. equality at almost every time preserves the public mixed norm,
including both infinite-exponent endpoints. -/
theorem mixedLpNorm_congr_ae_slices (q r : ℝ≥0∞) (I : Set ℝ)
    (D : Set (Space d)) {u v : SpaceTime d → ℝ}
    (h : ∀ᵐ t ∂(volume : Measure ℝ).restrict I,
      (fun x => u (t, x)) =ᵐ[(volume : Measure (Space d)).restrict D]
        (fun x => v (t, x))) :
    mixedLpNorm q r I D u = mixedLpNorm q r I D v := by
  unfold mixedLpNorm
  apply eLpNorm_congr_ae
  filter_upwards [h] with t ht
  exact eLpNorm_congr_ae ht

/-- Product-space a.e. equality preserves the mixed norm on a measurable cylinder. -/
theorem mixedLpNorm_congr_ae (q r : ℝ≥0∞) (I : Set ℝ)
    (D : Set (Space d)) {u v : SpaceTime d → ℝ}
    (h : u =ᵐ[(volume : Measure (SpaceTime d)).restrict (I ×ˢ D)] v) :
    mixedLpNorm q r I D u = mixedLpNorm q r I D v := by
  exact mixedLpNorm_congr_ae_slices q r I D
    (ae_slices_of_ae_spacetime_restrict h)

/-- Restriction of the time interval decreases the mixed norm, for every exponent. -/
theorem mixedLpNorm_mono_time (q r : ℝ≥0∞) {I J : Set ℝ}
    (hIJ : I ⊆ J) (D : Set (Space d)) (u : SpaceTime d → ℝ) :
    mixedLpNorm q r I D u ≤ mixedLpNorm q r J D u := by
  unfold mixedLpNorm
  exact eLpNorm_mono_measure _
    (Measure.restrict_mono_set (volume : Measure ℝ) hIJ)

/-- Restriction of the spatial domain decreases each spatial slice norm. -/
theorem mixedLpNorm_spatial_slice_mono (r : ℝ≥0∞) {D E : Set (Space d)}
    (hDE : D ⊆ E) (u : SpaceTime d → ℝ) (t : ℝ) :
    eLpNorm (fun x => u (t, x)) r (volume.restrict D) ≤
      eLpNorm (fun x => u (t, x)) r (volume.restrict E) := by
  exact eLpNorm_mono_measure _
    (Measure.restrict_mono_set (volume : Measure (Space d)) hDE)

/-- The finite-volume spatial Lᵖ embedding for each measurable concrete section. -/
theorem mixedLpNorm_spatial_slice_exponent_embedding
    (r R : ℝ≥0∞) (_hr : 1 ≤ r) (hrR : r ≤ R)
    (D : Set (Space d)) (_hD : volume D < ∞)
    (u : SpaceTime d → ℝ) (hu : Measurable u) (t : ℝ) :
    eLpNorm (fun x => u (t, x)) r (volume.restrict D) ≤
      eLpNorm (fun x => u (t, x)) R (volume.restrict D) *
        ((volume : Measure (Space d)).restrict D) Set.univ ^
          (1 / r.toReal - 1 / R.toReal) := by
  apply eLpNorm_le_eLpNorm_mul_rpow_measure_univ hrR
  exact (hu.comp (Measurable.prodMk measurable_const measurable_id)).aestronglyMeasurable

/-- Spatial Hölder pairing for conjugate exponents at each actual time slice. -/
theorem mixedLpNorm_spatial_holder (r R : ℝ≥0∞)
    [ENNReal.HolderConjugate r R] (D : Set (Space d))
    (f w : SpaceTime d → ℝ) (t : ℝ) :
    eLpNorm (fun x => f (t, x) * w (t, x)) 1 (volume.restrict D) ≤
      eLpNorm (fun x => f (t, x)) r (volume.restrict D) *
        eLpNorm (fun x => w (t, x)) R (volume.restrict D) := by
  have heq : ((fun x : Space d => f (t, x)) * (fun x => w (t, x))) =
      (fun x => f (t, x) * w (t, x)) := by
    ext x
    rfl
  rw [← heq]
  exact eLpNorm_smul_le_mul_eLpNorm_of_pos (p := r) (q := R)
    (r := 1) (φ := fun x => f (t, x)) (f := fun x => w (t, x))
    (μ := volume.restrict D) (by norm_num)

/-- The measurable spatial squared mass of a jointly measurable function. -/
theorem measurable_spatial_sq_mass (D : Set (Space d))
    (u : SpaceTime d → ℝ) (hu : Measurable u) :
    Measurable (fun t : ℝ =>
      ∫⁻ x : Space d, ‖u (t, x)‖ₑ ^ (2 : ℝ) ∂(volume.restrict D)) := by
  have h : Measurable (fun z : ℝ × Space d => ‖u z‖ₑ ^ (2 : ℝ)) := by
    fun_prop
  exact h.lintegral_prod_right

/-- A jointly measurable function has a measurable spatial L² norm as a function of time. -/
theorem measurable_spatial_eLpNorm_two (D : Set (Space d))
    (u : SpaceTime d → ℝ) (hu : Measurable u) :
    Measurable (fun t : ℝ =>
      eLpNorm (fun x => u (t, x)) 2 (volume.restrict D)) := by
  have hs (t : ℝ) :
      AEStronglyMeasurable (fun x => u (t, x)) (volume.restrict D) := by
    exact (hu.comp (Measurable.prodMk measurable_const measurable_id)).aestronglyMeasurable
  simp_rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    (by norm_num : (2 : ℝ≥0∞) ≠ ∞) (hs _)]
  have hm := measurable_spatial_sq_mass D u hu
  fun_prop

/-- Measurability of every spatial slice norm, including the essential-supremum endpoint.
At infinity the sublevel sets are characterized by null spatial superlevel sets. -/
theorem measurable_spatial_eLpNorm (r : ℝ≥0∞) (D : Set (Space d))
    (u : SpaceTime d → ℝ) (hu : Measurable u) :
    Measurable (fun t : ℝ => eLpNorm (fun x => u (t, x)) r (volume.restrict D)) := by
  have hs (t : ℝ) : AEStronglyMeasurable (fun x => u (t, x)) (volume.restrict D) :=
    (hu.comp (Measurable.prodMk measurable_const measurable_id)).aestronglyMeasurable
  by_cases hr0 : r = 0
  · simp only [hr0, eLpNorm_exponent_zero (hs _)]
    exact measurable_const
  by_cases hr : r = ∞
  · simp_rw [hr, eLpNorm_exponent_top (hs _), eLpNormEssSup]
    apply measurable_of_Iic
    intro a
    have hm : Measurable (fun t : ℝ =>
        (volume.restrict D) {x : Space d | a < ‖u (t, x)‖ₑ}) :=
      measurable_measure_prodMk_left (measurableSet_lt measurable_const hu.eNorm)
    convert hm (measurableSet_singleton 0) using 1
    ext t
    change essSup (fun x => ‖u (t, x)‖ₑ) (volume.restrict D) ≤ a ↔ _
    constructor
    · intro h
      have ha : ∀ᵐ x ∂volume.restrict D, ‖u (t, x)‖ₑ ≤ a :=
        (ae_le_essSup).mono fun _ hx => hx.trans h
      simpa only [Set.mem_preimage, Set.mem_singleton_iff, ae_iff, not_le] using ha
    · intro h
      refine essSup_le_of_ae_le a (show ∀ᵐ x ∂volume.restrict D, ‖u (t, x)‖ₑ ≤ a from ?_)
      simpa only [Set.mem_preimage, Set.mem_singleton_iff, ae_iff, not_le] using h
  · simp_rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hr0 hr (hs _)]
    have hm : Measurable (fun t : ℝ =>
        ∫⁻ x : Space d, ‖u (t, x)‖ₑ ^ r.toReal ∂volume.restrict D) :=
      (hu.eNorm.pow_const r.toReal).lintegral_prod_right
    exact hm.pow_const _

/-- Multiplication of a measurable extended-valued function by a finite scalar
commutes with its Lᵖ norm, including `p = ∞` and a zero scalar. -/
theorem eLpNorm_ennreal_const_mul {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (p : ℝ≥0∞) (c : ℝ≥0∞) (hc : c ≠ ∞)
    (F : α → ℝ≥0∞) (hF : AEStronglyMeasurable F μ) :
    eLpNorm (fun t => c * F t) p μ = c * eLpNorm F p μ := by
  by_cases hc0 : c = 0
  · simp [hc0]
  have hmul : AEStronglyMeasurable (fun t => c * F t) μ :=
    (hF.aemeasurable.const_mul c).aestronglyMeasurable
  apply le_antisymm
  · apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' p hmul
    exact Filter.Eventually.of_forall fun t => by simp
  · have hrev := eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' (g := fun t => c * F t)
      (c := c⁻¹) p hF (Filter.Eventually.of_forall fun t => by
        simp [← mul_assoc, ENNReal.inv_mul_cancel hc0 hc])
    calc
      c * eLpNorm F p μ ≤ c * (c⁻¹ * eLpNorm (fun t => c * F t) p μ) :=
        mul_le_mul le_rfl hrev zero_le zero_le
      _ = _ := by rw [← mul_assoc, ENNReal.mul_inv_cancel hc0 hc, one_mul]

/-- Scalar homogeneity of the public mixed norm, at either infinite endpoint. -/
theorem mixedLpNorm_smul (q r : ℝ≥0∞) (I : Set ℝ) (D : Set (Space d))
    (c : ℝ) (u : SpaceTime d → ℝ) (hu : Measurable u) :
    mixedLpNorm q r I D (fun z => c * u z) = ‖c‖ₑ * mixedLpNorm q r I D u := by
  unfold mixedLpNorm
  have hs (t : ℝ) :
      eLpNorm (fun x => c * u (t, x)) r (volume.restrict D) =
        ‖c‖ₑ * eLpNorm (fun x => u (t, x)) r (volume.restrict D) :=
    eLpNorm_const_smul c (fun x => u (t, x)) r (volume.restrict D)
  simp_rw [hs]
  exact eLpNorm_ennreal_const_mul _ q _ (by finiteness) _
    (measurable_spatial_eLpNorm r D u hu).aestronglyMeasurable

/-- Spatial restriction decreases the mixed norm for all spatial and temporal exponents. -/
theorem mixedLpNorm_mono_space (q r : ℝ≥0∞) (I : Set ℝ)
    {D E : Set (Space d)} (hDE : D ⊆ E)
    (u : SpaceTime d → ℝ) (hu : Measurable u) :
    mixedLpNorm q r I D u ≤ mixedLpNorm q r I E u := by
  apply eLpNorm_mono_eNorm (measurable_spatial_eLpNorm r D u hu).aestronglyMeasurable
  intro t
  simpa only [eNorm_eq_self] using mixedLpNorm_spatial_slice_mono r hDE u t

/-- Spatial restriction decreases the public mixed norm when the spatial exponent is two. -/
theorem mixedLpNorm_mono_space_two (q : ℝ≥0∞) (I : Set ℝ)
    {D E : Set (Space d)} (hDE : D ⊆ E)
    (u : SpaceTime d → ℝ) (hu : Measurable u) :
    mixedLpNorm q 2 I D u ≤ mixedLpNorm q 2 I E u := by
  unfold mixedLpNorm
  apply eLpNorm_mono_eNorm
    (((measurable_spatial_eLpNorm_two D u hu).aestronglyMeasurable).mono_measure
      Measure.restrict_le_self)
  intro t
  simpa only [eNorm_eq_self] using mixedLpNorm_spatial_slice_mono 2 hDE u t

/-- On a finite time interval, a larger time exponent controls a smaller one. -/
theorem mixedLpNorm_time_exponent_embedding (q Q r : ℝ≥0∞)
    (_hq : 1 ≤ q) (hqQ : q ≤ Q) (I : Set ℝ) (_hI : volume I < ∞)
    (D : Set (Space d)) (u : SpaceTime d → ℝ)
    (hm : AEStronglyMeasurable
      (fun t => eLpNorm (fun x => u (t, x)) r (volume.restrict D))
      (volume.restrict I)) :
    mixedLpNorm q r I D u ≤
      mixedLpNorm Q r I D u *
        ((volume : Measure ℝ).restrict I) Set.univ ^
          (1 / q.toReal - 1 / Q.toReal) := by
  unfold mixedLpNorm
  exact eLpNorm_le_eLpNorm_mul_rpow_measure_univ hqQ hm

/-- Joint measurability supplies the time measurability needed for the L² spatial case. -/
theorem mixedLpNorm_time_exponent_embedding_two (q Q : ℝ≥0∞)
    (hq : 1 ≤ q) (hqQ : q ≤ Q) (I : Set ℝ) (hI : volume I < ∞)
    (D : Set (Space d)) (u : SpaceTime d → ℝ) (hu : Measurable u) :
    mixedLpNorm q 2 I D u ≤
      mixedLpNorm Q 2 I D u *
        ((volume : Measure ℝ).restrict I) Set.univ ^
          (1 / q.toReal - 1 / Q.toReal) := by
  apply mixedLpNorm_time_exponent_embedding q Q 2 hq hqQ I hI D u
  exact ((measurable_spatial_eLpNorm_two D u hu).aestronglyMeasurable).mono_measure
    Measure.restrict_le_self

/-- Finite-time embedding with measurability proved from the concrete input. -/
theorem mixedLpNorm_time_embedding (q Q r : ℝ≥0∞)
    (hq : 1 ≤ q) (hqQ : q ≤ Q) (I : Set ℝ) (hI : volume I < ∞)
    (D : Set (Space d)) (u : SpaceTime d → ℝ) (hu : Measurable u) :
    mixedLpNorm q r I D u ≤ mixedLpNorm Q r I D u *
      volume I ^ (1 / q.toReal - 1 / Q.toReal) := by
  simpa only [Measure.restrict_apply_univ] using
    mixedLpNorm_time_exponent_embedding q Q r hq hqQ I hI D u
      (measurable_spatial_eLpNorm r D u hu).aestronglyMeasurable

/-- Finite-space embedding of the whole mixed norm, including `R = ∞`. -/
theorem mixedLpNorm_space_embedding (q r R : ℝ≥0∞)
    (_hq : 1 ≤ q) (hr : 1 ≤ r) (hrR : r ≤ R)
    (I : Set ℝ) (D : Set (Space d)) (hD : volume D < ∞)
    (u : SpaceTime d → ℝ) (hu : Measurable u) :
    mixedLpNorm q r I D u ≤ volume D ^ (1 / r.toReal - 1 / R.toReal) *
      mixedLpNorm q R I D u := by
  apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' q
    (measurable_spatial_eLpNorm r D u hu).aestronglyMeasurable
  filter_upwards with t
  simpa only [eNorm_eq_self, Measure.restrict_apply_univ, mul_comm] using
    mixedLpNorm_spatial_slice_exponent_embedding r R hr hrR D hD u hu t

/-- The global fractional energy of jointly measurable concrete spatial sections
is a measurable extended-valued function of time. -/
theorem measurable_global_energy_sections (s : ℝ)
    (u : SpaceTime d → ℝ) (hu : Measurable u) :
    Measurable (fun t : ℝ =>
      fractionalEnergy s Set.univ Set.univ (fun x => u (t, x))) := by
  have hf : Measurable (fun z : ℝ × (Space d × Space d) =>
      fractionalEnergyIntegrand s (fun x => u (z.1, x)) z.2) := by
    unfold fractionalEnergyIntegrand
    fun_prop
  have hlin : Measurable (fun t : ℝ =>
      ∫⁻ z : Space d × Space d,
        fractionalEnergyIntegrand s (fun x => u (t, x)) z) :=
    hf.lintegral_prod_right'
  convert hlin using 1
  ext t
  simp [fractionalEnergy, fractionalEnergyIntegrand]

/-- Joint measurability and finite mixed L² mass plus integrated global
energy give concrete Hˢ membership at almost every time. -/
theorem ae_memHs_of_integrated_energy (s : ℝ) (I : Set ℝ)
    (u : SpaceTime d → ℝ) (hu : Measurable u)
    (hL2 : mixedLpNorm 2 2 I Set.univ u < ∞)
    (hE : (∫⁻ t in I,
      fractionalEnergy s Set.univ Set.univ (fun x => u (t, x))) < ∞) :
    ∀ᵐ t ∂(volume : Measure ℝ).restrict I,
      MemHs s (fun x => u (t, x)) := by
  let ν := (volume : Measure (Space d))
  let μ := (volume : Measure ℝ).restrict I
  let F := fun t : ℝ => eLpNorm (fun x => u (t, x)) 2 ν
  have hm : Measurable F := by
    simpa [F, ν] using measurable_spatial_eLpNorm_two Set.univ u hu
  have hF : AEStronglyMeasurable F μ :=
    hm.aestronglyMeasurable.mono_measure Measure.restrict_le_self
  have hnorm : eLpNorm F 2 μ < ∞ := by
    simpa [F, μ, ν, mixedLpNorm] using hL2
  have hpow := eLpNorm_nnreal_pow_eq_lintegral (p := (2 : ℝ≥0))
    (by norm_num) hF
  norm_num at hpow
  have hFint : (∫⁻ t, F t ^ (2 : ℕ) ∂μ) < ∞ := by
    rw [← hpow]
    exact (ENNReal.pow_lt_top_iff).2 (Or.inl hnorm)
  have hFae : ∀ᵐ t ∂μ, F t < ∞ := by
    have h := ae_lt_top (hm.pow_const 2) hFint.ne
    filter_upwards [h] with t ht
    exact (ENNReal.pow_lt_top_iff.mp ht).resolve_right (by norm_num)
  have hEae : ∀ᵐ t ∂μ,
      fractionalEnergy s Set.univ Set.univ (fun x => u (t, x)) < ∞ :=
    ae_lt_top ((measurable_global_energy_sections s u hu)) hE.ne
  filter_upwards [hFae, hEae] with t ht he
  exact ⟨(memLp_iff_eLpNorm_of_ne_zero (by norm_num)).2 ht, he⟩

/-- Iterated spatial and temporal L² norms equal the L² norm on the product cylinder. -/
theorem mixedLpNorm_two_two_eq_prod (I : Set ℝ) (D : Set (Space d))
    (u : SpaceTime d → ℝ) (hu : Measurable u) :
    mixedLpNorm 2 2 I D u =
      eLpNorm u 2 ((volume : Measure (SpaceTime d)).restrict (I ×ˢ D)) := by
  let μ := (volume : Measure ℝ).restrict I
  let ν := (volume : Measure (Space d)).restrict D
  have hs (t : ℝ) : AEStronglyMeasurable (fun x => u (t, x)) ν := by
    exact (hu.comp (Measurable.prodMk measurable_const measurable_id)).aestronglyMeasurable
  have ht : AEStronglyMeasurable
      (fun t : ℝ => eLpNorm (fun x => u (t, x)) 2 ν) μ :=
    ((measurable_spatial_eLpNorm_two D u hu).aestronglyMeasurable).mono_measure
      Measure.restrict_le_self
  have hp : AEStronglyMeasurable u (μ.prod ν) := by
    exact hu.aestronglyMeasurable.mono_measure (by
      rw [← spacetime_restrict_eq_prod I D])
  have ho := eLpNorm_nnreal_pow_eq_lintegral (p := (2 : ℝ≥0))
    (by norm_num) ht
  have hi (t : ℝ) := eLpNorm_nnreal_pow_eq_lintegral (p := (2 : ℝ≥0))
    (by norm_num) (hs t)
  have hprod := eLpNorm_nnreal_pow_eq_lintegral (p := (2 : ℝ≥0))
    (by norm_num) hp
  norm_num at ho hi hprod
  apply ENNReal.rpow_left_injective (by norm_num : (2 : ℝ) ≠ 0)
  rw [mixedLpNorm, spacetime_restrict_eq_prod I D]
  change eLpNorm (fun t => eLpNorm (fun x => u (t, x)) 2 ν) 2 μ ^ (2 : ℝ) =
    eLpNorm u 2 (μ.prod ν) ^ (2 : ℝ)
  norm_num
  rw [ho, hprod]
  simp_rw [hi]
  exact (lintegral_prod _ (hu.eNorm.pow_const _).aemeasurable).symm

/-- Finite concrete space-time L² and integrated energy yield Hˢ sections a.e. -/
theorem ae_memHs_of_product_L2_and_energy (s : ℝ) (I : Set ℝ)
    (u : SpaceTime d → ℝ) (hu : Measurable u)
    (hL2 : eLpNorm u 2
      ((volume : Measure (SpaceTime d)).restrict (I ×ˢ Set.univ)) < ∞)
    (hE : (∫⁻ t in I,
      fractionalEnergy s Set.univ Set.univ (fun x => u (t, x))) < ∞) :
    ∀ᵐ t ∂(volume : Measure ℝ).restrict I,
      MemHs s (fun x => u (t, x)) := by
  apply ae_memHs_of_integrated_energy s I u hu
  · rw [mixedLpNorm_two_two_eq_prod I Set.univ u hu]
    exact hL2
  · exact hE

/-- The conjugate `2,2` mixed norms make a measurable forcing/test product
integrable on the actual space-time cylinder. -/
theorem integrableOn_mul_of_mixedLpNorm_two_two
    (I : Set ℝ) (D : Set (Space d))
    (f w : SpaceTime d → ℝ) (hf : Measurable f) (hw : Measurable w)
    (hfL2 : mixedLpNorm 2 2 I D f < ∞)
    (hwL2 : mixedLpNorm 2 2 I D w < ∞) :
    IntegrableOn (fun z => f z * w z) (I ×ˢ D) volume := by
  let μ := (volume : Measure (SpaceTime d)).restrict (I ×ˢ D)
  have hfm : MemLp f 2 μ := by
    rw [memLp_iff_eLpNorm_of_ne_zero (p := 2) (by norm_num)]
    rw [mixedLpNorm_two_two_eq_prod I D f hf] at hfL2
    exact hfL2
  have hwm : MemLp w 2 μ := by
    rw [memLp_iff_eLpNorm_of_ne_zero (p := 2) (by norm_num)]
    rw [mixedLpNorm_two_two_eq_prod I D w hw] at hwL2
    exact hwL2
  have hprod : MemLp (f * w) 1 μ := hfm.smul hwm
  exact (memLp_one_iff_integrable).mp hprod

/-- Finiteness of a nonzero Lᵖ norm of an extended-valued function forces its
values to be finite almost everywhere, also at `p = ∞`. -/
theorem ae_lt_top_of_ennreal_eLpNorm_lt_top {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (p : ℝ≥0∞) (hp : p ≠ 0) (F : α → ℝ≥0∞)
    (hF : eLpNorm F p μ < ∞) : ∀ᵐ t ∂μ, F t < ∞ := by
  have hm := aestronglyMeasurable_of_eLpNorm_ne_top hF.ne
  by_cases hpt : p = ∞
  · rw [hpt, eLpNorm_exponent_top hm] at hF
    have hle : ∀ᵐ t ∂μ, F t ≤ eLpNormEssSup F μ := by
      simpa only [eLpNormEssSup, eNorm_eq_self] using
        (ae_le_essSup (f := F) (μ := μ))
    exact hle.mono fun _ ht => ht.trans_lt hF
  · have hi := lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top hp hpt hF
    have ha := ae_lt_top' (hm.aemeasurable.pow_const p.toReal) (by
      simpa only [eNorm_eq_self] using hi.ne)
    exact ha.mono fun _ ht =>
      (ENNReal.rpow_lt_top_iff_of_pos (ENNReal.toReal_pos hp hpt)).mp ht

/-- A finite extended Lᵖ input can be represented by its real values without
changing the Lᵖ norm; no totalized top values are used as analytic values. -/
theorem eLpNorm_toReal_of_lt_top {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (p : ℝ≥0∞) (hp : p ≠ 0) (F : α → ℝ≥0∞)
    (hF : eLpNorm F p μ < ∞) :
    eLpNorm (fun t => (F t).toReal) p μ = eLpNorm F p μ := by
  have hm := aestronglyMeasurable_of_eLpNorm_ne_top hF.ne
  apply eLpNorm_congr_eNorm_ae hm.aemeasurable.ennreal_toReal.aestronglyMeasurable hm
  filter_upwards [ae_lt_top_of_ennreal_eLpNorm_lt_top μ p hp F hF] with t ht
  simp [Real.eNorm_toReal ht.ne]

/-- Repeated Hölder pairing for actual finite mixed conjugate inputs.
Both temporal and spatial exponents may be infinity. -/
theorem mixedLpNorm_holder (q Q r R : ℝ≥0∞)
    [ENNReal.HolderConjugate q Q] [ENNReal.HolderConjugate r R]
    (I : Set ℝ) (D : Set (Space d)) (f w : SpaceTime d → ℝ)
    (hf : Measurable f) (hw : Measurable w)
    (hfN : mixedLpNorm q r I D f < ∞) (hwN : mixedLpNorm Q R I D w < ∞) :
    (∫⁻ z in I ×ˢ D, ‖f z * w z‖ₑ) ≤
      mixedLpNorm q r I D f * mixedLpNorm Q R I D w := by
  let μ := (volume : Measure ℝ).restrict I
  let ν := (volume : Measure (Space d)).restrict D
  let F := fun t : ℝ => eLpNorm (fun x => f (t, x)) r ν
  let W := fun t : ℝ => eLpNorm (fun x => w (t, x)) R ν
  have hq : q ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one (ENNReal.HolderConjugate.one_le q Q))
  have hQ : Q ≠ 0 := ne_of_gt
    (lt_of_lt_of_le zero_lt_one (ENNReal.HolderConjugate.one_le Q q))
  have hFa := ae_lt_top_of_ennreal_eLpNorm_lt_top μ q hq F hfN
  have hWa := ae_lt_top_of_ennreal_eLpNorm_lt_top μ Q hQ W hwN
  have hFR := eLpNorm_toReal_of_lt_top μ q hq F hfN
  have hWR := eLpNorm_toReal_of_lt_top μ Q hQ W hwN
  have hreal : eLpNorm (fun t => (F t).toReal * (W t).toReal) 1 μ ≤
      eLpNorm F q μ * eLpNorm W Q μ := by
    rw [← hFR, ← hWR]
    exact eLpNorm_smul_le_mul_eLpNorm_of_pos (p := q) (q := Q) (r := 1)
      (φ := fun t => (F t).toReal) (f := fun t => (W t).toReal) zero_lt_one
  rw [spacetime_restrict_eq_prod I D,
    lintegral_prod (fun z => ‖f z * w z‖ₑ) (hf.mul hw).eNorm.aemeasurable]
  calc
    (∫⁻ t, ∫⁻ x, ‖f (t, x) * w (t, x)‖ₑ ∂ν ∂μ) ≤
        ∫⁻ t, F t * W t ∂μ := by
      apply lintegral_mono
      intro t
      exact lintegral_eNorm_le_eLpNorm_one.trans (mixedLpNorm_spatial_holder r R D f w t)
    _ = ∫⁻ t, ‖(F t).toReal * (W t).toReal‖ₑ ∂μ := by
      apply lintegral_congr_ae
      filter_upwards [hFa, hWa] with t ht hu
      simp [eNorm_mul, Real.eNorm_toReal ht.ne, Real.eNorm_toReal hu.ne]
    _ ≤ _ := lintegral_eNorm_le_eLpNorm_one.trans hreal

/-- Finite mixed conjugate norms make the measurable forcing/test product
integrable on the space-time cylinder. -/
theorem integrableOn_mul_of_mixedLpNorm (q Q r R : ℝ≥0∞)
    [ENNReal.HolderConjugate q Q] [ENNReal.HolderConjugate r R]
    (I : Set ℝ) (D : Set (Space d)) (f w : SpaceTime d → ℝ)
    (hf : Measurable f) (hw : Measurable w)
    (hfN : mixedLpNorm q r I D f < ∞) (hwN : mixedLpNorm Q R I D w < ∞) :
    IntegrableOn (fun z => f z * w z) (I ×ˢ D) volume := by
  refine ⟨(hf.mul hw).aestronglyMeasurable, ?_⟩
  exact (mixedLpNorm_holder q Q r R I D f w hf hw hfN hwN).trans_lt
    (ENNReal.mul_lt_top hfN hwN)

/-- The public mixed norm of a positive power of the absolute value.
This identity retains both infinite endpoints. -/
theorem mixedLpNorm_norm_rpow (q r : ℝ≥0∞) (a : ℝ) (ha : 0 < a)
    (I : Set ℝ) (D : Set (Space d)) (u : SpaceTime d → ℝ) (hu : Measurable u) :
    mixedLpNorm q r I D (fun z => ‖u z‖ ^ a) =
      mixedLpNorm (q * ENNReal.ofReal a) (r * ENNReal.ofReal a) I D u ^ a := by
  unfold mixedLpNorm
  have hs (t : ℝ) := eLpNorm_norm_rpow (fun x => u (t, x))
    (hu.comp (Measurable.prodMk measurable_const measurable_id)).aestronglyMeasurable
    (p := r) (μ := (volume : Measure (Space d)).restrict D) ha
  simp_rw [hs]
  simpa only [eNorm_eq_self] using eLpNorm_eNorm_rpow
    (fun t : ℝ => eLpNorm (fun x => u (t, x)) (r * ENNReal.ofReal a) (volume.restrict D))
    (measurable_spatial_eLpNorm _ D u hu).aestronglyMeasurable (p := q) ha

/-- Repeated Hölder for mixed products with any output exponents at least one. -/
theorem mixedLpNorm_mul_le (q₀ q₁ q r₀ r₁ r : ℝ≥0∞)
    [ENNReal.HolderTriple q₀ q₁ q] [ENNReal.HolderTriple r₀ r₁ r]
    (hq : 1 ≤ q) (hr : 1 ≤ r)
    (I : Set ℝ) (D : Set (Space d)) (f w : SpaceTime d → ℝ)
    (hf : Measurable f) (hw : Measurable w)
    (hfN : mixedLpNorm q₀ r₀ I D f < ∞) (hwN : mixedLpNorm q₁ r₁ I D w < ∞) :
    mixedLpNorm q r I D (fun z => f z * w z) ≤
      mixedLpNorm q₀ r₀ I D f * mixedLpNorm q₁ r₁ I D w := by
  let μ := (volume : Measure ℝ).restrict I
  let ν := (volume : Measure (Space d)).restrict D
  let F := fun t : ℝ => eLpNorm (fun x => f (t, x)) r₀ ν
  let W := fun t : ℝ => eLpNorm (fun x => w (t, x)) r₁ ν
  have hq₀ : q₀ ≠ 0 := ne_of_gt
    ((zero_lt_one.trans_le hq).trans_le (ENNReal.HolderTriple.le q₀ q₁ q))
  have hq₁ : q₁ ≠ 0 := ne_of_gt
    ((zero_lt_one.trans_le hq).trans_le (ENNReal.HolderTriple.le q₁ q₀ q))
  have hFa := ae_lt_top_of_ennreal_eLpNorm_lt_top μ q₀ hq₀ F hfN
  have hWa := ae_lt_top_of_ennreal_eLpNorm_lt_top μ q₁ hq₁ W hwN
  have hFR := eLpNorm_toReal_of_lt_top μ q₀ hq₀ F hfN
  have hWR := eLpNorm_toReal_of_lt_top μ q₁ hq₁ W hwN
  have hreal : eLpNorm (fun t => (F t).toReal * (W t).toReal) q μ ≤
      eLpNorm F q₀ μ * eLpNorm W q₁ μ := by
    rw [← hFR, ← hWR]
    exact eLpNorm_smul_le_mul_eLpNorm_of_pos
      (p := q₀) (q := q₁) (r := q)
      (φ := fun t => (F t).toReal) (f := fun t => (W t).toReal)
      (zero_lt_one.trans_le hq)
  refine le_trans (eLpNorm_mono_eNorm_ae
    (measurable_spatial_eLpNorm r D (fun z => f z * w z) (hf.mul hw)).aestronglyMeasurable
    (g := fun t => (F t).toReal * (W t).toReal) ?_) hreal
  filter_upwards [hFa, hWa] with t ht hu
  simp only [eNorm_eq_self, eNorm_mul, Real.eNorm_toReal ht.ne, Real.eNorm_toReal hu.ne]
  exact eLpNorm_smul_le_mul_eLpNorm_of_pos
    (p := r₀) (q := r₁) (r := r)
    (φ := fun x => f (t, x)) (f := fun x => w (t, x)) (zero_lt_one.trans_le hr)

/-- Mixed interpolation with the reciprocal exponent relations written as Hölder triples,
including the endpoint `q₀ = ∞`. -/
theorem mixedLpNorm_interpolation (q₀ q₁ q r₀ r₁ r : ℝ≥0∞)
    (a : ℝ) (ha : 0 < a) (ha1 : a < 1)
    [ENNReal.HolderTriple (q₀ / ENNReal.ofReal a) (q₁ / ENNReal.ofReal (1 - a)) q]
    [ENNReal.HolderTriple (r₀ / ENNReal.ofReal a) (r₁ / ENNReal.ofReal (1 - a)) r]
    (_hq₀ : 1 ≤ q₀) (_hq₁ : 1 ≤ q₁) (hq : 1 ≤ q)
    (_hr₀ : 1 ≤ r₀) (_hr₁ : 1 ≤ r₁) (hr : 1 ≤ r)
    (I : Set ℝ) (D : Set (Space d)) (u : SpaceTime d → ℝ) (hu : Measurable u)
    (hN₀ : mixedLpNorm q₀ r₀ I D u < ∞) (hN₁ : mixedLpNorm q₁ r₁ I D u < ∞) :
    mixedLpNorm q r I D u ≤
      mixedLpNorm q₀ r₀ I D u ^ a * mixedLpNorm q₁ r₁ I D u ^ (1 - a) := by
  have hb : 0 < 1 - a := sub_pos.mpr ha1
  have hpow (b : ℝ) (hb : 0 < b) (Q R : ℝ≥0∞) :
      mixedLpNorm (Q / ENNReal.ofReal b) (R / ENNReal.ofReal b) I D
        (fun z => ‖u z‖ ^ b) = mixedLpNorm Q R I D u ^ b := by
    rw [mixedLpNorm_norm_rpow _ _ b hb I D u hu]
    simp only [ENNReal.div_mul_cancel (ENNReal.ofReal_ne_zero_iff.mpr hb) ENNReal.ofReal_ne_top]
  have hmul := mixedLpNorm_mul_le
    (q₀ / ENNReal.ofReal a) (q₁ / ENNReal.ofReal (1 - a)) q
    (r₀ / ENNReal.ofReal a) (r₁ / ENNReal.ofReal (1 - a)) r hq hr I D
    (fun z => ‖u z‖ ^ a) (fun z => ‖u z‖ ^ (1 - a))
    (hu.norm.pow_const a) (hu.norm.pow_const (1 - a))
    (by rw [hpow a ha]; exact ENNReal.rpow_lt_top_of_nonneg ha.le hN₀.ne)
    (by rw [hpow (1 - a) hb]; exact ENNReal.rpow_lt_top_of_nonneg hb.le hN₁.ne)
  rw [hpow a ha, hpow (1 - a) hb] at hmul
  have heq : (fun z : SpaceTime d => ‖u z‖ ^ a * ‖u z‖ ^ (1 - a)) = fun z => ‖u z‖ := by
    funext z
    rw [← Real.rpow_add' (norm_nonneg _) (by ring_nf; exact one_ne_zero)]
    simp
  rw [heq] at hmul
  convert hmul using 1
  unfold mixedLpNorm
  congr 1
  funext t
  symm
  exact eLpNorm_norm _
    (hu.comp (Measurable.prodMk measurable_const measurable_id)).aestronglyMeasurable

end MathLeanDirichletHeatKernelBounds.Internal
