/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.ParabolicChangeOfVariables
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.MixedNorms

/-! Scaling of restricted Lebesgue norms under the spatial and parabolic affine maps. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open MeasureTheory Set
open scoped ENNReal

variable {d : ℕ}

/-- The Jacobian form of the spatial factor is the usual `R ^ (-d/p)`. -/
theorem spatialNormFactor_eq_rpow (p : ℝ≥0∞) (R : ℝ) (hR : 0 < R) :
    ENNReal.ofReal ((R ^ d)⁻¹) ^ invExponent p =
      ENNReal.ofReal (R ^ (-(d : ℝ) * invExponent p)) := by
  rw [ENNReal.ofReal_rpow_of_pos (inv_pos.mpr (pow_pos hR _))]
  congr 1
  rw [Real.rpow_mul hR.le, Real.rpow_neg hR.le, Real.rpow_natCast]

/-- The Jacobian form of the time factor is the usual `R ^ (-2s/q)`. -/
theorem timeNormFactor_eq_rpow (p : ℝ≥0∞) (R s : ℝ) (hR : 0 < R) :
    ENNReal.ofReal ((R ^ (2 * s))⁻¹) ^ invExponent p =
      ENNReal.ofReal (R ^ (-(2 * s) * invExponent p)) := by
  rw [ENNReal.ofReal_rpow_of_pos
    (inv_pos.mpr (Real.rpow_pos_of_pos hR _))]
  congr 1
  rw [Real.rpow_mul hR.le (-(2 * s)) (invExponent p),
    Real.rpow_neg hR.le]

/-- Spatial norm transport, valid also at exponent infinity. -/
theorem spatial_eLpNorm_affine (p : ℝ≥0∞) (D : Set (Space d))
    (hD : MeasurableSet D) (v : Space d → ℝ) (hv : Measurable v)
    (x₀ : Space d) (R : ℝ) (hR : 0 < R)
    (O : Space d ≃ₗᵢ[ℝ] Space d) :
    eLpNorm (fun x => v (spatialAffine x₀ R hR O x)) p
      ((volume : Measure (Space d)).restrict
        (spatialAffine x₀ R hR O ⁻¹' D)) =
      ENNReal.ofReal ((R ^ d)⁻¹) ^ invExponent p *
        eLpNorm v p ((volume : Measure (Space d)).restrict D) := by
  let S := spatialAffine x₀ R hR O
  let μ := (volume : Measure (Space d)).restrict (S ⁻¹' D)
  have hm : Measure.map S μ =
      ENNReal.ofReal ((R ^ d)⁻¹) •
        (volume : Measure (Space d)).restrict D :=
    spatialAffine_map_restrict x₀ R hR O D hD
  have hc : ENNReal.ofReal ((R ^ d)⁻¹) ≠ 0 := by
    exact ne_of_gt (ENNReal.ofReal_pos.mpr (inv_pos.mpr (pow_pos hR _)))
  calc
    eLpNorm (fun x => v (S x)) p μ = eLpNorm v p (Measure.map S μ) := by
      symm
      exact eLpNorm_map_measure hv.aestronglyMeasurable
        S.continuous.measurable.aemeasurable
    _ = eLpNorm v p (ENNReal.ofReal ((R ^ d)⁻¹) •
          (volume : Measure (Space d)).restrict D) := by rw [hm]
    _ = _ := by
      rw [eLpNorm_smul_measure_of_ne_zero hc]
      simp [invExponent, smul_eq_mul, one_div]

/-- Spatial Lp scaling of the amplitude-normalized representative. -/
theorem spatial_eLpNorm_rescaled_data (p : ℝ≥0∞) (D : Set (Space d))
    (hD : MeasurableSet D) (v : Space d → ℝ) (hv : Measurable v)
    (x₀ : Space d) (R a : ℝ) (hR : 0 < R) (ha : 0 < a)
    (O : Space d ≃ₗᵢ[ℝ] Space d) :
    eLpNorm (fun x => a⁻¹ * v (spatialAffine x₀ R hR O x)) p
      ((volume : Measure (Space d)).restrict
        (spatialAffine x₀ R hR O ⁻¹' D)) =
      ENNReal.ofReal a⁻¹ *
        ENNReal.ofReal ((R ^ d)⁻¹) ^ invExponent p *
        eLpNorm v p ((volume : Measure (Space d)).restrict D) := by
  have hsm := eLpNorm_const_smul a⁻¹
    (fun x => v (spatialAffine x₀ R hR O x)) p
    ((volume : Measure (Space d)).restrict (spatialAffine x₀ R hR O ⁻¹' D))
  change eLpNorm (a⁻¹ • (fun x => v (spatialAffine x₀ R hR O x))) p
    ((volume : Measure (Space d)).restrict (spatialAffine x₀ R hR O ⁻¹' D)) = _
  rw [hsm, spatial_eLpNorm_affine p D hD v hv x₀ R hR O,
    Real.eNorm_eq_ofReal (inv_nonneg.mpr ha.le)]
  ac_rfl

/-- C5 spatial scaling in exponent form, including `p = ∞`. -/
theorem spatial_eLpNorm_rescaled_data_rpow (p : ℝ≥0∞)
    (D : Set (Space d)) (hD : MeasurableSet D)
    (v : Space d → ℝ) (hv : Measurable v)
    (x₀ : Space d) (R a : ℝ) (hR : 0 < R) (ha : 0 < a)
    (O : Space d ≃ₗᵢ[ℝ] Space d) :
    eLpNorm (fun x => a⁻¹ * v (spatialAffine x₀ R hR O x)) p
      ((volume : Measure (Space d)).restrict
        (spatialAffine x₀ R hR O ⁻¹' D)) =
      ENNReal.ofReal a⁻¹ *
        ENNReal.ofReal (R ^ (-(d : ℝ) * invExponent p)) *
        eLpNorm v p ((volume : Measure (Space d)).restrict D) := by
  rw [spatial_eLpNorm_rescaled_data p D hD v hv x₀ R a hR ha O,
    spatialNormFactor_eq_rpow p R hR]

/-- Temporal norm transport, valid also at exponent infinity. -/
theorem time_eLpNorm_affine (p : ℝ≥0∞) (I : Set ℝ)
    (hI : MeasurableSet I) (F : ℝ → ℝ≥0∞) (hF : Measurable F)
    (t₀ R s : ℝ) (hR : 0 < R) :
    eLpNorm (fun t => F (timeAffine t₀ R s hR t)) p
      ((volume : Measure ℝ).restrict (timeAffine t₀ R s hR ⁻¹' I)) =
      ENNReal.ofReal ((R ^ (2 * s))⁻¹) ^ invExponent p *
        eLpNorm F p ((volume : Measure ℝ).restrict I) := by
  let T := timeAffine t₀ R s hR
  let μ := (volume : Measure ℝ).restrict (T ⁻¹' I)
  have hm : Measure.map T μ =
      ENNReal.ofReal ((R ^ (2 * s))⁻¹) • (volume : Measure ℝ).restrict I :=
    timeAffine_map_restrict t₀ R s hR I hI
  have hc : ENNReal.ofReal ((R ^ (2 * s))⁻¹) ≠ 0 := by
    exact ne_of_gt (ENNReal.ofReal_pos.mpr
      (inv_pos.mpr (Real.rpow_pos_of_pos hR _)))
  calc
    eLpNorm (fun t => F (T t)) p μ = eLpNorm F p (Measure.map T μ) := by
      symm
      exact eLpNorm_map_measure hF.aestronglyMeasurable
        T.continuous.measurable.aemeasurable
    _ = eLpNorm F p (ENNReal.ofReal ((R ^ (2 * s))⁻¹) •
          (volume : Measure ℝ).restrict I) := by rw [hm]
    _ = _ := by
      rw [eLpNorm_smul_measure_of_ne_zero hc]
      simp [invExponent, smul_eq_mul, one_div]

/-- The two Jacobians factor separately in the mixed norm. -/
theorem mixedLpNorm_affine (q r : ℝ≥0∞) (I : Set ℝ)
    (D : Set (Space d)) (hI : MeasurableSet I) (hD : MeasurableSet D)
    (u : SpaceTime d → ℝ) (hu : Measurable u)
    (t₀ : ℝ) (x₀ : Space d) (R s : ℝ) (hR : 0 < R)
    (O : Space d ≃ₗᵢ[ℝ] Space d) :
    mixedLpNorm q r (timeAffine t₀ R s hR ⁻¹' I)
      (spatialAffine x₀ R hR O ⁻¹' D)
      (fun z => u (timeAffine t₀ R s hR z.1, spatialAffine x₀ R hR O z.2)) =
      (ENNReal.ofReal ((R ^ (2 * s))⁻¹) ^ invExponent q *
        ENNReal.ofReal ((R ^ d)⁻¹) ^ invExponent r) *
        mixedLpNorm q r I D u := by
  let F : ℝ → ℝ≥0∞ := fun t =>
    eLpNorm (fun x => u (t, x)) r ((volume : Measure (Space d)).restrict D)
  have hF : Measurable F := measurable_spatial_eLpNorm r D u hu
  have hFc : Measurable (fun t => F (timeAffine t₀ R s hR t)) :=
    hF.comp (timeAffine t₀ R s hR).continuous.measurable
  have hinner (t : ℝ) :
      eLpNorm (fun x => u (timeAffine t₀ R s hR t,
        spatialAffine x₀ R hR O x)) r
        ((volume : Measure (Space d)).restrict
          (spatialAffine x₀ R hR O ⁻¹' D)) =
        ENNReal.ofReal ((R ^ d)⁻¹) ^ invExponent r *
          F (timeAffine t₀ R s hR t) := by
    exact spatial_eLpNorm_affine r D hD
      (fun x => u (timeAffine t₀ R s hR t, x))
      (hu.comp (by fun_prop)) x₀ R hR O
  unfold mixedLpNorm
  simp_rw [hinner]
  rw [eLpNorm_ennreal_const_mul
    ((volume : Measure ℝ).restrict (timeAffine t₀ R s hR ⁻¹' I)) q
    (ENNReal.ofReal ((R ^ d)⁻¹) ^ invExponent r)]
  · rw [time_eLpNorm_affine q I hI F hF t₀ R s hR]
    simp only [F]
    ac_rfl
  · finiteness
  · exact hFc.aestronglyMeasurable

/-- The rescaled forcing has its amplitude and both Jacobian factors. -/
theorem mixedLpNorm_rescaled_forcing (q r : ℝ≥0∞) (I : Set ℝ)
    (D : Set (Space d)) (hI : MeasurableSet I) (hD : MeasurableSet D)
    (f : SpaceTime d → ℝ) (hf : Measurable f)
    (t₀ : ℝ) (x₀ : Space d) (R s a : ℝ)
    (hR : 0 < R) (ha : 0 < a)
    (O : Space d ≃ₗᵢ[ℝ] Space d) :
    mixedLpNorm q r (timeAffine t₀ R s hR ⁻¹' I)
      (spatialAffine x₀ R hR O ⁻¹' D)
      (fun z => (R ^ (2 * s) / a) *
        f (timeAffine t₀ R s hR z.1, spatialAffine x₀ R hR O z.2)) =
      ENNReal.ofReal (R ^ (2 * s) / a) *
        (ENNReal.ofReal ((R ^ (2 * s))⁻¹) ^ invExponent q *
          ENNReal.ofReal ((R ^ d)⁻¹) ^ invExponent r) *
        mixedLpNorm q r I D f := by
  have hm : Measurable (fun z : SpaceTime d =>
      f (timeAffine t₀ R s hR z.1, spatialAffine x₀ R hR O z.2)) := by
    apply hf.comp
    fun_prop
  rw [mixedLpNorm_smul q r (timeAffine t₀ R s hR ⁻¹' I)
    (spatialAffine x₀ R hR O ⁻¹' D) (R ^ (2 * s) / a)
    (fun z => f (timeAffine t₀ R s hR z.1, spatialAffine x₀ R hR O z.2))
    hm]
  rw [mixedLpNorm_affine q r I D hI hD f hf t₀ x₀ R s hR O]
  rw [Real.eNorm_eq_ofReal (div_nonneg (Real.rpow_pos_of_pos hR _).le ha.le)]
  ac_rfl

/-- Scaling of the unforced data with amplitude `a⁻¹`. -/
theorem mixedLpNorm_rescaled_data (q r : ℝ≥0∞) (I : Set ℝ)
    (D : Set (Space d)) (hI : MeasurableSet I) (hD : MeasurableSet D)
    (u : SpaceTime d → ℝ) (hu : Measurable u)
    (t₀ : ℝ) (x₀ : Space d) (R s a : ℝ)
    (hR : 0 < R) (ha : 0 < a)
    (O : Space d ≃ₗᵢ[ℝ] Space d) :
    mixedLpNorm q r (timeAffine t₀ R s hR ⁻¹' I)
      (spatialAffine x₀ R hR O ⁻¹' D)
      (fun z => a⁻¹ *
        u (timeAffine t₀ R s hR z.1, spatialAffine x₀ R hR O z.2)) =
      ENNReal.ofReal a⁻¹ *
        (ENNReal.ofReal ((R ^ (2 * s))⁻¹) ^ invExponent q *
          ENNReal.ofReal ((R ^ d)⁻¹) ^ invExponent r) *
        mixedLpNorm q r I D u := by
  have hm : Measurable (fun z : SpaceTime d =>
      u (timeAffine t₀ R s hR z.1, spatialAffine x₀ R hR O z.2)) := by
    apply hu.comp
    fun_prop
  rw [mixedLpNorm_smul q r (timeAffine t₀ R s hR ⁻¹' I)
    (spatialAffine x₀ R hR O ⁻¹' D) a⁻¹
    (fun z => u (timeAffine t₀ R s hR z.1, spatialAffine x₀ R hR O z.2)) hm]
  rw [mixedLpNorm_affine q r I D hI hD u hu t₀ x₀ R s hR O]
  rw [Real.eNorm_eq_ofReal (inv_nonneg.mpr ha.le)]
  ac_rfl

/-- C5 mixed data scaling, with the infinite-exponent reciprocal convention. -/
theorem mixedLpNorm_rescaled_data_rpow (q r : ℝ≥0∞) (I : Set ℝ)
    (D : Set (Space d)) (hI : MeasurableSet I) (hD : MeasurableSet D)
    (u : SpaceTime d → ℝ) (hu : Measurable u)
    (t₀ : ℝ) (x₀ : Space d) (R s a : ℝ)
    (hR : 0 < R) (ha : 0 < a)
    (O : Space d ≃ₗᵢ[ℝ] Space d) :
    mixedLpNorm q r (timeAffine t₀ R s hR ⁻¹' I)
      (spatialAffine x₀ R hR O ⁻¹' D)
      (fun z => a⁻¹ *
        u (timeAffine t₀ R s hR z.1, spatialAffine x₀ R hR O z.2)) =
      ENNReal.ofReal a⁻¹ *
        (ENNReal.ofReal (R ^ (-(2 * s) * invExponent q)) *
          ENNReal.ofReal (R ^ (-(d : ℝ) * invExponent r))) *
        mixedLpNorm q r I D u := by
  rw [mixedLpNorm_rescaled_data q r I D hI hD u hu t₀ x₀ R s a hR ha O,
    timeNormFactor_eq_rpow q R s hR,
    spatialNormFactor_eq_rpow r R hR]

/-- C5 forcing scaling, with either mixed exponent allowed to be infinite. -/
theorem mixedLpNorm_rescaled_forcing_rpow (q r : ℝ≥0∞) (I : Set ℝ)
    (D : Set (Space d)) (hI : MeasurableSet I) (hD : MeasurableSet D)
    (f : SpaceTime d → ℝ) (hf : Measurable f)
    (t₀ : ℝ) (x₀ : Space d) (R s a : ℝ)
    (hR : 0 < R) (ha : 0 < a)
    (O : Space d ≃ₗᵢ[ℝ] Space d) :
    mixedLpNorm q r (timeAffine t₀ R s hR ⁻¹' I)
      (spatialAffine x₀ R hR O ⁻¹' D)
      (fun z => (R ^ (2 * s) / a) *
        f (timeAffine t₀ R s hR z.1, spatialAffine x₀ R hR O z.2)) =
      ENNReal.ofReal (R ^ (2 * s) / a) *
        (ENNReal.ofReal (R ^ (-(2 * s) * invExponent q)) *
          ENNReal.ofReal (R ^ (-(d : ℝ) * invExponent r))) *
        mixedLpNorm q r I D f := by
  rw [mixedLpNorm_rescaled_forcing q r I D hI hD f hf t₀ x₀ R s a hR ha O,
    timeNormFactor_eq_rpow q R s hR,
    spatialNormFactor_eq_rpow r R hR]

/-- The forcing scaling factor for the actual a.e. representative at unit amplitude. -/
theorem mixedLpNorm_rescaled_forcing_of_aestronglyMeasurable (q r : ℝ≥0∞) {I : Set ℝ}
    {D : Set (Space d)} (hI : MeasurableSet I) (hD : MeasurableSet D)
    {f : SpaceTime d → ℝ} (hf : AEStronglyMeasurable f (volume.restrict (I ×ˢ D)))
    (t₀ : ℝ) (x₀ : Space d) {R s : ℝ} (hR : 0 < R)
    (O : Space d ≃ₗᵢ[ℝ] Space d) :
    mixedLpNorm q r (timeAffine t₀ R s hR ⁻¹' I) (spatialAffine x₀ R hR O ⁻¹' D)
      (fun z => R ^ (2 * s) * f (spacetimeAffine t₀ x₀ R s hR O z)) =
      ENNReal.ofReal (R ^ (2 * s - 2 * s * invExponent q - (d : ℝ) * invExponent r)) *
        mixedLpNorm q r I D f := by
  let T := timeAffine t₀ R s hR
  let S := spatialAffine x₀ R hR O
  let P := spacetimeAffine t₀ x₀ R s hR O
  let fm := hf.mk f
  have hpre : P ⁻¹' (I ×ˢ D) = (T ⁻¹' I) ×ˢ (S ⁻¹' D) := by
    ext ⟨t, x⟩
    rfl
  have hfPull := spacetimeAffine_ae_pull t₀ x₀ R s hR O (I ×ˢ D) hf.ae_eq_mk
  change (fun z => f (P z)) =ᵐ[volume.restrict (P ⁻¹' (I ×ˢ D))] (fun z => fm (P z)) at hfPull
  rw [hpre] at hfPull
  have hScale := mixedLpNorm_rescaled_forcing_rpow q r I D hI hD fm hf.measurable_mk
    t₀ x₀ R s 1 hR (by norm_num) O
  have hFactor :
      ENNReal.ofReal (R ^ (2 * s)) *
        (ENNReal.ofReal (R ^ (-(2 * s) * invExponent q)) *
          ENNReal.ofReal (R ^ (-(d : ℝ) * invExponent r))) =
        ENNReal.ofReal (R ^ (2 * s - 2 * s * invExponent q - (d : ℝ) * invExponent r)) := by
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hR.le _),
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hR.le _), ← Real.rpow_add hR, ← Real.rpow_add hR]
    apply congrArg ENNReal.ofReal
    apply congrArg (fun a : ℝ => R ^ a)
    ring
  have hfNorm : mixedLpNorm q r I D fm = mixedLpNorm q r I D f :=
    (mixedLpNorm_congr_ae q r I D hf.ae_eq_mk).symm
  calc
    _ = mixedLpNorm q r (T ⁻¹' I) (S ⁻¹' D) (fun z => R ^ (2 * s) * fm (P z)) := by
      apply mixedLpNorm_congr_ae
      filter_upwards [hfPull] with z hz
      exact congrArg (R ^ (2 * s) * ·) hz
    _ = _ := by
      change mixedLpNorm q r (T ⁻¹' I) (S ⁻¹' D) (fun z => R ^ (2 * s) * fm (T z.1, S z.2)) = _
      simpa only [div_one, hFactor, hfNorm] using hScale

/-- The first summand of the public parabolic Hölder norm. -/
def parabolicSupNorm (A : Set (SpaceTime d)) (u : SpaceTime d → ℝ) : ℝ≥0∞ :=
  ⨆ z : A, ENNReal.ofReal |u z|

/-- The second summand of the public parabolic Hölder norm. -/
def parabolicHolderSeminorm (s β : ℝ) (A : Set (SpaceTime d))
    (u : SpaceTime d → ℝ) : ℝ≥0∞ :=
  ⨆ z : A, ⨆ w : A, ENNReal.ofReal
    (|u z - u w| / (|z.val.1 - w.val.1| ^ (β / (2 * s)) +
      ‖z.val.2 - w.val.2‖ ^ β))

theorem parabolicHolderNorm_eq_sup_add_seminorm (s β : ℝ)
    (A : Set (SpaceTime d)) (u : SpaceTime d → ℝ) :
    parabolicHolderNorm s β A u =
      parabolicSupNorm A u + parabolicHolderSeminorm s β A u := rfl

theorem parabolicSupNorm_rescale (A : Set (SpaceTime d))
    (u : SpaceTime d → ℝ) (t₀ : ℝ) (x₀ : Space d)
    (R s a : ℝ) (hR : 0 < R) (ha : 0 < a)
    (O : Space d ≃ₗᵢ[ℝ] Space d) :
    parabolicSupNorm (spacetimeAffine t₀ x₀ R s hR O ⁻¹' A)
      (fun z => a⁻¹ * u (spacetimeAffine t₀ x₀ R s hR O z)) =
      ENNReal.ofReal a⁻¹ * parabolicSupNorm A u := by
  let P := spacetimeAffine t₀ x₀ R s hR O
  have hpoint (z : P ⁻¹' A) :
      ENNReal.ofReal |a⁻¹ * u (P z)| =
        ENNReal.ofReal a⁻¹ * ENNReal.ofReal |u (P z)| := by
    rw [abs_mul, abs_of_pos (inv_pos.mpr ha)]
    exact ENNReal.ofReal_mul (inv_nonneg.mpr ha.le)
  change (⨆ z : P ⁻¹' A, ENNReal.ofReal |a⁻¹ * u (P z)|) =
    ENNReal.ofReal a⁻¹ * (⨆ z : A, ENNReal.ofReal |u z|)
  simp_rw [hpoint]
  rw [← ENNReal.mul_iSup]
  congr 1
  apply le_antisymm
  · apply iSup_le
    intro z
    exact le_iSup_of_le ⟨P z, z.property⟩ le_rfl
  · apply iSup_le
    intro z
    let w : P ⁻¹' A := ⟨P.symm z, by simp⟩
    have hw : P w = z := P.apply_symm_apply z.val
    exact le_iSup_of_le w (by simp only [hw, le_refl])

/-- Both terms of the parabolic Hölder denominator have degree `β`. -/
theorem parabolicHolderDenom_affine (β s : ℝ) (hs : 0 < s)
    (z w : SpaceTime d) (t₀ : ℝ) (x₀ : Space d)
    (R : ℝ) (hR : 0 < R)
    (O : Space d ≃ₗᵢ[ℝ] Space d) :
    |(spacetimeAffine t₀ x₀ R s hR O z).1 -
      (spacetimeAffine t₀ x₀ R s hR O w).1| ^ (β / (2 * s)) +
      ‖(spacetimeAffine t₀ x₀ R s hR O z).2 -
        (spacetimeAffine t₀ x₀ R s hR O w).2‖ ^ β =
      R ^ β * (|z.1 - w.1| ^ (β / (2 * s)) + ‖z.2 - w.2‖ ^ β) := by
  have htime : |(spacetimeAffine t₀ x₀ R s hR O z).1 -
      (spacetimeAffine t₀ x₀ R s hR O w).1| =
      R ^ (2 * s) * |z.1 - w.1| := by
    change |(t₀ + R ^ (2 * s) * z.1) -
      (t₀ + R ^ (2 * s) * w.1)| = _
    rw [add_sub_add_left_eq_sub, ← mul_sub, abs_mul,
      abs_of_pos (Real.rpow_pos_of_pos hR _)]
  have hspace : ‖(spacetimeAffine t₀ x₀ R s hR O z).2 -
      (spacetimeAffine t₀ x₀ R s hR O w).2‖ =
      R * ‖z.2 - w.2‖ := by
    change ‖spatialAffine x₀ R hR O z.2 - spatialAffine x₀ R hR O w.2‖ = _
    rw [← dist_eq_norm, ← dist_eq_norm,
      spatialAffine_dist x₀ R hR O z.2 w.2]
  rw [htime, hspace, Real.mul_rpow (Real.rpow_pos_of_pos hR _).le (abs_nonneg _),
    Real.mul_rpow hR.le (norm_nonneg _), ← Real.rpow_mul hR.le]
  have hs0 : (2 * s) ≠ 0 := by positivity
  rw [mul_div_cancel₀ β hs0]
  ring

/-- The quotient formula includes coincident points, where both divisions are zero. -/
theorem parabolicHolderQuotient_rescale (β s : ℝ) (hs : 0 < s)
    (u : SpaceTime d → ℝ) (z w : SpaceTime d)
    (t₀ : ℝ) (x₀ : Space d) (R a : ℝ)
    (hR : 0 < R) (ha : 0 < a)
    (O : Space d ≃ₗᵢ[ℝ] Space d) :
    ENNReal.ofReal
      (|a⁻¹ * u (spacetimeAffine t₀ x₀ R s hR O z) -
          a⁻¹ * u (spacetimeAffine t₀ x₀ R s hR O w)| /
        (|z.1 - w.1| ^ (β / (2 * s)) + ‖z.2 - w.2‖ ^ β)) =
      (ENNReal.ofReal a⁻¹ * ENNReal.ofReal (R ^ β)) *
      ENNReal.ofReal
        (|u (spacetimeAffine t₀ x₀ R s hR O z) -
            u (spacetimeAffine t₀ x₀ R s hR O w)| /
          (|(spacetimeAffine t₀ x₀ R s hR O z).1 -
              (spacetimeAffine t₀ x₀ R s hR O w).1| ^ (β / (2 * s)) +
            ‖(spacetimeAffine t₀ x₀ R s hR O z).2 -
              (spacetimeAffine t₀ x₀ R s hR O w).2‖ ^ β)) := by
  let N := |u (spacetimeAffine t₀ x₀ R s hR O z) -
    u (spacetimeAffine t₀ x₀ R s hR O w)|
  let D := |z.1 - w.1| ^ (β / (2 * s)) + ‖z.2 - w.2‖ ^ β
  have hk : R ^ β ≠ 0 := (Real.rpow_pos_of_pos hR β).ne'
  have hD : |(spacetimeAffine t₀ x₀ R s hR O z).1 -
        (spacetimeAffine t₀ x₀ R s hR O w).1| ^ (β / (2 * s)) +
      ‖(spacetimeAffine t₀ x₀ R s hR O z).2 -
        (spacetimeAffine t₀ x₀ R s hR O w).2‖ ^ β = R ^ β * D :=
    parabolicHolderDenom_affine β s hs z w t₀ x₀ R hR O
  rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr ha), hD]
  change ENNReal.ofReal (a⁻¹ * N / D) =
    (ENNReal.ofReal a⁻¹ * ENNReal.ofReal (R ^ β)) *
      ENNReal.ofReal (N / (R ^ β * D))
  have hq : a⁻¹ * N / D = (a⁻¹ * R ^ β) * (N / (R ^ β * D)) := by
    by_cases hD0 : D = 0
    · simp [hD0]
    · field_simp
  rw [hq, ← ENNReal.ofReal_mul (inv_nonneg.mpr ha.le),
    ENNReal.ofReal_mul (mul_nonneg (inv_nonneg.mpr ha.le)
      (Real.rpow_pos_of_pos hR _).le)]

private theorem iSup_affine_preimage {α : Type*} [CompleteLattice α]
    (A : Set (SpaceTime d)) (P : SpaceTime d ≃ₜ SpaceTime d) (F : A → α) :
    (⨆ z : P ⁻¹' A, F ⟨P z, z.property⟩) = ⨆ y : A, F y := by
  apply le_antisymm
  · apply iSup_le
    intro z
    exact le_iSup_of_le ⟨P z, z.property⟩ le_rfl
  · apply iSup_le
    intro y
    let z : P ⁻¹' A := ⟨P.symm y, by simp⟩
    have hz : (⟨P z, z.property⟩ : A) = y :=
      Subtype.ext (P.apply_symm_apply y.val)
    exact le_iSup_of_le z (by rw [hz])

/-- The public parabolic Hölder seminorm scales with degree `β`. -/
theorem parabolicHolderSeminorm_rescale (β s : ℝ) (hs : 0 < s)
    (A : Set (SpaceTime d)) (u : SpaceTime d → ℝ)
    (t₀ : ℝ) (x₀ : Space d) (R a : ℝ)
    (hR : 0 < R) (ha : 0 < a)
    (O : Space d ≃ₗᵢ[ℝ] Space d) :
    parabolicHolderSeminorm s β
      (spacetimeAffine t₀ x₀ R s hR O ⁻¹' A)
      (fun z => a⁻¹ * u (spacetimeAffine t₀ x₀ R s hR O z)) =
      (ENNReal.ofReal a⁻¹ * ENNReal.ofReal (R ^ β)) *
        parabolicHolderSeminorm s β A u := by
  let P := spacetimeAffine t₀ x₀ R s hR O
  let K := ENNReal.ofReal a⁻¹ * ENNReal.ofReal (R ^ β)
  let Q (z w : A) : ℝ≥0∞ := ENNReal.ofReal
    (|u z - u w| /
      (|z.val.1 - w.val.1| ^ (β / (2 * s)) +
        ‖z.val.2 - w.val.2‖ ^ β))
  change (⨆ z : P ⁻¹' A, ⨆ w : P ⁻¹' A,
      ENNReal.ofReal
        (|a⁻¹ * u (P z) - a⁻¹ * u (P w)| /
          (|z.val.1 - w.val.1| ^ (β / (2 * s)) +
            ‖z.val.2 - w.val.2‖ ^ β))) =
      K * (⨆ z : A, ⨆ w : A, Q z w)
  have hp (z w : P ⁻¹' A) :
      ENNReal.ofReal
        (|a⁻¹ * u (P z) - a⁻¹ * u (P w)| /
          (|z.val.1 - w.val.1| ^ (β / (2 * s)) +
            ‖z.val.2 - w.val.2‖ ^ β)) =
      K * Q ⟨P z, z.property⟩ ⟨P w, w.property⟩ :=
    parabolicHolderQuotient_rescale β s hs u z w t₀ x₀ R a hR ha O
  simp_rw [hp]
  simp_rw [← ENNReal.mul_iSup]
  congr 1
  have hinner (z : P ⁻¹' A) :
      (⨆ w : P ⁻¹' A, Q ⟨P z, z.property⟩ ⟨P w, w.property⟩) =
        ⨆ w : A, Q ⟨P z, z.property⟩ w :=
    iSup_affine_preimage A P _
  simp_rw [hinner]
  exact iSup_affine_preimage A P (fun z => ⨆ w : A, Q z w)

/-- The two summands of the public norm have different scaling factors. -/
theorem parabolicHolderNorm_rescale (β s : ℝ) (hs : 0 < s)
    (A : Set (SpaceTime d)) (u : SpaceTime d → ℝ)
    (t₀ : ℝ) (x₀ : Space d) (R a : ℝ)
    (hR : 0 < R) (ha : 0 < a)
    (O : Space d ≃ₗᵢ[ℝ] Space d) :
    parabolicHolderNorm s β
      (spacetimeAffine t₀ x₀ R s hR O ⁻¹' A)
      (fun z => a⁻¹ * u (spacetimeAffine t₀ x₀ R s hR O z)) =
      ENNReal.ofReal a⁻¹ * parabolicSupNorm A u +
        (ENNReal.ofReal a⁻¹ * ENNReal.ofReal (R ^ β)) *
          parabolicHolderSeminorm s β A u := by
  rw [parabolicHolderNorm_eq_sup_add_seminorm,
    parabolicSupNorm_rescale A u t₀ x₀ R s a hR ha O,
    parabolicHolderSeminorm_rescale β s hs A u t₀ x₀ R a hR ha O]

end MathLeanDirichletHeatKernelBounds.Internal
