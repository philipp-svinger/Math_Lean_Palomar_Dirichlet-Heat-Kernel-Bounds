/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.BoundedSpatialCampanatoRepresentative
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.ParabolicChangeOfVariables
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Physical-radius transport of the bounded spatial Campanato representative.
This is a purely analytic adapter; no equation or minimization is assumed.
-/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open MeasureTheory Set Metric
open scoped ENNReal Topology

private theorem physicalSpatial_average_affine {d : ℕ}
    (x₀ : Space d) (R : ℝ) (hR : 0 < R)
    (O : Space d ≃ₗᵢ[ℝ] Space d) (A : Set (Space d))
    (hA : MeasurableSet A) (f : Space d → ℝ) (hf : Measurable f) :
    (⨍ z in spatialAffine x₀ R hR O ⁻¹' A,
      f (spatialAffine x₀ R hR O z) ∂volume) =
      ⨍ y in A, f y ∂volume := by
  have hJ : (R ^ d)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero _ hR.ne')
  rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul,
    spatialAffine_integral_restrict x₀ R hR O A hA f hf]
  have hvol : (volume : Measure (Space d)).real
      (spatialAffine x₀ R hR O ⁻¹' A) =
      (R ^ d)⁻¹ * (volume : Measure (Space d)).real A := by
    rw [measureReal_def, spatialAffine_volume_preimage x₀ R hR O A hA,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal
        (inv_nonneg.mpr (pow_nonneg hR.le _))]
    rfl
  rw [hvol, mul_inv_rev]
  calc
    ((volume : Measure (Space d)).real A)⁻¹ * ((R ^ d)⁻¹)⁻¹ *
        ((R ^ d)⁻¹ * ∫ y in A, f y ∂volume) =
      ((volume : Measure (Space d)).real A)⁻¹ *
        (((R ^ d)⁻¹)⁻¹ * (R ^ d)⁻¹) * ∫ y in A, f y ∂volume := by ring
    _ = _ := by rw [inv_mul_cancel₀ hJ, mul_one]

private theorem physicalSpatial_oscillation_affine {d : ℕ}
    (x₀ : Space d) (R : ℝ) (hR : 0 < R)
    (O : Space d ≃ₗᵢ[ℝ] Space d) (x : Space d) (r : ℝ)
    (f : Space d → ℝ) (hf : Measurable f) :
    (∫ z in ball x r,
      |f (spatialAffine x₀ R hR O z) -
        (⨍ w in ball x r, f (spatialAffine x₀ R hR O w) ∂volume)| ∂volume) =
      (R ^ d)⁻¹ * (∫ y in ball (spatialAffine x₀ R hR O x) (R * r),
        |f y - (⨍ w in ball (spatialAffine x₀ R hR O x) (R * r),
          f w ∂volume)| ∂volume) := by
  have hp := spatialAffine_preimage_ball x₀ R hR O x r
  have ha := physicalSpatial_average_affine x₀ R hR O
    (ball (spatialAffine x₀ R hR O x) (R * r)) measurableSet_ball f hf
  rw [hp] at ha
  rw [ha]
  have hi := spatialAffine_integral_restrict x₀ R hR O
    (ball (spatialAffine x₀ R hR O x) (R * r)) measurableSet_ball
    (fun y => |f y - (⨍ w in ball (spatialAffine x₀ R hR O x) (R * r),
      f w ∂volume)|) (by simpa only [Real.norm_eq_abs, Pi.sub_apply] using
        (hf.sub measurable_const).norm)
  rw [hp] at hi
  exact hi

private theorem physicalSpatial_budget_scale {d : ℕ}
    (R r β M : ℝ) (hR : 0 < R) (hr : 0 < r) :
    (R ^ d)⁻¹ * (M * (R * r) ^ ((d : ℝ) + β)) =
      (M * R ^ β) * r ^ ((d : ℝ) + β) := by
  rw [Real.mul_rpow hR.le hr.le, Real.rpow_add hR, Real.rpow_natCast]
  field_simp [pow_ne_zero d hR.ne']

private theorem physicalSpatial_holder_coefficient
    (C P M q : ℝ) (hC : 0 ≤ C) (hP : 0 < P)
    (hM : 0 ≤ M) (hq : 0 ≤ q) :
    C * (1 + M * P) * (q / P) ≤
      (C * (1 + P⁻¹)) * (1 + M) * q := by
  have heq : C * (1 + M * P) * (q / P) = C * (P⁻¹ + M) * q := by
    field_simp [hP.ne']
  rw [heq]
  have hcoeff : P⁻¹ + M ≤ (1 + P⁻¹) * (1 + M) := by
    have hprod : 0 ≤ P⁻¹ * M := mul_nonneg (inv_nonneg.mpr hP.le) hM
    nlinarith only [hprod]
  calc
    C * (P⁻¹ + M) * q ≤ C * ((1 + P⁻¹) * (1 + M)) * q :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcoeff hC) hq
    _ = _ := by ring

/-- On a physical ball, bounded L¹ Campanato data produce a continuous AE
representative on the concentric quarter ball. The constant is selected before
the center, measurable function, and oscillation budget. -/
theorem bounded_spatial_campanato_holder_representative_physical
    {d : ℕ} (hd : 0 < d) (β : ℝ) (hβ : 0 < β) (hβone : β < 1)
    (R : ℝ) (hR : 0 < R) (r₀ : ℝ) (hr₀ : 0 < r₀)
    (hr₀le : r₀ ≤ R / 4) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (x₀ : Space d) (f : Space d → ℝ), Measurable f →
        IntegrableOn f (ball x₀ R) volume →
        ∀ M : ℝ, 0 ≤ M →
          (∀ᵐ x ∂(volume : Measure (Space d)).restrict (ball x₀ R),
            |f x| ≤ 1) →
          (∀ x ∈ ball x₀ (R / 2), ∀ r : ℝ, 0 < r → r ≤ r₀ →
            (∫ y in ball x r,
              |f y - (⨍ z in ball x r, f z ∂volume)| ∂volume) ≤
                M * r ^ ((d : ℝ) + β)) →
          ∃ w : {x : Space d // x ∈ ball x₀ (R / 4)} → ℝ,
            Continuous w ∧
            (∀ᵐ x : {x : Space d // x ∈ ball x₀ (R / 4)}
              ∂(volume : Measure (Space d)).comap Subtype.val, f x.val = w x) ∧
            ∀ x y, |w x - w y| ≤ C * (1 + M) * ‖x.val - y.val‖ ^ β := by
  have hρ : 0 < r₀ / R := div_pos hr₀ hR
  have hρle : r₀ / R ≤ 1 / 4 := by
    apply (div_le_iff₀ hR).mpr
    calc
      r₀ ≤ R / 4 := hr₀le
      _ = (1 / 4 : ℝ) * R := by ring
  obtain ⟨C₀, hC₀, hgeneric⟩ :=
    bounded_spatial_campanato_holder_representative hd β hβ hβone
      (r₀ / R) hρ hρle
  have hP : 0 < R ^ β := Real.rpow_pos_of_pos hR β
  refine ⟨C₀ * (1 + (R ^ β)⁻¹), mul_pos hC₀ (by positivity), ?_⟩
  intro x₀ f hf hfint M hM hbound hosc
  let O : Space d ≃ₗᵢ[ℝ] Space d := LinearIsometryEquiv.refl ℝ (Space d)
  let S : Space d ≃ₜ Space d := spatialAffine x₀ R hR O
  let U : Space d → ℝ := fun z => f (S z)
  have hSzero : S 0 = x₀ := by simp [S, O]
  have hpre (a : ℝ) : S ⁻¹' ball x₀ (R * a) = ball (0 : Space d) a := by
    have h := spatialAffine_preimage_ball x₀ R hR O 0 a
    change S ⁻¹' ball (S 0) (R*a) = ball (0 : Space d) a at h
    rw [hSzero] at h
    exact h
  have hpre1 : S ⁻¹' ball x₀ R = ball (0 : Space d) 1 := by
    simpa only [mul_one] using hpre 1
  have hprehalf : S ⁻¹' ball x₀ (R / 2) = ball (0 : Space d) (1 / 2 : ℝ) := by
    simpa only [mul_one_div] using hpre (1 / 2)
  have hprequarter : S ⁻¹' ball x₀ (R / 4) =
      ball (0 : Space d) (1 / 4 : ℝ) := by
    simpa only [mul_one_div] using hpre (1 / 4)
  have hU : Measurable U := hf.comp S.continuous.measurable
  have hUint : IntegrableOn U (ball (0 : Space d) 1) volume := by
    have hmap : Integrable f (Measure.map S
        ((volume : Measure (Space d)).restrict (S ⁻¹' ball x₀ R))) := by
      rw [spatialAffine_map_restrict x₀ R hR O _ measurableSet_ball]
      exact hfint.smul_measure ENNReal.ofReal_ne_top
    have hc := (integrable_map_measure hmap.aestronglyMeasurable
      S.continuous.measurable.aemeasurable).1 hmap
    rw [hpre1] at hc
    change Integrable (fun z => f (S z)) (volume.restrict (ball (0 : Space d) 1)) at hc
    exact hc
  have hUb : ∀ᵐ z ∂(volume : Measure (Space d)).restrict (ball 0 1), |U z| ≤ 1 := by
    have hb := spatialAffine_ae_pull x₀ R hR O (ball x₀ R) hbound
    change ∀ᵐ z ∂(volume : Measure (Space d)).restrict (S ⁻¹' ball x₀ R), |f (S z)| ≤ 1 at hb
    rw [hpre1] at hb
    exact hb
  have hUM : 0 ≤ M * R ^ β := mul_nonneg hM hP.le
  have hUosc : ∀ x ∈ ball (0 : Space d) (1 / 2 : ℝ), ∀ r : ℝ,
      0 < r → r ≤ r₀ / R →
      (∫ y in ball x r, |U y - (⨍ z in ball x r, U z ∂volume)| ∂volume) ≤
        (M * R ^ β) * r ^ ((d : ℝ) + β) := by
    intro x hx r hr hrr
    have hcenter : S x ∈ ball x₀ (R / 2) := by
      change x ∈ S ⁻¹' ball x₀ (R / 2)
      rw [hprehalf]
      exact hx
    have hrad : R * r ≤ r₀ := by
      have hh := (le_div_iff₀ hR).mp hrr
      simpa only [mul_comm] using hh
    have hb := hosc (S x) hcenter (R * r) (mul_pos hR hr) hrad
    change (∫ y in ball x r,
      |f (S y) - (⨍ z in ball x r, f (S z) ∂volume)| ∂volume) ≤ _
    rw [physicalSpatial_oscillation_affine x₀ R hR O x r f hf]
    calc
      _ ≤ (R ^ d)⁻¹ * (M * (R * r) ^ ((d : ℝ) + β)) :=
        mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr (pow_nonneg hR.le _))
      _ = _ := physicalSpatial_budget_scale R r β M hR hr
  obtain ⟨v, hvcont, hvae, hvholder⟩ :=
    hgeneric U hU hUint (M * R ^ β) hUM hUb hUosc
  have hinv : ∀ y ∈ ball x₀ (R / 4), S.symm y ∈ ball (0 : Space d) (1 / 4 : ℝ) := by
    intro y hy
    rw [← hprequarter]
    change S (S.symm y) ∈ ball x₀ (R / 4)
    simpa only [S.apply_symm_apply] using hy
  let T : {y : Space d // y ∈ ball x₀ (R / 4)} →
      {z : Space d // z ∈ ball (0 : Space d) (1 / 4 : ℝ)} :=
    fun y => ⟨S.symm y.val, hinv y.val y.property⟩
  let w : {y : Space d // y ∈ ball x₀ (R / 4)} → ℝ := fun y => v (T y)
  refine ⟨w, hvcont.comp ((S.symm.continuous.comp continuous_subtypeVal).subtype_mk
    (fun y => hinv y.val y.property)), ?_, ?_⟩
  · have hamb : ∀ᵐ z ∂(volume : Measure (Space d)).restrict
        (ball (0 : Space d) (1 / 4 : ℝ)),
        ∀ hz : z ∈ ball (0 : Space d) (1 / 4 : ℝ), U z = v ⟨z, hz⟩ := by
      apply (ae_restrict_iff_subtype measurableSet_ball).mpr
      filter_upwards [hvae] with z hz
      intro hmem
      exact hz
    have hpreAE : ∀ᵐ z ∂(volume : Measure (Space d)).restrict
        (S ⁻¹' ball x₀ (R / 4)),
        ∀ hz : z ∈ ball (0 : Space d) (1 / 4 : ℝ), U z = v ⟨z, hz⟩ := by
      rw [hprequarter]
      exact hamb
    have hpush := spatialAffine_ae_push x₀ R hR O (ball x₀ (R / 4)) hpreAE
    have hsub := (ae_restrict_iff_subtype measurableSet_ball).mp hpush
    filter_upwards [hsub] with y hy
    have heq := hy (hinv y.val y.property)
    change f (S (S.symm y.val)) = v (T y) at heq
    rw [S.apply_symm_apply] at heq
    exact heq
  · intro x y
    have hg : ‖S.symm x.val - S.symm y.val‖ = ‖x.val - y.val‖ / R := by
      have hh := spatialAffine_dist x₀ R hR O (S.symm x.val) (S.symm y.val)
      have hh' : ‖x.val - y.val‖ = R * ‖S.symm x.val - S.symm y.val‖ := by
        change ‖S (S.symm x.val) - S (S.symm y.val)‖ =
          R * ‖S.symm x.val - S.symm y.val‖ at hh
        rw [S.apply_symm_apply, S.apply_symm_apply] at hh
        exact hh
      apply (eq_div_iff hR.ne').mpr
      simpa only [mul_comm] using hh'.symm
    have hh := hvholder (T x) (T y)
    change |w x - w y| ≤ C₀ * (1 + M * R ^ β) *
      ‖S.symm x.val - S.symm y.val‖ ^ β at hh
    rw [hg, Real.div_rpow (norm_nonneg _) hR.le β] at hh
    exact hh.trans (physicalSpatial_holder_coefficient C₀ (R ^ β) M
      (‖x.val - y.val‖ ^ β) hC₀.le hP hM (Real.rpow_nonneg (norm_nonneg _) _))

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic
