/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.CriticalUnitFiniteBound
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.NormScaling
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.WeakTestScaling

/-! Physical-radius finite-exponent critical zero-exterior estimate. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open MeasureTheory
open scoped ENNReal

variable {d : ℕ}

/-- Critical zero-exterior data have every finite Lp norm above two, at every
positive physical radius. The constant is fixed before radius, center and data. -/
theorem critical_physical_zeroExterior_finite_bound_exists
    (hd : 0 < d) {s p : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hcritical : (d : ℝ) ≤ 2 * s) (hp : 2 < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 0 < R → ∀ x₀ : Space d,
      ∀ f : Space d → ℝ, MemHs s f →
      f =ᵐ[(volume : Measure (Space d)).restrict (Metric.ball x₀ R)ᶜ]
        (fun _ => 0) →
      MemLp f (ENNReal.ofReal p) volume ∧
        (eLpNorm f (ENNReal.ofReal p) volume).toReal ^ 2 ≤
          C * R ^ (2 * s - (d : ℝ) + 2 * (d : ℝ) / p) *
            (fractionalEnergy s Set.univ Set.univ f).toReal := by
  obtain ⟨C, hC, hunit⟩ :=
    critical_unit_zeroExterior_finite_bound_exists hd hs0 hs1 hcritical hp
  refine ⟨C, hC, ?_⟩
  intro R hR x₀ f hf hzero
  have hp0 : 0 < p := by linarith only [hp]
  let hvAE := hf.1.aestronglyMeasurable.aemeasurable
  let v : Space d → ℝ := hvAE.mk f
  have hv : Measurable v := hvAE.measurable_mk
  have hfv : f =ᵐ[(volume : Measure (Space d))] v := hvAE.ae_eq_mk
  have hEv : fractionalEnergy s Set.univ Set.univ f =
      fractionalEnergy s Set.univ Set.univ v :=
    fractionalEnergy_congr_ae s Set.univ Set.univ hfv
  have hvHs : MemHs s v :=
    ⟨(memLp_congr_ae hfv).mp hf.1, hEv ▸ hf.2⟩
  have hzeroV : v =ᵐ[(volume : Measure (Space d)).restrict
      (Metric.ball x₀ R)ᶜ] (fun _ => 0) := by
    filter_upwards [ae_restrict_of_ae hfv, hzero] with x hx hz
    exact hx.symm.trans hz
  let O : Space d ≃ₗᵢ[ℝ] Space d := LinearIsometryEquiv.refl ℝ (Space d)
  let A := spatialAffine x₀ R hR O
  let b : ℝ := (d : ℝ) / p
  let a : ℝ := R ^ (-b)
  have ha : 0 < a := Real.rpow_pos_of_pos hR _
  have haInv : a⁻¹ = R ^ b := by
    dsimp only [a]
    rw [Real.rpow_neg hR.le, inv_inv]
  let g : Space d → ℝ := fun x => a⁻¹ * v (A x)
  have hgMeas : Measurable g :=
    measurable_const.mul (hv.comp A.continuous.measurable)
  have hscale (q : ℝ≥0∞) :
      eLpNorm g q volume =
        ENNReal.ofReal a⁻¹ *
          ENNReal.ofReal (R ^ (-(d : ℝ) * invExponent q)) *
            eLpNorm v q volume := by
    simpa only [Set.preimage_univ, Measure.restrict_univ] using
      spatial_eLpNorm_rescaled_data_rpow q Set.univ MeasurableSet.univ
        v hv x₀ R a hR ha O
  have hg2 : MemLp g 2 volume := by
    rw [memLp_iff_eLpNorm_of_ne_zero (p := 2) (by norm_num)]
    rw [hscale]
    exact ENNReal.mul_lt_top
      (ENNReal.mul_lt_top (by simp) (by simp)) hvHs.1.eLpNorm_lt_top
  have henergyCoeff :
      (a⁻¹) ^ 2 * R ^ (2 * s - (d : ℝ)) =
        R ^ (2 * s - (d : ℝ) + 2 * (d : ℝ) / p) := by
    rw [haInv, ← Real.rpow_mul_natCast hR.le b 2,
      ← Real.rpow_add hR]
    congr 1
    dsimp only [b]
    push_cast
    ring
  have hEg : fractionalEnergy s Set.univ Set.univ g =
      ENNReal.ofReal (R ^ (2 * s - (d : ℝ) + 2 * (d : ℝ) / p)) *
        fractionalEnergy s Set.univ Set.univ v := by
    change fractionalEnergy s Set.univ Set.univ
      (fun x => a⁻¹ * v (spatialAffine x₀ R hR O x)) = _
    rw [fractionalEnergy_smul,
      fractionalEnergy_full_spatialAffine_aemeasurable s v hv.aemeasurable
        x₀ R hR O, ← mul_assoc,
      ← ENNReal.ofReal_mul (sq_nonneg a⁻¹), henergyCoeff]
  have hgHs : MemHs s g := by
    refine ⟨hg2, ?_⟩
    rw [hEg]
    exact ENNReal.mul_lt_top (by simp) hvHs.2
  have hpre : A ⁻¹' Metric.ball x₀ R = Metric.ball (0 : Space d) 1 := by
    simpa [A, spatialAffine_apply] using
      spatialAffine_preimage_ball x₀ R hR O (0 : Space d) 1
  have hzeroPull :
      (fun x => v (A x)) =ᵐ[(volume : Measure (Space d)).restrict
        (Metric.ball (0 : Space d) 1)ᶜ] (fun _ => 0) := by
    have hz := spatialAffine_ae_pull x₀ R hR O
      (Metric.ball x₀ R)ᶜ hzeroV
    change ∀ᵐ x ∂(volume : Measure (Space d)).restrict
      (A ⁻¹' (Metric.ball x₀ R)ᶜ), v (A x) = 0 at hz
    simpa only [Set.preimage_compl, hpre, Filter.EventuallyEq] using hz
  have hzeroG : g =ᵐ[(volume : Measure (Space d)).restrict
      (Metric.ball (0 : Space d) 1)ᶜ] (fun _ => 0) := by
    filter_upwards [hzeroPull] with x hx
    change a⁻¹ * v (A x) = 0
    rw [hx, mul_zero]
  obtain ⟨hgp, hbound⟩ := hunit (0 : Space d) g hgHs hzeroG
  have hinv : invExponent (ENNReal.ofReal p) = p⁻¹ := by
    simp [invExponent, hp0.le]
  have hnormCoeff : a⁻¹ *
      R ^ (-(d : ℝ) * invExponent (ENNReal.ofReal p)) = 1 := by
    rw [haInv, hinv, ← Real.rpow_add hR]
    have hexp : b + -(d : ℝ) * p⁻¹ = 0 := by
      dsimp only [b]
      rw [div_eq_mul_inv]
      ring
    rw [hexp, Real.rpow_zero]
  have hnorm : eLpNorm g (ENNReal.ofReal p) volume =
      eLpNorm v (ENNReal.ofReal p) volume := by
    rw [hscale, ← ENNReal.ofReal_mul (inv_nonneg.mpr ha.le),
      hnormCoeff, ENNReal.ofReal_one, one_mul]
  have hvp : MemLp v (ENNReal.ofReal p) volume := by
    rw [memLp_iff_eLpNorm_of_ne_zero (ENNReal.ofReal_ne_zero_iff.mpr hp0)]
    rw [← hnorm]
    exact hgp.eLpNorm_lt_top
  have hEgReal : (fractionalEnergy s Set.univ Set.univ g).toReal =
      R ^ (2 * s - (d : ℝ) + 2 * (d : ℝ) / p) *
        (fractionalEnergy s Set.univ Set.univ v).toReal := by
    rw [hEg, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (Real.rpow_pos_of_pos hR _).le]
  refine ⟨(memLp_congr_ae hfv).mpr hvp, ?_⟩
  rw [eLpNorm_congr_ae hfv, ← hnorm, hEv]
  calc
    (eLpNorm g (ENNReal.ofReal p) volume).toReal ^ 2 ≤
        C * (fractionalEnergy s Set.univ Set.univ g).toReal := hbound
    _ = C * R ^ (2 * s - (d : ℝ) + 2 * (d : ℝ) / p) *
        (fractionalEnergy s Set.univ Set.univ v).toReal := by
      rw [hEgReal, mul_assoc]

end MathLeanDirichletHeatKernelBounds.Internal
