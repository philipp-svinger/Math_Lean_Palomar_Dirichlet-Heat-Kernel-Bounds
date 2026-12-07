/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.EnergyLowerOrder
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.NormScaling
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.WeakTestScaling
import Mathlib.MeasureTheory.Function.L2Space

/-! Scale-free finite-exponent Gagliardo–Nirenberg in the low dimensions.
The inhomogeneous lower-order estimate is applied to actual rescaled data;
optimization removes its lower-order mass term without an exterior condition. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open MeasureTheory
open scoped ENNReal

variable {d : ℕ}

private theorem lowDimension_decay_zero {P K a : ℝ}
    (hK : 0 ≤ K) (ha : 0 < a)
    (hbound : ∀ r : ℝ, 0 < r → P ≤ K * r ^ (-a)) : P ≤ 0 := by
  by_contra hP
  have hPpos : 0 < P := lt_of_not_ge hP
  let t : ℝ := K / P + 1
  have ht : 0 < t := by
    dsimp only [t]
    exact add_pos_of_nonneg_of_pos (div_nonneg hK hPpos.le) zero_lt_one
  let r : ℝ := t ^ (1 / a)
  have hr : 0 < r := Real.rpow_pos_of_pos ht _
  have hexp : (1 / a) * (-a) = -1 := by
    field_simp [ha.ne']
  have hpow : r ^ (-a) = t⁻¹ := by
    dsimp only [r]
    rw [← Real.rpow_mul ht.le, hexp, Real.rpow_neg_one]
  have h := hbound r hr
  rw [hpow] at h
  have hmul : P * t ≤ K :=
    (le_div_iff₀ ht).mp (by simpa only [div_eq_mul_inv] using h)
  have hcancel : P * (K / P) = K := by
    field_simp [hPpos.ne']
  dsimp only [t] at hmul
  nlinarith only [hmul, hcancel, hPpos]

private theorem lowDimension_optimize_positive {P E M C s θ : ℝ}
    (hE : 0 < E) (hM : 0 < M) (hs : 0 < s)
    (hbound : ∀ r : ℝ, 0 < r →
      P ≤ C * (r ^ (2 * s - 2 * θ) * E + r ^ (-2 * θ) * M)) :
    P ≤ (2 * C) * E ^ (θ / s) * M ^ (1 - θ / s) := by
  let t : ℝ := M / E
  have ht : 0 < t := div_pos hM hE
  let r : ℝ := t ^ (1 / (2 * s))
  have hr : 0 < r := Real.rpow_pos_of_pos ht _
  have htwoS : 2 * s ≠ 0 := mul_ne_zero (by norm_num) hs.ne'
  have hrs : r ^ (2 * s) = t := by
    dsimp only [r]
    rw [← Real.rpow_mul ht.le]
    rw [show (1 / (2 * s)) * (2 * s) = 1 by field_simp [htwoS],
      Real.rpow_one]
  have hrθ : r ^ (2 * θ) = t ^ (θ / s) := by
    dsimp only [r]
    rw [← Real.rpow_mul ht.le]
    congr 1
    field_simp [hs.ne']
  have hquot : M / t ^ (θ / s) =
      E ^ (θ / s) * M ^ (1 - θ / s) := by
    dsimp only [t]
    rw [Real.div_rpow hM.le hE.le, Real.rpow_sub hM,
      Real.rpow_one]
    have hEp : E ^ (θ / s) ≠ 0 := (Real.rpow_pos_of_pos hE _).ne'
    have hMp : M ^ (θ / s) ≠ 0 := (Real.rpow_pos_of_pos hM _).ne'
    field_simp [hEp, hMp]
  have hfirst : r ^ (2 * s - 2 * θ) * E =
      E ^ (θ / s) * M ^ (1 - θ / s) := by
    rw [Real.rpow_sub hr, hrs, hrθ, ← hquot]
    dsimp only [t]
    field_simp [hE.ne', (Real.rpow_pos_of_pos (div_pos hM hE) (θ / s)).ne']
  have hsecond : r ^ (-2 * θ) * M =
      E ^ (θ / s) * M ^ (1 - θ / s) := by
    rw [show -2 * θ = -(2 * θ) by ring,
      Real.rpow_neg hr.le, hrθ, ← hquot]
    ring
  calc
    P ≤ C * (r ^ (2 * s - 2 * θ) * E + r ^ (-2 * θ) * M) := hbound r hr
    _ = (2 * C) * E ^ (θ / s) * M ^ (1 - θ / s) := by
      rw [hfirst, hsecond]
      ring

/-- In `d ≤ 2s`, actual global Hˢ data have every finite Lᵖ norm above two,
with a homogeneous energy–mass bound. The constant precedes the function. -/
theorem low_dimension_gagliardo_nirenberg_finite_exists
    (hd : 0 < d) {s p : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hcritical : (d : ℝ) ≤ 2 * s) (hp : 2 < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : Space d → ℝ, MemHs s f →
      MemLp f (ENNReal.ofReal p) volume ∧
        (eLpNorm f (ENNReal.ofReal p) volume).toReal ^ 2 ≤
          C * (fractionalEnergy s Set.univ Set.univ f).toReal ^
              (((d : ℝ) / 2 - (d : ℝ) / p) / s) *
            (∫ x : Space d, (f x) ^ 2) ^
              (1 - ((d : ℝ) / 2 - (d : ℝ) / p) / s) := by
  have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hp0 : 0 < p := by linarith only [hp]
  let θ : ℝ := (d : ℝ) / 2 - (d : ℝ) / p
  have hθ_formula : θ = (d : ℝ) * (p - 2) / (2 * p) := by
    dsimp only [θ]
    field_simp [hp0.ne']
  have hθ : 0 < θ := by
    rw [hθ_formula]
    exact div_pos (mul_pos hdR (by linarith only [hp])) (by positivity)
  have hdOverP : 0 < (d : ℝ) / p := div_pos hdR hp0
  have hθs : θ < s := by
    dsimp only [θ]
    linarith only [hcritical, hdOverP]
  have hdθ : 2 * θ < (d : ℝ) := by
    dsimp only [θ]
    linarith only [hdOverP]
  have hα : 0 < θ / s := div_pos hθ hs0
  have hα1 : θ / s < 1 := (div_lt_one hs0).mpr hθs
  have hdenExponent : (d : ℝ) - 2 * θ = 2 * (d : ℝ) / p := by
    dsimp only [θ]
    ring
  have hExponent : 2 * (d : ℝ) / ((d : ℝ) - 2 * θ) = p := by
    rw [hdenExponent]
    field_simp [hdR.ne', hp0.ne']
  obtain ⟨C₀, hC₀, hSob₀⟩ := lowerOrder_sobolev hd s θ hθ hθs hs1 hdθ
  have hSob : ∀ v : Space d → ℝ, MemHs s v →
      MemLp v (ENNReal.ofReal p) volume ∧
        (eLpNorm v (ENNReal.ofReal p) volume).toReal ^ 2 ≤
          C₀ * ((fractionalEnergy s Set.univ Set.univ v).toReal +
            ∫ x : Space d, (v x) ^ 2) := by
    simpa only [hExponent] using hSob₀
  refine ⟨2 * C₀, mul_pos (by norm_num) hC₀, ?_⟩
  intro f hf
  obtain ⟨hfp, _⟩ := hSob f hf
  refine ⟨hfp, ?_⟩
  change (eLpNorm f (ENNReal.ofReal p) volume).toReal ^ 2 ≤
    (2 * C₀) * (fractionalEnergy s Set.univ Set.univ f).toReal ^ (θ / s) *
      (∫ x : Space d, (f x) ^ 2) ^ (1 - θ / s)
  have hM : 0 ≤ ∫ x : Space d, (f x) ^ 2 :=
    integral_nonneg fun x => sq_nonneg _
  have hE : 0 ≤ (fractionalEnergy s Set.univ Set.univ f).toReal :=
    ENNReal.toReal_nonneg
  by_cases hMzero : (∫ x : Space d, (f x) ^ 2) = 0
  · have hsqzero : (fun x : Space d => (f x) ^ 2) =ᵐ[volume] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg (f x))
        hf.1.integrable_sq).mp hMzero
    have hfzero : f =ᵐ[(volume : Measure (Space d))] 0 := by
      filter_upwards [hsqzero] with x hx
      change (f x) ^ 2 = 0 at hx
      exact sq_eq_zero_iff.mp hx
    rw [eLpNorm_congr_ae hfzero, eLpNorm_zero, ENNReal.toReal_zero,
      zero_pow (by norm_num : (2 : ℕ) ≠ 0)]
    exact mul_nonneg
      (mul_nonneg (by positivity) (Real.rpow_nonneg hE _))
      (Real.rpow_nonneg hM _)
  have hMpos : 0 < ∫ x : Space d, (f x) ^ 2 := lt_of_le_of_ne hM (Ne.symm hMzero)
  let hvAE := hf.1.aestronglyMeasurable.aemeasurable
  let v : Space d → ℝ := hvAE.mk f
  have hv : Measurable v := hvAE.measurable_mk
  have hfv : f =ᵐ[(volume : Measure (Space d))] v := hvAE.ae_eq_mk
  have hEv : fractionalEnergy s Set.univ Set.univ f =
      fractionalEnergy s Set.univ Set.univ v :=
    fractionalEnergy_congr_ae s Set.univ Set.univ hfv
  have hMv : (∫ x : Space d, (f x) ^ 2) = ∫ x : Space d, (v x) ^ 2 := by
    apply integral_congr_ae
    filter_upwards [hfv] with x hx
    rw [hx]
  have hvHs : MemHs s v :=
    ⟨(memLp_congr_ae hfv).mp hf.1, hEv ▸ hf.2⟩
  have hvSq : Integrable (fun x : Space d => (v x) ^ 2) volume := hvHs.1.integrable_sq
  have hall (r : ℝ) (hr : 0 < r) :
      (eLpNorm f (ENNReal.ofReal p) volume).toReal ^ 2 ≤
        C₀ * (r ^ (2 * s - 2 * θ) *
            (fractionalEnergy s Set.univ Set.univ f).toReal +
          r ^ (-2 * θ) * (∫ x : Space d, (f x) ^ 2)) := by
    let O : Space d ≃ₗᵢ[ℝ] Space d := LinearIsometryEquiv.refl ℝ (Space d)
    let A := spatialAffine (0 : Space d) r hr O
    let b : ℝ := (d : ℝ) / p
    let a : ℝ := r ^ (-b)
    have ha : 0 < a := Real.rpow_pos_of_pos hr _
    have haInv : a⁻¹ = r ^ b := by
      dsimp only [a]
      rw [Real.rpow_neg hr.le, inv_inv]
    let g : Space d → ℝ := fun x => a⁻¹ * v (A x)
    have hgMeas : Measurable g :=
      measurable_const.mul (hv.comp A.continuous.measurable)
    have hscale (q : ℝ≥0∞) : eLpNorm g q volume =
        ENNReal.ofReal a⁻¹ * ENNReal.ofReal (r ^ (-(d : ℝ) * invExponent q)) *
          eLpNorm v q volume := by
      simpa only [Set.preimage_univ, Measure.restrict_univ] using
        spatial_eLpNorm_rescaled_data_rpow q Set.univ MeasurableSet.univ
          v hv (0 : Space d) r a hr ha O
    have hg2 : MemLp g 2 volume := by
      rw [memLp_iff_eLpNorm_of_ne_zero (p := 2) (by norm_num)]
      rw [hscale]
      exact ENNReal.mul_lt_top
        (ENNReal.mul_lt_top (by simp) (by simp)) hvHs.1.eLpNorm_lt_top
    have henergyCoeff : (a⁻¹) ^ 2 * r ^ (2 * s - (d : ℝ)) =
        r ^ (2 * s - 2 * θ) := by
      rw [haInv, ← Real.rpow_mul_natCast hr.le b 2, ← Real.rpow_add hr]
      congr 1
      dsimp only [b, θ]
      push_cast
      ring
    have hEg : fractionalEnergy s Set.univ Set.univ g =
        ENNReal.ofReal (r ^ (2 * s - 2 * θ)) *
          fractionalEnergy s Set.univ Set.univ v := by
      change fractionalEnergy s Set.univ Set.univ
        (fun x => a⁻¹ * v (spatialAffine (0 : Space d) r hr O x)) = _
      rw [fractionalEnergy_smul,
        fractionalEnergy_full_spatialAffine_aemeasurable s v hv.aemeasurable
          (0 : Space d) r hr O, ← mul_assoc,
        ← ENNReal.ofReal_mul (sq_nonneg a⁻¹), henergyCoeff]
    have hgHs : MemHs s g := by
      refine ⟨hg2, ?_⟩
      rw [hEg]
      exact ENNReal.mul_lt_top (by simp) hvHs.2
    have hgSq : Integrable (fun x : Space d => (g x) ^ 2) volume := hg2.integrable_sq
    have hJacobian : (∫ x : Space d, (v (A x)) ^ 2) =
        (r ^ d)⁻¹ * ∫ x : Space d, (v x) ^ 2 := by
      simpa only [Set.preimage_univ, Measure.restrict_univ] using
        spatialAffine_integral_restrict (0 : Space d) r hr O Set.univ
          MeasurableSet.univ (fun x => (v x) ^ 2) (hv.pow_const 2)
    have hmassCoeff : (a⁻¹) ^ 2 * (r ^ d)⁻¹ = r ^ (-2 * θ) := by
      rw [haInv, ← Real.rpow_mul_natCast hr.le b 2,
        ← Real.rpow_natCast r d, ← Real.rpow_neg hr.le, ← Real.rpow_add hr]
      congr 1
      dsimp only [b, θ]
      push_cast
      ring
    have hMg : (∫ x : Space d, (g x) ^ 2) =
        r ^ (-2 * θ) * ∫ x : Space d, (v x) ^ 2 := by
      calc
        _ = ∫ x : Space d, (a⁻¹) ^ 2 * (v (A x)) ^ 2 := by
          apply integral_congr_ae
          exact Filter.Eventually.of_forall fun x => mul_pow _ _ 2
        _ = (a⁻¹) ^ 2 * ∫ x : Space d, (v (A x)) ^ 2 := integral_const_mul _ _
        _ = _ := by rw [hJacobian, ← mul_assoc, hmassCoeff]
    have hinv : invExponent (ENNReal.ofReal p) = p⁻¹ := by
      simp [invExponent, hp0.le]
    have hnormCoeff : a⁻¹ * r ^ (-(d : ℝ) * invExponent (ENNReal.ofReal p)) = 1 := by
      rw [haInv, hinv, ← Real.rpow_add hr]
      have hexp : b + -(d : ℝ) * p⁻¹ = 0 := by
        dsimp only [b]
        rw [div_eq_mul_inv]
        ring
      rw [hexp, Real.rpow_zero]
    have hnorm : eLpNorm g (ENNReal.ofReal p) volume =
        eLpNorm v (ENNReal.ofReal p) volume := by
      rw [hscale, ← ENNReal.ofReal_mul (inv_nonneg.mpr ha.le),
        hnormCoeff, ENNReal.ofReal_one, one_mul]
    obtain ⟨hgp, hbound⟩ := hSob g hgHs
    have hEgReal : (fractionalEnergy s Set.univ Set.univ g).toReal =
        r ^ (2 * s - 2 * θ) * (fractionalEnergy s Set.univ Set.univ v).toReal := by
      rw [hEg, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (Real.rpow_pos_of_pos hr _).le]
    rw [eLpNorm_congr_ae hfv, ← hnorm, hEv, hMv]
    simpa only [hEgReal, hMg] using hbound
  by_cases hEzero : (fractionalEnergy s Set.univ Set.univ f).toReal = 0
  · have hPzero : (eLpNorm f (ENNReal.ofReal p) volume).toReal ^ 2 ≤ 0 := by
      apply lowDimension_decay_zero
        (K := C₀ * ∫ x : Space d, (f x) ^ 2) (a := 2 * θ)
        (mul_nonneg hC₀.le hM) (by positivity)
      intro r hr
      have h := hall r hr
      rw [hEzero, mul_zero, zero_add] at h
      simpa only [show -(2 * θ) = -2 * θ by ring,
        mul_assoc, mul_left_comm, mul_comm] using h
    exact hPzero.trans (mul_nonneg
      (mul_nonneg (by positivity) (Real.rpow_nonneg hE _))
      (Real.rpow_nonneg hM _))
  · exact lowDimension_optimize_positive
      (lt_of_le_of_ne hE (Ne.symm hEzero)) hMpos hs0 hall

end MathLeanDirichletHeatKernelBounds.Internal
