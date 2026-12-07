/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.ParabolicSobolev

/-! Reusable mathematical consequences and concrete adapters. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.ParabolicSobolev

open MathLeanDirichletHeatKernelBounds.Internal
open MeasureTheory
open scoped ENNReal

/-- Concrete zero-exterior data with finite product L² and whole-space energy
have a critical L²-in-time mixed bound on the cylinder. The constant is fixed
before the interval, domain, and data. -/
theorem zero_exterior_critical_time_sq {d : ℕ} (s : ℝ)
    (hs : 0 < s ∧ s < 1) (hd : 2 * s < (d : ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (I : Set ℝ) (D : Set (Space d))
      (w : SpaceTime d → ℝ), Measurable w →
      eLpNorm w 2
        ((volume : Measure (SpaceTime d)).restrict (I ×ˢ Set.univ)) < ∞ →
      (∫⁻ t in I, fractionalEnergy s Set.univ Set.univ
          (fun x => w (t, x))) < ∞ →
      w =ᵐ[(volume : Measure (SpaceTime d)).restrict (I ×ˢ Dᶜ)] 0 →
      mixedLpNorm 2
        (ENNReal.ofReal (2 * (d : ℝ) / ((d : ℝ) - 2 * s)))
        I D w < ∞ ∧
      (mixedLpNorm 2
        (ENNReal.ofReal (2 * (d : ℝ) / ((d : ℝ) - 2 * s)))
        I D w) ^ 2 ≤
        ENNReal.ofReal C *
          (∫⁻ t in I, fractionalEnergy s Set.univ Set.univ
            (fun x => w (t, x))) := by
  obtain ⟨C, hC, hSob⟩ := parabolic_critical_mixed_finite s hs hd
  refine ⟨C, hC, ?_⟩
  intro I D w hw hL2 hE _hzero
  have hmixed : mixedLpNorm 2 2 I Set.univ w < ∞ := by
    rw [mixedLpNorm_two_two_eq_prod I Set.univ w hw]
    exact hL2
  have hcritical := hSob I w hw hmixed hE
  have hmono := mixedLpNorm_mono_space 2
    (ENNReal.ofReal (2 * (d : ℝ) / ((d : ℝ) - 2 * s)))
    I (Set.subset_univ D) w hw
  constructor
  · exact hmono.trans_lt hcritical.1
  calc
    (mixedLpNorm 2
      (ENNReal.ofReal (2 * (d : ℝ) / ((d : ℝ) - 2 * s))) I D w) ^ 2 ≤
        (mixedLpNorm 2
          (ENNReal.ofReal (2 * (d : ℝ) / ((d : ℝ) - 2 * s)))
          I Set.univ w) ^ 2 := by
      gcongr
    _ ≤ _ := hcritical.2

/-- The conjugate mixed exponents for finite forcing exponents give the required power of the
cylinder radius in the forcing estimate. -/
theorem paper_forcing_exponent_choice {d : ℕ} {s q r : ℝ}
    (hs : 0 < s) (hd : 2 * s < (d : ℝ))
    (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hforcing : 1 / q + (d : ℝ) / (2 * s * r) < 1) :
    let θ := parabolicTheta (1 / q)
    let ρ := parabolicSpatialReciprocal d s (1 / q)
    0 < θ ∧ θ ≤ 1 ∧ 0 < ρ ∧ ρ ≤ 1 / 2 ∧
      ((d : ℝ) - 2 * s) / (2 * (d : ℝ)) ≤ ρ ∧
      θ / 2 ≤ 1 - 1 / q ∧ ρ ≤ 1 - 1 / r ∧
      (d : ℝ) * (1 - 1 / r - ρ) +
        2 * s * (1 - 1 / q - θ / 2) =
        (d : ℝ) / 2 + 2 * s - (d : ℝ) / r - 2 * s / q := by
  have hq0 : 0 < q := by linarith
  have hr0 : 0 < r := by linarith
  have hscaled : 2 * s * (1 / q) + (d : ℝ) * (1 / r) < 2 * s := by
    have h := mul_lt_mul_of_pos_right hforcing (by positivity : 0 < 2 * s)
    convert h using 1 <;> field_simp
  have hα : 0 ≤ 1 / q := by positivity
  have hβ : 0 ≤ 1 / r := by positivity
  simpa only [div_eq_mul_inv, mul_assoc, one_mul] using
    parabolic_forcing_exponent_choice hs hd hα hβ hscaled

/-- The same forcing inputs yield usable finite Lebesgue exponents, with
their critical spatial endpoint and exact cylinder scale. -/
theorem paper_forcing_exponent_values {d : ℕ} {s q r : ℝ}
    (hs : 0 < s) (hd : 2 * s < (d : ℝ))
    (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hforcing : 1 / q + (d : ℝ) / (2 * s * r) < 1) :
    ∃ Q P : ℝ, 2 ≤ Q ∧ 1 / (1 - 1 / q) ≤ Q ∧
      2 ≤ P ∧ 1 / (1 - 1 / r) ≤ P ∧
      P ≤ 2 * (d : ℝ) / ((d : ℝ) - 2 * s) ∧
      (d : ℝ) / P + 2 * s / Q = (d : ℝ) / 2 ∧
      (d : ℝ) * (1 - 1 / r - 1 / P) +
        2 * s * (1 - 1 / q - 1 / Q) =
        (d : ℝ) / 2 + 2 * s - (d : ℝ) / r - 2 * s / q := by
  have hq0 : 0 < q := by linarith
  have hr0 : 0 < r := by linarith
  have hscaled : 2 * s * (1 / q) + (d : ℝ) * (1 / r) < 2 * s := by
    have h := mul_lt_mul_of_pos_right hforcing (by positivity : 0 < 2 * s)
    convert h using 1 <;> field_simp
  have hα : 0 ≤ 1 / q := by positivity
  have hβ : 0 ≤ 1 / r := by positivity
  simpa only [div_eq_mul_inv, mul_assoc, one_mul] using
    parabolic_forcing_exponent_values hs hd hα hβ hscaled

/-- The scaled cylinder bound and Young's inequality absorb the forcing product into the energy.
The hypothesis `hT` is supplied by `paper_scaled_forcing_norm`. -/
theorem paper_I5_algebra {d : ℕ} {s q r R ε C F A B I T : ℝ}
    (hs : 0 < s)
    (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hforcing : 1 / q + (d : ℝ) / (2 * s * r) < 1)
    (hR : 0 < R) (hε : 0 < ε) (hF : 0 ≤ F)
    (hpair : I ≤ F * T)
    (hT : T ≤ C * R ^ ((d : ℝ) / 2 + 2 * s -
        (d : ℝ) / r - 2 * s / q) * (A + B)) :
    I ≤ ε * (A ^ 2 + B ^ 2) +
      (C ^ 2 / ε) * R ^ ((d : ℝ) + 4 * s -
        2 * (d : ℝ) / r - 4 * s / q) * F ^ 2 := by
  have hq0 : 0 < q := by linarith
  have hr0 : 0 < r := by linarith
  have hscaled : 2 * s * (1 / q) + (d : ℝ) * (1 / r) < 2 * s := by
    have h := mul_lt_mul_of_pos_right hforcing (by positivity : 0 < 2 * s)
    convert h using 1 <;> field_simp
  have hresult := parabolic_forcing_absorb (d := d) (s := s)
    (α := 1 / q) (β := 1 / r) (C := C) (A := A) (B := B)
    hR hε hF hscaled hpair
  have hT' : T ≤ C * R ^ ((d : ℝ) / 2 + 2 * s -
        (d : ℝ) * (1 / r) - 2 * s * (1 / q)) * (A + B) := by
    simpa only [div_eq_mul_inv, mul_assoc, one_mul] using hT
  have hbound := hresult hT'
  simpa only [div_eq_mul_inv, mul_assoc, one_mul] using hbound

/-- Actual zero-exterior energy data give the multiplicative parabolic
interpolation estimate with the local supremum norm and whole-space energy.
This includes both endpoints and zero data without extra assumptions. -/
theorem zero_exterior_parabolic_interpolation {d : ℕ} (s : ℝ)
    (hs : 0 < s ∧ s < 1) (hd : 2 * s < (d : ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q r : ℝ≥0∞), 2 ≤ q → 2 ≤ r →
      (d : ℝ) * invExponent r + 2 * s * invExponent q = (d : ℝ) / 2 →
      ∀ (I : Set ℝ) (D : Set (Space d)), MeasurableSet D →
      ∀ (w : SpaceTime d → ℝ), Measurable w → mixedLpNorm ∞ 2 I D w < ∞ →
      (∫⁻ t in I, fractionalEnergy s Set.univ Set.univ
        (fun x => w (t, x))) < ∞ →
      w =ᵐ[(volume : Measure (SpaceTime d)).restrict (I ×ˢ Dᶜ)] 0 →
      mixedLpNorm q r I D w < ∞ ∧
      (mixedLpNorm q r I D w).toReal ≤
        C * (mixedLpNorm ∞ 2 I D w).toReal ^ (1 - 2 * invExponent q) *
          ((∫⁻ t in I, fractionalEnergy s Set.univ Set.univ
            (fun x => w (t, x))).toReal ^ (1 / 2 : ℝ)) ^ (2 * invExponent q) := by
  obtain ⟨C, hC, h⟩ := parabolic_mixed_energy_real s hs hd
  refine ⟨C, hC, ?_⟩
  intro q r hq hr hline I D hD w hw hA hE hzero
  have hglobal := mixedLpNorm_univ_eq_of_zero_exterior ∞ 2 I D hD w hzero
  have hAglobal : mixedLpNorm ∞ 2 I Set.univ w < ∞ := by rwa [hglobal]
  have hresult := h q r hq hr hline I w hw hAglobal hE
  rwa [mixedLpNorm_univ_eq_of_zero_exterior q r I D hD w hzero, hglobal] at hresult

/-- The zero extension has the scaled conjugate mixed norm needed for Hölder's inequality, with a
coefficient uniform over cylinders and tests. -/
theorem paper_scaled_forcing_norm {d : ℕ} (s : ℝ)
    (hs : 0 < s ∧ s < 1) (hd : 2 * s < (d : ℝ))
    (q q' r r' : ℝ≥0∞) [ENNReal.HolderConjugate q q']
    [ENNReal.HolderConjugate r r']
    (hforcing : invExponent q + (d : ℝ) / (2 * s) * invExponent r < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (R : ℝ), 0 < R → ∀ (t₀ : ℝ) (x₀ : Space d)
      (D : Set (Space d)), MeasurableSet D → D ⊆ Metric.ball x₀ R →
      ∀ (w : SpaceTime d → ℝ),
      let I := Set.Ioo (t₀ - R ^ (2 * s)) t₀
      Measurable w → mixedLpNorm ∞ 2 I D w < ∞ →
      (∫⁻ t in I, fractionalEnergy s Set.univ Set.univ
        (fun x => w (t, x))) < ∞ →
      w =ᵐ[(volume : Measure (SpaceTime d)).restrict (I ×ˢ Dᶜ)] 0 →
      mixedLpNorm q' r' I D w < ∞ ∧
      mixedLpNorm q' r' I D w ≤
        ENNReal.ofReal (C * R ^ ((d : ℝ) / 2 + 2 * s -
          (d : ℝ) * invExponent r - 2 * s * invExponent q)) *
          (mixedLpNorm ∞ 2 I D w + (∫⁻ t in I,
            fractionalEnergy s Set.univ Set.univ (fun x => w (t, x))) ^ (1 / 2 : ℝ)) := by
  have hscaled : 2 * s * invExponent q + (d : ℝ) * invExponent r < 2 * s := by
    have h := mul_lt_mul_of_pos_left hforcing (show 0 < 2 * s by linarith [hs.1])
    have heq : 2 * s * ((d : ℝ) / (2 * s) * invExponent r) =
        (d : ℝ) * invExponent r := by field_simp [hs.1.ne']
    rw [mul_add, heq, mul_one] at h
    exact h
  obtain ⟨C, hC, h⟩ := parabolic_forcing_cylinder_bound s hs hd q q' r r' hscaled
  refine ⟨C, hC, ?_⟩
  intro R hR t₀ x₀ D hD hsub w I hw hA hE hzero
  have hglobal := mixedLpNorm_univ_eq_of_zero_exterior ∞ 2 I D hD w hzero
  have hAglobal : mixedLpNorm ∞ 2 I Set.univ w < ∞ := by rwa [hglobal]
  have hresult := h R hR t₀ x₀ D hsub w hw hAglobal hE
  rwa [hglobal] at hresult

/-- The forcing term `I₅` is integrable and bounded by a small energy term plus a scaled source
norm. -/
theorem paper_I5_forcing {d : ℕ} (s : ℝ)
    (hs : 0 < s ∧ s < 1) (hd : 2 * s < (d : ℝ))
    (q q' r r' : ℝ≥0∞) [ENNReal.HolderConjugate q q']
    [ENNReal.HolderConjugate r r']
    (hforcing : invExponent q + (d : ℝ) / (2 * s) * invExponent r < 1)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ (R : ℝ), 0 < R → ∀ (t₀ : ℝ) (x₀ : Space d)
      (D : Set (Space d)), MeasurableSet D → D ⊆ Metric.ball x₀ R →
      ∀ (f w : SpaceTime d → ℝ),
      let I := Set.Ioo (t₀ - R ^ (2 * s)) t₀
      Measurable f → Measurable w → mixedLpNorm q r I D f < ∞ →
      mixedLpNorm ∞ 2 I D w < ∞ →
      (∫⁻ t in I, fractionalEnergy s Set.univ Set.univ
        (fun x => w (t, x))) < ∞ →
      w =ᵐ[(volume : Measure (SpaceTime d)).restrict (I ×ˢ Dᶜ)] 0 →
      IntegrableOn (fun z => f z * w z) (I ×ˢ D) volume ∧
      |∫ z in I ×ˢ D, f z * w z| ≤
        ε * ((mixedLpNorm ∞ 2 I D w).toReal ^ 2 +
          (∫⁻ t in I, fractionalEnergy s Set.univ Set.univ
            (fun x => w (t, x))).toReal) +
        K * R ^ ((d : ℝ) + 4 * s - 2 * (d : ℝ) * invExponent r -
          4 * s * invExponent q) * (mixedLpNorm q r I D f).toReal ^ 2 := by
  have hscaled : 2 * s * invExponent q + (d : ℝ) * invExponent r < 2 * s := by
    have h := mul_lt_mul_of_pos_left hforcing (show 0 < 2 * s by linarith [hs.1])
    have heq : 2 * s * ((d : ℝ) / (2 * s) * invExponent r) =
        (d : ℝ) * invExponent r := by field_simp [hs.1.ne']
    rw [mul_add, heq, mul_one] at h
    exact h
  obtain ⟨K, hK, h⟩ := parabolic_forcing_pairing s hs hd q q' r r' hscaled ε hε
  refine ⟨K, hK, ?_⟩
  intro R hR t₀ x₀ D hD hsub f w I hf hw hfN hA hE hzero
  have hglobal := mixedLpNorm_univ_eq_of_zero_exterior ∞ 2 I D hD w hzero
  have hAglobal : mixedLpNorm ∞ 2 I Set.univ w < ∞ := by rwa [hglobal]
  have hresult := h R hR t₀ x₀ D hsub f w hf hw hfN hAglobal hE
  rwa [hglobal] at hresult

end MathLeanDirichletHeatKernelBounds.Internal.ParabolicSobolev
