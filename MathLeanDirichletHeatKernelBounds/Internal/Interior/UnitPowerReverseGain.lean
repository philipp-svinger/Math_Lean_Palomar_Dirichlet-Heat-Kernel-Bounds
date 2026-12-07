/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Interior.NestedPowerTimeBounds
public import MathLeanDirichletHeatKernelBounds.Internal.Interior.ParabolicMassEnergyGain
public import MathLeanDirichletHeatKernelBounds.Internal.Interior.CenteredTimeCutoff
import MathLeanDirichletHeatKernelBounds.Internal.Interior.UnitPowerGainSupport
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! One-step power improvement for unforced symmetric weak solutions. See Kassmann–Weidner's Lemma
MSgen. -/

public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open MeasureTheory Set Filter
open MathLeanDirichletHeatKernelBounds.Internal
open MathLeanDirichletHeatKernelBounds.Internal.Variational
open scoped ENNReal NNReal Topology Interval

/-- Uniform algebra before the exponent tends to zero. The coarse signed
bound, rather than the product-energy error, controls the supremum. -/
private theorem oneGain_coefficients {lambda θ : ℝ}
    (hlambda : 0 < lambda) (hθ : θ ≤ 1 / 2) (hθ0 : θ ≠ 0) :
    let alpha := lambda * (1 - θ) / (4 * θ ^ 2)
    let B := 1 + 2 / (1 - θ)
    let q := (1 - θ) / θ ^ 2
    0 < alpha ∧ 0 ≤ B ∧ B ≤ 5 ∧
      |θ| * B ≤ 5 * (1 + |θ|) ^ 2 ∧
      1 / (|θ| * alpha) ≤ 4 / lambda ∧
      (B + q) / alpha ≤ (44 / lambda) * (1 + |θ|) ^ 2 := by
  dsimp only
  have hden : 0 < 1 - θ := by linarith only [hθ]
  have hhalf : (1 : ℝ) / 2 ≤ 1 - θ := by linarith only [hθ]
  have habs : 0 < |θ| := abs_pos.mpr hθ0
  have hsq : 0 < θ ^ 2 := sq_pos_of_ne_zero hθ0
  have hB0 : 0 ≤ 1 + 2 / (1 - θ) := by positivity
  have hB5 : 1 + 2 / (1 - θ) ≤ 5 := by
    have hdiv : (2 : ℝ) / (1 - θ) ≤ 4 :=
      (div_le_iff₀ hden).2 (by linarith only [hhalf])
    linarith only [hdiv]
  have hratio : |θ| ≤ 1 - θ := by
    apply abs_le.mpr
    constructor <;> linarith only [hθ]
  have hsqabs : θ ^ 2 = |θ| ^ 2 := (sq_abs θ).symm
  have hk1 : 1 ≤ (1 + |θ|) ^ 2 := by nlinarith only [abs_nonneg θ, sq_nonneg |θ|]
  have hkabs : |θ| ≤ (1 + |θ|) ^ 2 := by
    nlinarith only [abs_nonneg θ, sq_nonneg |θ|]
  have hksq : θ ^ 2 ≤ (1 + |θ|) ^ 2 := by
    rw [hsqabs]
    nlinarith only [abs_nonneg θ]
  have halpha : 0 < lambda * (1 - θ) / (4 * θ ^ 2) := by positivity
  refine ⟨halpha, hB0, hB5, ?_, ?_, ?_⟩
  · calc
      |θ| * (1 + 2 / (1 - θ)) ≤ |θ| * 5 :=
        mul_le_mul_of_nonneg_left hB5 habs.le
      _ ≤ 5 * (1 + |θ|) ^ 2 := by nlinarith only [hkabs]
  · have hid : 1 / (|θ| * (lambda * (1 - θ) / (4 * θ ^ 2))) =
        (4 / lambda) * (|θ| / (1 - θ)) := by
      rw [hsqabs]
      field_simp [hθ0, hden.ne', hlambda.ne', habs.ne']
    rw [hid]
    have hr : |θ| / (1 - θ) ≤ 1 := (div_le_one hden).2 hratio
    exact (mul_le_mul_of_nonneg_left hr (by positivity)).trans_eq (mul_one _)
  · have hid : (1 + 2 / (1 - θ) + (1 - θ) / θ ^ 2) /
        (lambda * (1 - θ) / (4 * θ ^ 2)) =
        (4 / lambda) * (θ ^ 2 * ((1 + 2 / (1 - θ)) / (1 - θ)) + 1) := by
      field_simp [hθ0, hden.ne', hlambda.ne', habs.ne']
    rw [hid]
    have hquot : (1 + 2 / (1 - θ)) / (1 - θ) ≤ 10 :=
      (div_le_iff₀ hden).2 (by linarith only [hB5, hhalf])
    have hbound : θ ^ 2 * ((1 + 2 / (1 - θ)) / (1 - θ)) + 1 ≤
        11 * (1 + |θ|) ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left hquot (sq_nonneg θ)
      nlinarith only [hmul, hksq, hk1]
    calc
      _ ≤ (4 / lambda) * (11 * (1 + |θ|) ^ 2) :=
        mul_le_mul_of_nonneg_left hbound (by positivity)
      _ = _ := by ring

private theorem oneGain_gap {s g : ℝ} (_hs0 : 0 < s) (hs1 : s < 1)
    (hg0 : 0 < g) (hg1 : g < 1) :
    (g / 4) ^ (-2 * s) ≤ 16 * g ^ (-2 : ℝ) := by
  have hbase : 0 < g / 4 := by positivity
  have hbase1 : g / 4 ≤ 1 := by linarith only [hg1]
  have hcomp : (g / 4) ^ (-2 * s) ≤ (g / 4) ^ (-2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge hbase hbase1 (by linarith only [hs1])
  have hid : (g / 4) ^ (-2 : ℝ) = 16 * g ^ (-2 : ℝ) := by
    rw [Real.div_rpow hg0.le (by norm_num : (0 : ℝ) ≤ 4)]
    have hfour : (4 : ℝ) ^ (-2 : ℝ) = 1 / 16 := by
      norm_num [Real.rpow_neg, Real.rpow_two]
    rw [hfour]
    ring
  exact hcomp.trans_eq hid

/-- A globally nonnegative smooth cutoff has zero derivative wherever its
value is zero, including both outer endpoints. No endpoint-null convention
is needed for the weighted estimates. -/
private theorem oneGain_deriv_zero {chi : ℝ → ℝ}
    (hchi : ∀ t, 0 ≤ chi t) {t : ℝ} (ht : chi t = 0) : deriv chi t = 0 := by
  apply IsLocalMin.deriv_eq_zero
  exact Filter.Eventually.of_forall fun z => by rw [ht]; exact hchi z

/-- Quantitative temporal localization of the *actual* mass. -/
private theorem oneGain_weighted_mass
    {M chi : ℝ → ℝ} {J : Set ℝ} {D : ℝ}
    (hJ : MeasurableSet J) (_hD : 0 ≤ D)
    (hM : Integrable M (volume.restrict (Ioo (-1 : ℝ) 1)))
    (hM0 : ∀ᵐ t ∂volume.restrict (Ioo (-1 : ℝ) 1), 0 ≤ M t)
    (hchi : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) chi) (hrange : ∀ t, chi t ∈ Icc (0 : ℝ) 1)
    (hsupp : ∀ t ∉ J, chi t = 0)
    (hderiv : ∀ t, |deriv chi t| ≤ D) (hJI : J ⊆ Ioo (-1 : ℝ) 1) :
    Integrable (fun t => chi t * M t) (volume.restrict (Ioo (-1 : ℝ) 1)) ∧
    Integrable (fun t => |deriv chi t| * M t) (volume.restrict (Ioo (-1 : ℝ) 1)) ∧
    (∫ t in Ioo (-1 : ℝ) 1, chi t * M t) ≤ ∫ t in J, M t ∧
    (∫ t in Ioo (-1 : ℝ) 1, |deriv chi t| * M t) ≤ D * ∫ t in J, M t := by
  let μ := volume.restrict (Ioo (-1 : ℝ) 1)
  have hchiInt : Integrable (fun t => chi t * M t) μ :=
    hM.bdd_mul hchi.continuous.measurable.aestronglyMeasurable.restrict
      (Eventually.of_forall fun t => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hrange t).1]
        exact (hrange t).2)
  have hdmeas : Measurable (fun t => |deriv chi t|) :=
    ((hchi.continuous_deriv (by norm_num)).abs).measurable
  have hdInt : Integrable (fun t => |deriv chi t| * M t) μ :=
    hM.bdd_mul hdmeas.aestronglyMeasurable.restrict
      (Eventually.of_forall fun t => by simpa only [Real.norm_eq_abs, abs_abs] using hderiv t)
  have hIndicatorInt : Integrable (J.indicator M) μ := hM.indicator hJ
  have hid : (∫ t, J.indicator M t ∂μ) = ∫ t in J, M t := by
    rw [integral_indicator hJ, Measure.restrict_restrict hJ, inter_eq_left.mpr hJI]
  refine ⟨hchiInt, hdInt, ?_, ?_⟩
  · rw [← hid]
    apply integral_mono_ae hchiInt hIndicatorInt
    filter_upwards [hM0] with t ht
    by_cases htJ : t ∈ J
    · rw [indicator_of_mem htJ]
      exact (mul_le_mul_of_nonneg_right (hrange t).2 ht).trans_eq (one_mul _)
    · rw [indicator_of_notMem htJ, hsupp t htJ, zero_mul]
  · rw [← hid, ← integral_const_mul]
    apply integral_mono_ae hdInt (hIndicatorInt.const_mul D)
    filter_upwards [hM0] with t ht
    by_cases htJ : t ∈ J
    · rw [indicator_of_mem htJ]
      exact mul_le_mul_of_nonneg_right (hderiv t) ht
    · rw [indicator_of_notMem htJ, oneGain_deriv_zero (fun z => (hrange z).1) (hsupp t htJ)]
      simpa only [abs_zero, zero_mul, mul_zero] using (le_refl (0 : ℝ))

private theorem oneGain_prefactors
    {lambda Ct Cd s θ g : ℝ} (hlambda : 0 < lambda)
    (hCt : 0 < Ct) (hCd : 0 < Cd) (hs0 : 0 < s) (hs1 : s < 1)
    (hθ : θ ≤ 1 / 2) (hθ0 : θ ≠ 0) (hg0 : 0 < g) (hg1 : g < 1) :
    let A := (1 + 4 / lambda) * (1 + 2 * Ct + 176 * Cd)
    let alpha := lambda * (1 - θ) / (4 * θ ^ 2)
    let B := 1 + 2 / (1 - θ)
    let q := (1 - θ) / θ ^ 2
    1 ≤ A ∧
      2 * Ct / g + |θ| * (Cd * B * (g / 4) ^ (-2 * s)) ≤
        A * (1 + |θ|) ^ 2 * g ^ (-2 : ℝ) ∧
      (1 / (|θ| * alpha)) * (2 * Ct / g) +
          (Cd * (B + q) / alpha) * (g / 4) ^ (-2 * s) ≤
        A * (1 + |θ|) ^ 2 * g ^ (-2 : ℝ) := by
  dsimp only
  obtain ⟨halpha, hB0, hB5, habsB, hinv, hratio⟩ :=
    oneGain_coefficients hlambda hθ hθ0
  have hgap := oneGain_gap hs0 hs1 hg0 hg1
  have hk : 1 ≤ (1 + |θ|) ^ 2 := by nlinarith only [abs_nonneg θ, sq_nonneg |θ|]
  have hgpow : 0 < g ^ (-2 : ℝ) := Real.rpow_pos_of_pos hg0 _
  have hg1inv : 1 / g ≤ g ^ (-2 : ℝ) := by
    rw [Real.rpow_neg hg0.le, Real.rpow_two]
    have hsqle : g ^ 2 ≤ g := by
      simpa only [pow_two, mul_one] using
        mul_le_mul_of_nonneg_left hg1.le hg0.le
    simpa only [one_div] using
      one_div_le_one_div_of_le (sq_pos_of_pos hg0) hsqle
  have ht : 2 * Ct / g ≤ 2 * Ct * ((1 + |θ|) ^ 2 * g ^ (-2 : ℝ)) := by
    calc
      _ = (2 * Ct) * (1 / g) := by ring
      _ ≤ (2 * Ct) * g ^ (-2 : ℝ) := mul_le_mul_of_nonneg_left hg1inv (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hk hgpow.le) (by positivity)
  have hA1 : 1 ≤ (1 + 4 / lambda) * (1 + 2 * Ct + 176 * Cd) := by
    have ha : 0 < 4 / lambda := by positivity
    have hb : 0 < 2 * Ct + 176 * Cd := by positivity
    nlinarith only [ha, hb, mul_pos ha hb]
  have hAleft : 2 * Ct + 80 * Cd ≤
      (1 + 4 / lambda) * (1 + 2 * Ct + 176 * Cd) := by
    have hnonneg : 0 ≤ (4 / lambda) * (1 + 2 * Ct + 176 * Cd) := by positivity
    nlinarith only [hnonneg, hCd]
  have hAright : (4 / lambda) * (2 * Ct + 176 * Cd) ≤
      (1 + 4 / lambda) * (1 + 2 * Ct + 176 * Cd) := by
    have hnonneg : 0 ≤ 4 / lambda := by positivity
    nlinarith only [hnonneg, hCt, hCd]
  refine ⟨hA1, ?_, ?_⟩
  · have he : |θ| * (Cd * (1 + 2 / (1 - θ)) * (g / 4) ^ (-2 * s)) ≤
        80 * Cd * ((1 + |θ|) ^ 2 * g ^ (-2 : ℝ)) := by
      calc
        _ = Cd * (|θ| * (1 + 2 / (1 - θ))) * (g / 4) ^ (-2 * s) := by ring
        _ ≤ Cd * (5 * (1 + |θ|) ^ 2) * (16 * g ^ (-2 : ℝ)) := by
          gcongr
        _ = _ := by ring
    calc
      _ ≤ (2 * Ct + 80 * Cd) * ((1 + |θ|) ^ 2 * g ^ (-2 : ℝ)) := by
        nlinarith only [ht, he]
      _ ≤ _ := by simpa only [mul_assoc] using
        mul_le_mul_of_nonneg_right hAleft (by positivity : 0 ≤ (1 + |θ|) ^ 2 * g ^ (-2 : ℝ))
  · have he : (Cd * (1 + 2 / (1 - θ) + (1 - θ) / θ ^ 2) /
          (lambda * (1 - θ) / (4 * θ ^ 2))) * (g / 4) ^ (-2 * s) ≤
        (4 / lambda) * (176 * Cd) * ((1 + |θ|) ^ 2 * g ^ (-2 : ℝ)) := by
      calc
        _ = Cd * ((1 + 2 / (1 - θ) + (1 - θ) / θ ^ 2) /
          (lambda * (1 - θ) / (4 * θ ^ 2))) * (g / 4) ^ (-2 * s) := by ring
        _ ≤ Cd * ((44 / lambda) * (1 + |θ|) ^ 2) * (16 * g ^ (-2 : ℝ)) := by
          gcongr
        _ = _ := by ring
    have htime : (1 / (|θ| * (lambda * (1 - θ) / (4 * θ ^ 2)))) * (2 * Ct / g) ≤
        (4 / lambda) * (2 * Ct) * ((1 + |θ|) ^ 2 * g ^ (-2 : ℝ)) := by
      calc
        _ ≤ (4 / lambda) * (2 * Ct * ((1 + |θ|) ^ 2 * g ^ (-2 : ℝ))) := by
          gcongr
        _ = _ := by ring
    calc
      _ ≤ ((4 / lambda) * (2 * Ct + 176 * Cd)) *
          ((1 + |θ|) ^ 2 * g ^ (-2 : ℝ)) := by nlinarith only [he, htime]
      _ ≤ _ := by simpa only [mul_assoc] using
        mul_le_mul_of_nonneg_right hAright (by positivity : 0 ≤ (1 + |θ|) ^ 2 * g ^ (-2 : ℝ))

/-- The actual signed-power ONE-GAIN producer. All constants precede the
kernel, raw solution, original extended tail exponent, ε, θ and geometry.
The source moment is proved integrable from the natural weak class. -/
theorem publicWeak_unit_signed_power_gain
    {d : ℕ} (hd : 0 < d) {s lambda Lambda : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1)
    (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda) :
    ∃ gamma C : ℝ, 1 < gamma ∧ gamma < 2 ∧ 1 ≤ C ∧
      ∀ (K : Kernel d), IsEllipticKernel s lambda Lambda K →
      ∀ u : SpaceTime d → ℝ,
        IsWeakSolution s K (Ioo (-1 : ℝ) 1)
          (Metric.ball (0 : Space d) (16 / 7)) u 0 →
        ∀ pTail : ℝ≥0∞, 2 ≤ pTail →
          tailTimeNorm pTail (Ioo (-1 : ℝ) 1) s (8 / 7) 0 u < ∞ →
          (∀ᵐ z ∂volume.restrict (Ioo (-1 : ℝ) 1 ×ˢ (univ : Set (Space d))), 0 ≤ u z) →
          ∀ ε θ : ℝ, 0 < ε → θ ≤ 1 / 2 → θ ≠ 0 →
          ∀ c : ℝ, c ∈ Icc (-1 / 2 : ℝ) (1 / 2) →
          ∀ r R : ℝ, 0 < r → r < R → R < 1 →
          let Qr := Ioo (c - r / 2) (c + r / 2) ×ˢ Metric.ball (0 : Space d) (r / 2)
          let QR := Ioo (c - R / 2) (c + R / 2) ×ˢ Metric.ball (0 : Space d) (R / 2)
          Integrable (fun z => (u z + ε) ^ θ) (volume.restrict QR) ∧
          eLpNorm (fun z => (u z + ε) ^ θ) (ENNReal.ofReal gamma) (volume.restrict Qr) ≤
            ENNReal.ofReal (C * (1 + |θ|) ^ 2 * (R - r) ^ (-2 : ℝ)) *
              eLpNorm (fun z => (u z + ε) ^ θ) 1 (volume.restrict QR) := by
  obtain ⟨q, Cs, hq2, hq4, hCs, hSob⟩ := parabolic_mass_energy_gain_exists hd s hs0 hs1
  obtain ⟨Ct, hCt, hTimeCut⟩ := exists_centered_time_cutoff
  obtain ⟨Ceta, hCeta, Cd, hCd, hPower⟩ :=
    publicWeak_nested_power_time_bounds hd hs0 hs1 hlambda hLambda
  let A := (1 + 4 / lambda) * (1 + 2 * Ct + 176 * Cd)
  let C := max 1 ((2 * Cs) ^ (2 / q) * A)
  refine ⟨q / 2, C, by linarith only [hq2], by linarith only [hq4], le_max_left _ _, ?_⟩
  intro K hK u hu pTail hpTail htail hu0 ε θ hε hθ hθ0 c hc r R hr hrR hR
  dsimp only
  let I : Set ℝ := Ioo (-1) 1
  let J : Set ℝ := Ioo (c - R / 2) (c + R / 2)
  let B : Set (Space d) := Metric.ball 0 2
  let S : Set (Space d) := Metric.ball 0 (R / 2)
  let Qr : Set (SpaceTime d) := Ioo (c - r / 2) (c + r / 2) ×ˢ Metric.ball 0 (r / 2)
  let QR : Set (SpaceTime d) := J ×ˢ S
  let μ : Measure ℝ := volume.restrict I
  have hRpos : 0 < R := hr.trans hrR
  have hgap : 0 < R - r := sub_pos.mpr hrR
  have hgap1 : R - r < 1 := by linarith only [hr, hR]
  have hθlt : θ < 1 := by linarith only [hθ]
  have hthetaDen : 0 < 1 - θ := sub_pos.mpr hθlt
  have hJI : J ⊆ I := by
    intro t ht
    exact ⟨by dsimp only [J, I] at *; linarith only [ht.1, hc.1, hR],
      by dsimp only [J, I] at *; linarith only [ht.2, hc.2, hR]⟩
  have hQrI : Qr ⊆ I ×ˢ (univ : Set (Space d)) := by
    intro z hz
    refine ⟨?_, mem_univ _⟩
    exact hJI ⟨by linarith only [hz.1.1, hrR], by linarith only [hz.1.2, hrR]⟩
  have hSP : S ⊆ Metric.ball (0 : Space d) (16 / 7) := by
    intro x hx
    change dist x 0 < 16 / 7
    have hi : dist x 0 < R / 2 := hx
    linarith only [hi, hR]
  have hSB : S ⊆ B := by
    intro x hx
    change dist x 0 < 2
    have hi : dist x 0 < R / 2 := hx
    linarith only [hi, hR]
  obtain ⟨eta, hetaSmooth, hetaRange, hetaOne, hetaCompact, hetaSupp, hetaLip, hPDE⟩ :=
    hPower (0 : Space d) 1 zero_lt_one (r / 2) (R / 2)
      (by positivity) (by linarith only [hrR]) (by linarith only [hR])
  obtain ⟨h, hhCont, hhTrace, hh0, hData⟩ :=
    hPDE (-1) 1 (by norm_num) K hK u
      (by simpa only [mul_one] using hu) pTail hpTail
      (by simpa only [mul_one] using htail) hu0
  obtain ⟨chi, hchiSmooth, hchiRange, hchiOne, hchiZero, hchiDeriv⟩ :=
    hTimeCut c (r / 2) (R / 2) (by positivity) (by linarith only [hrR])
  have hchiDerivative (t : ℝ) : |deriv chi t| ≤ 2 * Ct / (R - r) := by
    have hid : Ct / (R / 2 - r / 2) = 2 * Ct / (R - r) := by
      rw [show R / 2 - r / 2 = (R - r) / 2 by ring, div_div_eq_mul_div]
      ring
    simpa only [hid] using hchiDeriv t
  have hchiLeft : chi (-1) = 0 := hchiZero _ (by
    intro ht; have hx := hJI ht; exact (lt_irrefl (-1 : ℝ)) hx.1)
  have hchiRight : chi 1 = 0 := hchiZero _ (by
    intro ht; have hx := hJI ht; exact (lt_irrefl (1 : ℝ)) hx.2)
  let M : ℝ → ℝ := fun t => ∫ x in S, (u (t, x) + ε) ^ θ
  let D : ℝ → ℝ := fun t => (fractionalEnergy s univ univ
    (fun x => eta x * (u (t, x) + ε) ^ (θ / 2))).toReal
  let H : ℝ → ℝ := fun t => ∫ x in B,
    eta x ^ 2 * (((h t : Space d → ℝ) x + ε) ^ θ)
  let alpha := lambda * (1 - θ) / (4 * θ ^ 2)
  let Btheta := 1 + 2 / (1 - θ)
  let qtheta := (1 - θ) / θ ^ 2
  let delta := (R - r) / 4
  let kappa := A * (1 + |θ|) ^ 2 * (R - r) ^ (-2 : ℝ)
  have hdelta : (R / 2 - r / 2) / 2 = delta := by dsimp only [delta]; ring
  simp only [mul_one] at hData hhTrace hh0
  obtain ⟨hMint, hEint, hDint, hRawHs, hH0, hHM, hHac, hBalance, hWeighted⟩ :=
    hData ε θ hε hθlt hθ0
  change Integrable M μ at hMint
  change Integrable D μ at hDint
  change (∀ t ∈ Icc (-1 : ℝ) 1, 0 ≤ H t) at hH0
  change (∀ᵐ t ∂μ, H t ≤ M t) at hHM
  obtain ⟨hSup, hEnergy⟩ := hWeighted chi
    (hchiSmooth.of_le (by norm_num)) (fun t _ => (hchiRange t).1) hchiLeft hchiRight
  simp only [hdelta] at hSup hEnergy
  have hum : AEStronglyMeasurable u
      (volume.restrict (I ×ˢ (univ : Set (Space d)))) := hu.2.2.2.1
  -- A globally measurable nonnegative model is constructed here, after the
  -- original trace has been selected and without altering the weak equation.
  let V : SpaceTime d → ℝ := fun z => max (hum.mk u z) 0 + ε
  have hVmeas : Measurable V := (hum.measurable_mk.max measurable_const).add measurable_const
  have hVpos (z : SpaceTime d) : 0 < V z :=
    add_pos_of_nonneg_of_pos (le_max_right _ _) hε
  have hVrep : (fun z => u z + ε) =ᵐ[volume.restrict (I ×ˢ (univ : Set (Space d)))] V := by
    filter_upwards [hum.ae_eq_mk, hu0] with z hz hz0
    dsimp only [V]
    rw [← hz, max_eq_left hz0]
  have hVslice : ∀ᵐ t ∂μ, (fun x => u (t, x) + ε) =ᵐ[volume] (fun x => V (t, x)) := by
    simpa only [Measure.restrict_univ, Filter.EventuallyEq] using
      ae_slices_of_ae_spacetime_restrict hVrep
  have hu0slice : ∀ᵐ t ∂μ, ∀ᵐ x ∂volume, 0 ≤ u (t, x) := by
    simpa only [Measure.restrict_univ] using ae_slices_of_ae_spacetime_restrict hu0
  have hM0 : ∀ᵐ t ∂μ, 0 ≤ M t := by
    filter_upwards [hu0slice] with t ht
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_of_ae ht] with x hx
    exact Real.rpow_nonneg (by linarith only [hx, hε]) θ
  let F : ℝ := ∫ z in QR, (u z + ε) ^ θ
  have hQRall : QR ⊆ I ×ˢ (univ : Set (Space d)) := prod_mono hJI (subset_univ _)
  obtain ⟨hPowerInt, hF0, hFubini⟩ :=
    unit_power_source_moment (c := c) (R := R) K u hε hθlt hu hu0 hJI hSP
  obtain ⟨hchiMInt, hdchiMInt, hchiMass, hdchiMass⟩ :=
    oneGain_weighted_mass measurableSet_Ioo (by positivity : 0 ≤ 2 * Ct / (R - r))
      hMint hM0 hchiSmooth hchiRange hchiZero hchiDerivative hJI
  rw [← hFubini] at hchiMass hdchiMass
  have halpha : 0 < alpha := (oneGain_coefficients hlambda hθ hθ0).1
  obtain ⟨hA1, hSupCoefficient, hEnergyCoefficient⟩ :=
    oneGain_prefactors hlambda hCt hCd hs0 hs1 hθ hθ0 hgap hgap1
  change 1 ≤ A at hA1
  have hk1 : 1 ≤ kappa := by
    have hpow : 1 ≤ (R - r) ^ (-2 : ℝ) := by
      rw [Real.rpow_neg hgap.le, Real.rpow_two]
      apply (one_le_inv₀ (sq_pos_of_pos hgap)).2
      simpa only [pow_two, one_mul] using mul_self_le_mul_self hgap.le hgap1.le
    have hk : 1 ≤ (1 + |θ|) ^ 2 := by nlinarith only [abs_nonneg θ, sq_nonneg |θ|]
    have hAk : 1 ≤ A * (1 + |θ|) ^ 2 := by
      simpa only [one_mul] using
        mul_le_mul hA1 hk zero_le_one (le_trans zero_le_one hA1)
    dsimp only [kappa]
    simpa only [one_mul] using
      mul_le_mul hAk hpow zero_le_one (le_trans zero_le_one hAk)
  have hk0 : 0 ≤ kappa := le_trans zero_le_one hk1
  have hB := (oneGain_coefficients hlambda hθ hθ0).2.1
  have hqtheta : 0 ≤ qtheta := by dsimp only [qtheta]; positivity
  have hdelta0 : 0 ≤ delta := by dsimp only [delta]; positivity
  obtain ⟨hchiH, hchiDInt, hchiD⟩ := unit_power_weighted_budgets hCd hB hqtheta hdelta0
    halpha hF0 chi H M D hchiSmooth hchiRange hSupCoefficient hEnergyCoefficient
    hchiMInt hdchiMInt hchiMass hdchiMass hDint hSup hEnergy
  -- W is a globally measurable field. Its Hs membership is obtained by
  -- scalar multiplication and AE transfer from the actual PDE Hs field.
  let W : SpaceTime d → ℝ := fun z => Real.sqrt (chi z.1) * eta z.2 * V z ^ (θ / 2)
  have hetaS : Function.support eta ⊆ S := by
    intro x hx
    have hi : dist x 0 < (r / 2 + R / 2) / 2 := hetaSupp (subset_tsupport eta hx)
    change dist x 0 < R / 2
    linarith only [hi, hrR]
  obtain ⟨hWmeas, hWHs, hMassS, hMassInt, hMassL, hWenergyInt, hWenergy⟩ :=
    unit_power_sobolev_inputs hR hε chi eta hchiSmooth hetaSmooth hchiRange u V hVmeas
      hVpos h M hetaS hSB hVslice hu0slice hhTrace hRawHs hHM hchiMInt hchiMass
      hchiH hchiDInt hchiD
  obtain ⟨hWfinite, hWgain⟩ := hSob I W hWmeas hWHs (kappa * F) F (kappa * F)
    (mul_nonneg hk0 hF0) hF0 (mul_nonneg hk0 hF0)
    hMassS hMassInt hMassL hWenergyInt hWenergy
  refine ⟨hPowerInt, ?_⟩
  exact unit_power_norm_gain hq2 hCs hgap hε chi eta u V hVpos hchiOne hetaOne hQrI hQRall
    hu0 hVrep hPowerInt hF0 hk1 hWmeas hWgain

/-- Pure norm algebra, used only after the PDE producer above. The source
moment hypothesis here is discharged by its actual integrability output. -/
private theorem oneGain_unpower
    {X : Type*} [MeasurableSpace X] {μ ν : Measure X} {f : X → ℝ}
    (hfμ : AEStronglyMeasurable f μ) (hfν : AEStronglyMeasurable f ν)
    {p gamma B : ℝ} (hp : 0 < p) (hgamma : 0 < gamma)
    (hInt : Integrable (fun x => ‖f x‖ ^ p) ν)
    (hGain : eLpNorm (fun x => ‖f x‖ ^ p) (ENNReal.ofReal gamma) μ ≤
      ENNReal.ofReal B * eLpNorm (fun x => ‖f x‖ ^ p) 1 ν) :
    eLpNorm f (ENNReal.ofReal p) ν < ∞ ∧
      eLpNorm f (ENNReal.ofReal (p * gamma)) μ ≤
        ENNReal.ofReal B ^ (1 / p) * eLpNorm f (ENNReal.ofReal p) ν := by
  have hFinite := (memLp_one_iff_integrable.2 hInt).eLpNorm_lt_top
  rw [eLpNorm_norm_rpow f hfν hp, one_mul] at hFinite
  refine ⟨(ENNReal.rpow_lt_top_iff_of_pos hp).1 hFinite, ?_⟩
  rw [eLpNorm_norm_rpow f hfμ hp, eLpNorm_norm_rpow f hfν hp,
    one_mul, ← ENNReal.ofReal_mul hgamma.le, mul_comm gamma p] at hGain
  have hz := ENNReal.rpow_le_rpow hGain (by positivity : 0 ≤ 1 / p)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity : 0 ≤ 1 / p)] at hz
  simp only [← ENNReal.rpow_mul, mul_one_div_cancel hp.ne', ENNReal.rpow_one] at hz
  exact hz

/-- Both requested reverse families on proper centered unit cylinders, with
m=2. Source p-norm finiteness is an output. The original extended tail permits
pTail=∞; no finite-real-tail replacement or extra source moment is assumed. -/
theorem publicWeak_unit_power_reverse_gain
    {d : ℕ} (hd : 0 < d) {s lambda Lambda : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1)
    (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda) :
    ∃ gamma C m : ℝ, 1 < gamma ∧ gamma < 2 ∧ 1 ≤ C ∧ 0 < m ∧
      ∀ (K : Kernel d), IsEllipticKernel s lambda Lambda K →
      ∀ u : SpaceTime d → ℝ,
        IsWeakSolution s K (Ioo (-1 : ℝ) 1)
          (Metric.ball (0 : Space d) (16 / 7)) u 0 →
        ∀ pTail : ℝ≥0∞, 2 ≤ pTail →
          tailTimeNorm pTail (Ioo (-1 : ℝ) 1) s (8 / 7) 0 u < ∞ →
          (∀ᵐ z ∂volume.restrict (Ioo (-1 : ℝ) 1 ×ˢ (univ : Set (Space d))), 0 ≤ u z) →
          ∀ ε : ℝ, 0 < ε →
          ∀ c : ℝ, c ∈ Icc (-1 / 2 : ℝ) (1 / 2) →
          ∀ r R : ℝ, 0 < r → r < R → R < 1 →
          let Qr := Ioo (c - r / 2) (c + r / 2) ×ˢ Metric.ball (0 : Space d) (r / 2)
          let QR := Ioo (c - R / 2) (c + R / 2) ×ˢ Metric.ball (0 : Space d) (R / 2)
          (∀ p : ℝ, 0 < p → p ≤ 1 / 2 →
            eLpNorm (fun z => u z + ε) (ENNReal.ofReal p) (volume.restrict QR) < ∞ ∧
            eLpNorm (fun z => u z + ε) (ENNReal.ofReal (p * gamma)) (volume.restrict Qr) ≤
              ENNReal.ofReal (C * (R - r) ^ (-m)) ^ (1 / p) *
                eLpNorm (fun z => u z + ε) (ENNReal.ofReal p) (volume.restrict QR)) ∧
          (∀ p : ℝ, 0 < p →
            eLpNorm (fun z => (u z + ε)⁻¹) (ENNReal.ofReal p) (volume.restrict QR) < ∞ ∧
            eLpNorm (fun z => (u z + ε)⁻¹) (ENNReal.ofReal (p * gamma)) (volume.restrict Qr) ≤
              ENNReal.ofReal (C * (1 + p) ^ m * (R - r) ^ (-m)) ^ (1 / p) *
                eLpNorm (fun z => (u z + ε)⁻¹) (ENNReal.ofReal p) (volume.restrict QR)) := by
  obtain ⟨gamma, C0, hgamma1, hgamma2, hC0, hSigned⟩ :=
    publicWeak_unit_signed_power_gain hd hs0 hs1 hlambda hLambda
  have hC0pos : 0 < C0 := lt_of_lt_of_le zero_lt_one hC0
  refine ⟨gamma, 4 * C0, 2, hgamma1, hgamma2, by linarith only [hC0], by norm_num, ?_⟩
  intro K hK u hu pTail hpTail htail hu0 ε hε c hc r R hr hrR hR
  dsimp only
  let I : Set ℝ := Ioo (-1) 1
  let Qr : Set (SpaceTime d) := Ioo (c - r / 2) (c + r / 2) ×ˢ Metric.ball 0 (r / 2)
  let QR : Set (SpaceTime d) := Ioo (c - R / 2) (c + R / 2) ×ˢ Metric.ball 0 (R / 2)
  let P : Set (SpaceTime d) := I ×ˢ (univ : Set (Space d))
  have hgap : 0 < R - r := sub_pos.mpr hrR
  have hQrP : Qr ⊆ P := by
    intro z hz
    refine ⟨⟨?_, ?_⟩, mem_univ _⟩ <;>
      linarith only [hz.1.1, hz.1.2, hc.1, hc.2, hrR, hR]
  have hQRP : QR ⊆ P := by
    intro z hz
    refine ⟨⟨?_, ?_⟩, mem_univ _⟩ <;>
      linarith only [hz.1.1, hz.1.2, hc.1, hc.2, hR]
  have hum : AEStronglyMeasurable u (volume.restrict P) := hu.2.2.2.1
  have haMeas : AEStronglyMeasurable (fun z => u z + ε) (volume.restrict P) :=
    hum.add aestronglyMeasurable_const
  have haμ := haMeas.mono_measure (Measure.restrict_mono hQrP le_rfl)
  have haν := haMeas.mono_measure (Measure.restrict_mono hQRP le_rfl)
  have haPos : ∀ᵐ z ∂volume.restrict P, 0 < u z + ε := by
    filter_upwards [hu0] with z hz
    linarith only [hz, hε]
  constructor
  · intro p hp hpHalf
    obtain ⟨hInt, hGain⟩ := hSigned K hK u hu pTail hpTail htail hu0
      ε p hε hpHalf hp.ne' c hc r R hr hrR hR
    have heq : (fun z => (u z + ε) ^ p) =ᵐ[volume.restrict P]
        (fun z => ‖u z + ε‖ ^ p) := by
      filter_upwards [haPos] with z hz
      rw [Real.norm_eq_abs, abs_of_pos hz]
    have heqμ := ae_restrict_of_ae_restrict_of_subset hQrP heq
    have heqν := ae_restrict_of_ae_restrict_of_subset hQRP heq
    rw [eLpNorm_congr_ae heqμ, eLpNorm_congr_ae heqν] at hGain
    obtain ⟨hFinite, hEstimate⟩ := oneGain_unpower haμ haν hp
      (lt_trans zero_lt_one hgamma1) (hInt.congr heqν) hGain
    refine ⟨hFinite, hEstimate.trans ?_⟩
    refine mul_le_mul_left ?_ _
    apply ENNReal.rpow_le_rpow _ (by positivity : 0 ≤ 1 / p)
    apply ENNReal.ofReal_le_ofReal
    rw [abs_of_pos hp]
    have hpoly : (1 + p) ^ 2 ≤ 4 := by
      have hsum0 : 0 ≤ 1 + p := by linarith only [hp]
      have hsum2 : 1 + p ≤ 2 := by linarith only [hpHalf]
      nlinarith only [mul_self_le_mul_self hsum0 hsum2]
    calc
      C0 * (1 + p) ^ 2 * (R - r) ^ (-2 : ℝ) ≤
          C0 * 4 * (R - r) ^ (-2 : ℝ) := by gcongr
      _ = (4 * C0) * (R - r) ^ (-2 : ℝ) := by ring
  · intro p hp
    obtain ⟨hInt, hGain⟩ := hSigned K hK u hu pTail hpTail htail hu0
      ε (-p) hε (by linarith only [hp]) (neg_ne_zero.mpr hp.ne') c hc r R hr hrR hR
    have heq : (fun z => (u z + ε) ^ (-p)) =ᵐ[volume.restrict P]
        (fun z => ‖(u z + ε)⁻¹‖ ^ p) := by
      filter_upwards [haPos] with z hz
      rw [Real.rpow_neg_eq_inv_rpow, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hz)]
    have heqμ := ae_restrict_of_ae_restrict_of_subset hQrP heq
    have heqν := ae_restrict_of_ae_restrict_of_subset hQRP heq
    rw [eLpNorm_congr_ae heqμ, eLpNorm_congr_ae heqν] at hGain
    have hiMeas : AEStronglyMeasurable (fun z => (u z + ε)⁻¹) (volume.restrict P) :=
      haMeas.aemeasurable.inv.aestronglyMeasurable
    obtain ⟨hFinite, hEstimate⟩ := oneGain_unpower
      (hiMeas.mono_measure (Measure.restrict_mono hQrP le_rfl))
      (hiMeas.mono_measure (Measure.restrict_mono hQRP le_rfl)) hp
      (lt_trans zero_lt_one hgamma1) (hInt.congr heqν) hGain
    refine ⟨hFinite, hEstimate.trans ?_⟩
    refine mul_le_mul_left ?_ _
    apply ENNReal.rpow_le_rpow _ (by positivity : 0 ≤ 1 / p)
    apply ENNReal.ofReal_le_ofReal
    rw [abs_neg, abs_of_pos hp, Real.rpow_two]
    have hpoly0 : 0 ≤ (1 + p) ^ 2 * (R - r) ^ (-2 : ℝ) := by positivity
    have hC : C0 ≤ 4 * C0 := by linarith only [hC0]
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hC hpoly0

end MathLeanDirichletHeatKernelBounds.Internal.Interior

end
