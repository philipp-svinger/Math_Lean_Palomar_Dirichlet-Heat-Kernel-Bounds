/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Estimates.NestedBallCutoffWeightedEnergy
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Estimates.NestedTimeCutoff
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.MixedNormRestriction
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.RadialIntegrals

/-! The natural finite two-radius inner estimate, obtained by transferring the
actual weighted balance to the cylinder where both cutoffs equal one. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ENNReal Interval

variable {d : ℕ}

private theorem nestedCutoff_massCoefficient_bound
    {s R delta Ctime : ℝ} (hR : 0 < R) (hdelta : 0 < delta)
    (hdeltaR : delta ≤ R) (hs : 0 < s) (hd : 0 < d)
    (hCtime : 0 ≤ Ctime) :
    Ctime * R ^ (2 - 2 * s) / delta ^ 2 + delta ^ (-2 * s) ≤
      (Ctime + 1) * (R / delta) ^ (2 * (d : ℝ) + 2 * s + 2) *
        R ^ (-2 * s) := by
  let ratio : ℝ := R / delta
  have hratio : 1 ≤ ratio := by
    dsimp [ratio]
    exact (one_le_div hdelta).2 hdeltaR
  have hRsplit : R ^ (2 - 2 * s) = R ^ (-2 * s) * R ^ (2 : ℕ) := by
    calc
      R ^ (2 - 2 * s) = R ^ ((-2 * s) + (2 : ℝ)) := by
        congr 1
        ring
      _ = R ^ (-2 * s) * R ^ (2 : ℝ) := Real.rpow_add hR (-2 * s) (2 : ℝ)
      _ = R ^ (-2 * s) * R ^ (2 : ℕ) := by rw [Real.rpow_two]
  have hfirst : R ^ (2 - 2 * s) / delta ^ 2 =
      R ^ (-2 * s) * ratio ^ (2 : ℕ) := by
    dsimp [ratio]
    rw [hRsplit, div_pow]
    ring
  have hnegative : delta ^ (-2 * s) = (delta ^ (2 * s))⁻¹ := by
    rw [show -2 * s = -(2 * s) by ring, Real.rpow_neg hdelta.le (2 * s)]
  have hsecond : R ^ (-2 * s) * ratio ^ (2 * s) = delta ^ (-2 * s) := by
    dsimp [ratio]
    calc
      _ = R ^ (-2 * s) * (R ^ (2 * s) / delta ^ (2 * s)) := by
        rw [Real.div_rpow hR.le hdelta.le]
      _ = (R ^ (-2 * s) * R ^ (2 * s)) / delta ^ (2 * s) := by ring
      _ = 1 / delta ^ (2 * s) := by
        rw [← Real.rpow_add hR]
        simp
      _ = delta ^ (-2 * s) := by
        rw [hnegative]
        ring
  have hdc : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  have hP2 : (2 : ℝ) ≤ 2 * (d : ℝ) + 2 * s + 2 := by linarith only [hdc, hs]
  have hP2s : 2 * s ≤ 2 * (d : ℝ) + 2 * s + 2 := by linarith only [hdc]
  have hratio2 : ratio ^ (2 : ℕ) ≤ ratio ^
      (2 * (d : ℝ) + 2 * s + 2) := by
    rw [← Real.rpow_natCast ratio 2]
    exact Real.rpow_le_rpow_of_exponent_le hratio hP2
  have hratio2s := Real.rpow_le_rpow_of_exponent_le hratio hP2s
  have hRpow0 : 0 ≤ R ^ (-2 * s) := Real.rpow_nonneg hR.le _
  calc
    _ = Ctime * (R ^ (2 - 2 * s) / delta ^ 2) + delta ^ (-2 * s) := by ring
    _ = Ctime * (R ^ (-2 * s) * ratio ^ (2 : ℕ)) +
          R ^ (-2 * s) * ratio ^ (2 * s) := by rw [hfirst, hsecond]
    _ ≤ Ctime * (R ^ (-2 * s) *
          (R / delta) ^ (2 * (d : ℝ) + 2 * s + 2)) +
          R ^ (-2 * s) * (R / delta) ^ (2 * (d : ℝ) + 2 * s + 2) := by
      have h1 := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hratio2 hRpow0) hCtime
      have h2 := mul_le_mul_of_nonneg_left hratio2s hRpow0
      exact add_le_add h1 h2
    _ = (Ctime + 1) * (R / delta) ^
          (2 * (d : ℝ) + 2 * s + 2) * R ^ (-2 * s) := by ring

private theorem nestedCutoff_tailCoefficient_bound
    (hd : 0 < d) {s R delta sigma : ℝ} (hs : 0 < s)
    (hR : 0 < R) (hdelta : 0 < delta) (hdeltaR : delta ≤ R)
    (hsigma : 0 < sigma) (hsigmaR : sigma ≤ R) (x₀ : Space d) :
    (((2 * sigma / delta) ^ ((d : ℝ) + 2 * s) *
        (R / 2) ^ (-2 * s)) ^ 2 / delta ^ (-2 * s) *
      (volume : Measure (Space d)).real (Metric.ball x₀ sigma)) ≤
      (2 : ℝ) ^ (2 * ((d : ℝ) + 2 * s)) * (2 : ℝ) ^ (4 * s) *
        (volume : Measure (Space d)).real (Metric.ball 0 1) *
        (R / delta) ^ (2 * (d : ℝ) + 2 * s + 2) * R ^ ((d : ℝ) - 2 * s) := by
  let ratio : ℝ := R / delta
  let alpha : ℝ := (d : ℝ) + 2 * s
  have hratio : 1 ≤ ratio := by
    dsimp [ratio]
    exact (one_le_div hdelta).2 hdeltaR
  have hratio0 : 0 < ratio := lt_of_lt_of_le zero_lt_one hratio
  have hdeltaEq : delta = R / ratio := by
    dsimp [ratio]
    field_simp [hdelta.ne', hR.ne']
  have hbase : 2 * sigma / delta ≤ 2 * ratio := by
    calc
      2 * sigma / delta ≤ 2 * R / delta :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hsigmaR (by norm_num : (0 : ℝ) ≤ 2)) hdelta.le
      _ = 2 * ratio := by dsimp [ratio]; ring
  have halpha : 0 < alpha := by dsimp [alpha]; positivity
  have hRhalf : 0 < R / 2 := by positivity
  have hG : (2 * sigma / delta) ^ alpha * (R / 2) ^ (-2 * s) ≤
      (2 * ratio) ^ alpha * (R / 2) ^ (-2 * s) := by
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (by positivity) hbase halpha.le)
      (Real.rpow_nonneg hRhalf.le _)
  have hG0 : 0 ≤ (2 * sigma / delta) ^ alpha * (R / 2) ^ (-2 * s) := by
    positivity
  have hG'0 : 0 ≤ (2 * ratio) ^ alpha * (R / 2) ^ (-2 * s) := by
    positivity
  have hGsquared := (sq_le_sq₀ hG0 hG'0).2 hG
  have hvolume : sigma ^ d ≤ R ^ d :=
    pow_le_pow_left₀ (le_of_lt hsigma) hsigmaR d
  have hV1 : 0 ≤ (volume : Measure (Space d)).real (Metric.ball 0 1) :=
    measureReal_nonneg
  have hcoefficient :
      ((2 * sigma / delta) ^ alpha * (R / 2) ^ (-2 * s)) ^ 2 /
          delta ^ (-2 * s) *
        (volume : Measure (Space d)).real (Metric.ball x₀ sigma) ≤
      ((2 * ratio) ^ alpha * (R / 2) ^ (-2 * s)) ^ 2 /
          delta ^ (-2 * s) * (R ^ d *
            (volume : Measure (Space d)).real (Metric.ball 0 1) ) := by
    rw [ball_volume_real_eq_radius_pow hd x₀ hsigma]
    calc
      _ ≤ (((2 * ratio) ^ alpha * (R / 2) ^ (-2 * s)) ^ 2 /
            delta ^ (-2 * s)) * (sigma ^ d *
              (volume : Measure (Space d)).real (Metric.ball 0 1)) := by
        exact mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right hGsquared (by positivity))
          (mul_nonneg (pow_nonneg (le_of_lt hsigma) _) hV1)
      _ ≤ _ := by
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hvolume hV1) (by positivity)
  have hGidentity :
      ((2 * ratio) ^ alpha * (R / 2) ^ (-2 * s)) ^ 2 =
        (2 : ℝ) ^ (2 * alpha) * ratio ^ (2 * alpha) *
          R ^ (-4 * s) * (2 : ℝ) ^ (4 * s) := by
    have hTwoInv : (2 : ℝ) ^ (-4 * s) = ((2 : ℝ) ^ (4 * s))⁻¹ := by
      rw [show -4 * s = -(4 * s) by ring,
        Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2) (4 * s)]
    have hsqPower (x e : ℝ) (hx : 0 ≤ x) :
        (x ^ e) ^ (2 : ℕ) = x ^ (2 * e) := by
      calc
        (x ^ e) ^ (2 : ℕ) = (x ^ e) ^ (2 : ℝ) := (Real.rpow_two _).symm
        _ = x ^ (e * (2 : ℝ)) := (Real.rpow_mul hx e (2 : ℝ)).symm
        _ = x ^ (2 * e) := by congr 1; ring
    rw [mul_pow,
      hsqPower (2 * ratio) alpha (by positivity),
      hsqPower (R / 2) (-2 * s) hRhalf.le,
      show 2 * (-2 * s) = -4 * s by ring,
      Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hratio0.le,
      Real.div_rpow hR.le (by norm_num : (0 : ℝ) ≤ 2), hTwoInv, div_inv_eq_mul]
    ring
  have hdeltaPower : delta ^ (2 * s) = R ^ (2 * s) / ratio ^ (2 * s) := by
    rw [hdeltaEq, Real.div_rpow hR.le hratio0.le]
  have hnormalize :
      (((2 * ratio) ^ alpha * (R / 2) ^ (-2 * s)) ^ 2 /
          delta ^ (-2 * s)) * R ^ d =
        (2 : ℝ) ^ (2 * alpha) * (2 : ℝ) ^ (4 * s) *
          ratio ^ (2 * alpha - 2 * s) * R ^ ((d : ℝ) - 2 * s) := by
    have hnegativeDelta : delta ^ (-2 * s) = (delta ^ (2 * s))⁻¹ := by
      rw [show -2 * s = -(2 * s) by ring, Real.rpow_neg hdelta.le (2 * s)]
    have hnegativeRatio : ratio ^ (-2 * s) = (ratio ^ (2 * s))⁻¹ := by
      rw [show -2 * s = -(2 * s) by ring, Real.rpow_neg hratio0.le (2 * s)]
    have hstep :
        (((2 * ratio) ^ alpha * (R / 2) ^ (-2 * s)) ^ 2 /
            delta ^ (-2 * s)) * R ^ d =
          (2 : ℝ) ^ (2 * alpha) * (2 : ℝ) ^ (4 * s) *
            (ratio ^ (2 * alpha) * ratio ^ (-2 * s)) *
            (R ^ (-4 * s) * R ^ (2 * s) * R ^ (d : ℝ)) := by
      rw [show R ^ d = R ^ (d : ℝ) by exact (Real.rpow_natCast R d).symm,
        hGidentity, hnegativeDelta, div_inv_eq_mul,
        hdeltaPower, hnegativeRatio]
      ring
    have hratioCombine : ratio ^ (2 * alpha) * ratio ^ (-2 * s) =
        ratio ^ (2 * alpha - 2 * s) := by
      calc
        _ = ratio ^ ((2 * alpha) + (-2 * s)) :=
          (Real.rpow_add hratio0 (2 * alpha) (-2 * s)).symm
        _ = ratio ^ (2 * alpha - 2 * s) := by congr 1; ring
    have hRCombine : R ^ (-4 * s) * R ^ (2 * s) * R ^ (d : ℝ) =
        R ^ ((d : ℝ) - 2 * s) := by
      calc
        _ = R ^ ((-4 * s) + (2 * s)) * R ^ (d : ℝ) := by
          rw [Real.rpow_add hR (-4 * s) (2 * s)]
        _ = R ^ (((-4 * s) + (2 * s)) + (d : ℝ)) :=
          (Real.rpow_add hR ((-4 * s) + (2 * s)) (d : ℝ)).symm
        _ = R ^ ((d : ℝ) - 2 * s) := by congr 1; ring
    rw [hstep, hratioCombine, hRCombine]
  have hdc : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  have hpower : ratio ^ (2 * alpha - 2 * s) ≤
      ratio ^ (2 * (d : ℝ) + 2 * s + 2) := by
    apply Real.rpow_le_rpow_of_exponent_le hratio
    dsimp [alpha]
    linarith [hdc]
  have hscaleNonneg : 0 ≤
      (2 : ℝ) ^ (2 * alpha) * (2 : ℝ) ^ (4 * s) *
        (volume : Measure (Space d)).real (Metric.ball 0 1) *
        R ^ ((d : ℝ) - 2 * s) := by
    positivity
  calc
    _ ≤ ((2 * ratio) ^ alpha * (R / 2) ^ (-2 * s)) ^ 2 /
          delta ^ (-2 * s) * (R ^ d *
            (volume : Measure (Space d)).real (Metric.ball 0 1)) := hcoefficient
    _ = (2 : ℝ) ^ (2 * alpha) * (2 : ℝ) ^ (4 * s) *
          (volume : Measure (Space d)).real (Metric.ball 0 1) *
          ratio ^ (2 * alpha - 2 * s) * R ^ ((d : ℝ) - 2 * s) := by
      calc
        _ = ((((2 * ratio) ^ alpha * (R / 2) ^ (-2 * s)) ^ 2 /
            delta ^ (-2 * s)) * R ^ d) *
              (volume : Measure (Space d)).real (Metric.ball 0 1) := by ring
        _ = _ := by rw [hnormalize]; ring
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left hpower hscaleNonneg
      dsimp [alpha] at h ⊢
      nlinarith only [h]

private theorem nestedCutoff_inner_energy_le
    {s a b : ℝ} {J : Set ℝ} (hJ : MeasurableSet J) (hJI : J ⊆ Ioo a b)
    {B : Set (Space d)} (hB : MeasurableSet B)
    (χ : ℝ → ℝ) (hχ : ∀ t ∈ J, χ t = 1)
    (η : Space d → ℝ) (hη : ∀ x ∈ B, η x = 1) (u : SpaceTime d → ℝ) :
    (∫⁻ t in J, fractionalEnergy s B B (fun x => u (t, x))) ≤
      traceWeightedEnergy s a b χ (fun z => η z.2 * u z) := by
  refine le_trans ?_ (lintegral_mono_set hJI)
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem hJ] with t ht
  have hEq : (fun x => u (t, x)) =ᵐ[volume.restrict B] fun x => η x * u (t, x) := by
    filter_upwards [ae_restrict_mem hB] with x hx
    rw [hη x hx, one_mul]
  rw [fractionalEnergy_congr_ae_restrict s B B hEq, hχ t ht]
  simpa only [one_pow, ENNReal.ofReal_one, one_mul] using
    fractionalEnergy_mono s (fun x => η x * u (t, x)) (subset_univ B) (subset_univ B)

private theorem nestedCutoff_coarse_budget
    {C Ctime Ctail ratio mass tail force a b c : ℝ}
    (hC : 0 ≤ C) (hCtime : 0 ≤ Ctime) (hCtail : 0 ≤ Ctail) (hRatio : 0 ≤ ratio)
    (hMass : 0 ≤ mass) (hTail : 0 ≤ tail) (hForce : 0 ≤ force)
    (ha : a ≤ (Ctime + 1) * ratio * mass) (hb : b ≤ Ctail * ratio * tail)
    (hc : c ≤ ratio * force) :
    C * (a + b + c) ≤ (C * (Ctime + 1 + Ctail + 1)) * ratio * (mass + tail + force) := by
  let D := Ctime + 1 + Ctail + 1
  have hma := mul_le_mul_of_nonneg_right (show Ctime + 1 ≤ D by dsimp [D]; linarith)
    (mul_nonneg hRatio hMass)
  have hta := mul_le_mul_of_nonneg_right (show Ctail ≤ D by dsimp [D]; linarith)
    (mul_nonneg hRatio hTail)
  have hfa := mul_le_mul_of_nonneg_right (show 1 ≤ D by dsimp [D]; linarith)
    (mul_nonneg hRatio hForce)
  refine (mul_le_mul_of_nonneg_left (add_le_add (add_le_add ha hb) hc) hC).trans ?_
  have hsum : (Ctime + 1) * ratio * mass + Ctail * ratio * tail + ratio * force ≤
      D * (ratio * (mass + tail + force)) := by nlinarith only [hma, hta, hfa]
  exact (mul_le_mul_of_nonneg_left hsum hC).trans_eq (by dsimp only [D]; ring)

/-- For arbitrary `R/2 ≤ rho < sigma ≤ R`, the original public solution has a
finite inner mixed norm and finite regional interaction energy. Both are
bounded by the original outer mass, ordinary `R/2` time-tail, and mixed source
with the explicit two-radius power `2*d + 2*s + 2`. All constants are chosen
before the center, radii, domain, kernel, solution, and source. -/
theorem publicWeak_nestedBallCutoff_inner_energy_bound_exists
    (hd : 0 < d) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hds : 2 * s < (d : ℝ))
    (q r : ℝ≥0∞) (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hgap : 2 * s * invExponent q + (d : ℝ) * invExponent r < 2 * s)
    (lambda Lambda : ℝ) (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (t₀ : ℝ) (x₀ : Space d) (R rho sigma : ℝ), 0 < R →
        R / 2 ≤ rho → rho < sigma → sigma ≤ R →
        ∀ (Ω : Set (Space d)), IsOpen Ω → ∀ (K : Kernel d),
          IsEllipticKernel s lambda Lambda K →
        ∀ (u f : SpaceTime d → ℝ),
          IsWeakSolution s K (Ioo (t₀ - R ^ (2 * s)) t₀)
            (Ω ∩ Metric.ball x₀ R) u f →
          u =ᵐ[volume.restrict
            (Ioo (t₀ - R ^ (2 * s)) t₀ ×ˢ
              (Metric.ball x₀ R \ Ω))] 0 →
          MemLp (fun t => (tail s (R / 2) x₀ u t).toReal) 2
            (volume.restrict (Ioo (t₀ - R ^ (2 * s)) t₀)) →
          mixedLpNorm q r (Ioo (t₀ - R ^ (2 * s)) t₀)
            (Ω ∩ Metric.ball x₀ R) f < ∞ →
          (mixedLpNorm ∞ 2 (Ioo (t₀ - rho ^ (2 * s)) t₀)
              (Metric.ball x₀ rho) u < ∞ ∧
            (∫⁻ t in Ioo (t₀ - rho ^ (2 * s)) t₀,
              fractionalEnergy s (Metric.ball x₀ rho) (Metric.ball x₀ rho)
                (fun x => u (t, x))) < ∞ ∧
            (mixedLpNorm ∞ 2 (Ioo (t₀ - rho ^ (2 * s)) t₀)
                (Metric.ball x₀ rho) u).toReal ^ 2 +
              (∫⁻ t in Ioo (t₀ - rho ^ (2 * s)) t₀,
                fractionalEnergy s (Metric.ball x₀ rho) (Metric.ball x₀ rho)
                  (fun x => u (t, x))).toReal ≤
              C * (R / (sigma - rho)) ^
                  (2 * (d : ℝ) + 2 * s + 2) *
                (((R ^ (-2 * s)) *
                    (∫ z in Ioo (t₀ - R ^ (2 * s)) t₀ ×ˢ
                      Metric.ball x₀ R, (u z) ^ 2)) +
                  (R ^ ((d : ℝ) - 2 * s) *
                    (∫ t in Ioo (t₀ - R ^ (2 * s)) t₀,
                      (tail s (R / 2) x₀ u t).toReal ^ 2)) +
                  (R ^ ((d : ℝ) + 4 * s - 2 * (d : ℝ) * invExponent r -
                      4 * s * invExponent q) *
                    (mixedLpNorm q r (Ioo (t₀ - R ^ (2 * s)) t₀)
                      (Ω ∩ Metric.ball x₀ R) f).toReal ^ 2))) := by
  obtain ⟨_, _, Cweighted, hCweighted, hweighted⟩ :=
    publicWeak_nestedBallCutoff_weighted_energy_bound_exists
      hd hs0 hs1 hds q r hq hr hgap lambda Lambda hlambda hLambda
  obtain ⟨Ctime, hCtime, htime⟩ :=
    exists_nested_parabolic_time_cutoff s hs0 hs1
  let V₁ : ℝ := (volume : Measure (Space d)).real (Metric.ball 0 1)
  let Ctail : ℝ :=
    (2 : ℝ) ^ (2 * ((d : ℝ) + 2 * s)) * (2 : ℝ) ^ (4 * s) * V₁
  let C : ℝ := Cweighted * (Ctime + 1 + Ctail + 1)
  have hV₁ : 0 ≤ V₁ := measureReal_nonneg
  have hCtail : 0 ≤ Ctail := by dsimp [Ctail]; positivity
  have hC : 0 < C := by
    dsimp [C]
    have hsum : 0 < Ctime + 1 + Ctail + 1 := by linarith only [hCtime, hCtail]
    exact mul_pos hCweighted hsum
  refine ⟨C, hC, ?_⟩
  intro t₀ x₀ R rho sigma hR hrho hrs hsR Ω hΩ K hK u f hu hzero htail hfnorm
  let a : ℝ := t₀ - R ^ (2 * s)
  let I : Set ℝ := Ioo a t₀
  let B : Set (Space d) := Metric.ball x₀ R
  let Ih : Set ℝ := Ioo (t₀ - rho ^ (2 * s)) t₀
  let Bh : Set (Space d) := Metric.ball x₀ rho
  let delta : ℝ := sigma - rho
  let P : ℝ := 2 * (d : ℝ) + 2 * s + 2
  have hrho0 : 0 ≤ rho := le_trans (by positivity) hrho
  have hrhoPos : 0 < rho := lt_of_lt_of_le (by positivity : 0 < R / 2) hrho
  have hsigma0 : 0 < sigma := lt_trans hrhoPos hrs
  have hdelta : 0 < delta := by dsimp [delta]; linarith
  have hdeltaR : delta ≤ R := by
    dsimp [delta]
    linarith only [hsR, hrho0]
  have hrhoR : rho ≤ R := le_trans (le_of_lt hrs) hsR
  have hpowrhoR : rho ^ (2 * s) ≤ R ^ (2 * s) :=
    Real.rpow_le_rpow hrho0 hrhoR (by positivity)
  have hpowSigmaR : sigma ^ (2 * s) ≤ R ^ (2 * s) :=
    Real.rpow_le_rpow hsigma0.le hsR (by positivity)
  have hIhI : Ih ⊆ I := Ioo_subset_Ioo (sub_le_sub_left hpowrhoR t₀) le_rfl
  have hIhMeas : MeasurableSet Ih := measurableSet_Ioo
  have hBhMeas : MeasurableSet Bh := Metric.isOpen_ball.measurableSet
  obtain ⟨eta, heta⟩ := hweighted x₀ R rho sigma hR hrho hrs hsR
  obtain ⟨hηsmooth, _, hηone, _, _, _, hnatural⟩ := heta
  obtain ⟨chi, hχsmoothTop, hχrange, hχzero, hχone, hχderiv⟩ :=
    htime R hR rho sigma hrho hrs hsR t₀
  have hχsmooth : ContDiff ℝ 1 chi := hχsmoothTop.of_le (by norm_num)
  have hχ0 : ∀ t, 0 ≤ chi t := fun t => (hχrange t).1
  have hχ1 : ∀ t, chi t ≤ 1 := fun t => (hχrange t).2
  have hχa : chi (t₀ - R ^ (2 * s)) = 0 := by
    apply hχzero
    linarith only [hpowSigmaR]
  let L : ℝ := Ctime * R ^ (2 - 2 * s) / delta ^ 2
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hχderiv' : ∀ t, |deriv chi t| ≤ L := by
    intro t
    simpa only [L, delta] using hχderiv t
  have hnatural := hnatural t₀ Ω hΩ K hK u f hu hzero htail hfnorm
    chi hχsmooth hχ0 hχ1 hχa L hL hχderiv'
  obtain ⟨hWnorm, hWenergy, hWbound⟩ := hnatural
  let W : SpaceTime d → ℝ := fun z => (chi z.1) ^ 2 * eta z.2 * u z
  let V : SpaceTime d → ℝ := fun z => eta z.2 * u z
  have hchiEtaEq : W =ᵐ[volume.restrict (Ih ×ˢ Bh)] u := by
    filter_upwards [ae_restrict_mem (hIhMeas.prod hBhMeas)] with z hz
    rcases z with ⟨t, x⟩
    have hct : chi t = 1 := hχone t (le_of_lt hz.1.1)
    have heta1 : eta x = 1 := hηone x (Metric.mem_closedBall.mpr hz.2.le)
    simp [W, hct, heta1]
  have hWmeas : AEStronglyMeasurable W (volume.restrict (I ×ˢ univ)) :=
    (((hχsmooth.continuous.measurable.comp measurable_fst).pow_const 2).mul
      (hηsmooth.continuous.measurable.comp measurable_snd)).aestronglyMeasurable.mul hu.2.2.2.1
  have hinnerNormLe : mixedLpNorm ∞ 2 Ih Bh u ≤ mixedLpNorm ∞ 2 I univ W :=
    (mixedLpNorm_congr_ae ∞ 2 Ih Bh hchiEtaEq).ge.trans
      (mixedLpNorm_mono_of_aestronglyMeasurable ∞ 2 hIhI (subset_univ Bh) hWmeas)
  have hWnormFinite : mixedLpNorm ∞ 2 I univ W < ∞ := by
    simpa only [W, I, a] using hWnorm
  have hinnerNormFinite : mixedLpNorm ∞ 2 Ih Bh u < ∞ :=
    lt_of_le_of_lt hinnerNormLe hWnormFinite
  have hinnerNormReal :
      (mixedLpNorm ∞ 2 Ih Bh u).toReal ^ 2 ≤
        (mixedLpNorm ∞ 2 I univ W).toReal ^ 2 := by
    apply (sq_le_sq₀ ENNReal.toReal_nonneg ENNReal.toReal_nonneg).2
    exact ENNReal.toReal_mono hWnormFinite.ne hinnerNormLe
  have hinnerEnergyLe := nestedCutoff_inner_energy_le (s := s) hIhMeas hIhI hBhMeas chi
    (fun t ht => hχone t ht.1.le) eta
    (fun x hx => hηone x (Metric.mem_closedBall.mpr hx.le)) u
  have hWenergyFinite : traceWeightedEnergy s a t₀ chi V < ∞ := by
    simpa only [V, a] using hWenergy
  have hinnerEnergyFinite :
      (∫⁻ t in Ih, fractionalEnergy s Bh Bh (fun x => u (t, x))) < ∞ :=
    lt_of_le_of_lt hinnerEnergyLe hWenergyFinite
  have hinnerEnergyReal :
      (∫⁻ t in Ih, fractionalEnergy s Bh Bh (fun x => u (t, x))).toReal ≤
        (traceWeightedEnergy s a t₀ chi V).toReal :=
    ENNReal.toReal_mono hWenergyFinite.ne hinnerEnergyLe
  have hleft :
      (mixedLpNorm ∞ 2 Ih Bh u).toReal ^ 2 +
          (∫⁻ t in Ih, fractionalEnergy s Bh Bh (fun x => u (t, x))).toReal ≤
        (mixedLpNorm ∞ 2 I univ W).toReal ^ 2 +
          (traceWeightedEnergy s a t₀ chi V).toReal :=
    add_le_add hinnerNormReal hinnerEnergyReal
  have hmass0 : 0 ≤ ∫ z in I ×ˢ B, (u z) ^ 2 :=
    integral_nonneg fun z => sq_nonneg (u z)
  have htail0 : 0 ≤ ∫ t in I, (tail s (R / 2) x₀ u t).toReal ^ 2 :=
    integral_nonneg fun t => sq_nonneg _
  let β : ℝ := (d : ℝ) + 4 * s - 2 * (d : ℝ) * invExponent r -
    4 * s * invExponent q
  let forceSq : ℝ := (mixedLpNorm q r I (Ω ∩ B) f).toReal ^ 2
  have hforce0 : 0 ≤ forceSq := by dsimp [forceSq]; positivity
  have hmassCoeff := nestedCutoff_massCoefficient_bound hR hdelta hdeltaR
    hs0 hd hCtime.le
  have htailCoeff := nestedCutoff_tailCoefficient_bound hd hs0 hR hdelta
    hdeltaR hsigma0 hsR x₀
  have hratio1 : 1 ≤ R / delta := by
    dsimp [delta]
    exact (one_le_div hdelta).2 hdeltaR
  have hP0 : 0 ≤ P := by dsimp [P]; positivity
  have hratioPow1 : 1 ≤ (R / delta) ^ P := Real.one_le_rpow hratio1 hP0
  have hmassTerm :
      (L + delta ^ (-2 * s)) * (∫ z in I ×ˢ B, (u z) ^ 2) ≤
        (Ctime + 1) * (R / delta) ^ P *
          (R ^ (-2 * s) * (∫ z in I ×ˢ B, (u z) ^ 2)) := by
    dsimp [L, P, delta] at hmassCoeff ⊢
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hmassCoeff hmass0
  have htailTerm :
      (((2 * sigma / delta) ^ ((d : ℝ) + 2 * s) *
          (R / 2) ^ (-2 * s)) ^ 2 / delta ^ (-2 * s) *
        (volume : Measure (Space d)).real (Metric.ball x₀ sigma)) *
        (∫ t in I, (tail s (R / 2) x₀ u t).toReal ^ 2) ≤
      Ctail * (R / delta) ^ P *
        (R ^ ((d : ℝ) - 2 * s) *
          (∫ t in I, (tail s (R / 2) x₀ u t).toReal ^ 2)) := by
    have h := mul_le_mul_of_nonneg_right htailCoeff htail0
    dsimp [Ctail, V₁, P, delta] at h ⊢
    simpa only [mul_assoc] using h
  have hforceTerm :
      R ^ β * forceSq ≤ (R / delta) ^ P * (R ^ β * forceSq) := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hratioPow1
      (mul_nonneg (Real.rpow_nonneg hR.le _) hforce0)
  let base : ℝ :=
    R ^ (-2 * s) * (∫ z in I ×ˢ B, (u z) ^ 2) +
      R ^ ((d : ℝ) - 2 * s) *
        (∫ t in I, (tail s (R / 2) x₀ u t).toReal ^ 2) +
      R ^ β * forceSq
  have hweightedRhs := nestedCutoff_coarse_budget hCweighted.le hCtime.le hCtail
    (Real.rpow_nonneg (by positivity : 0 ≤ R / delta) _) (by positivity)
    (by positivity) (by positivity) hmassTerm htailTerm hforceTerm
  have hfinal :
      (mixedLpNorm ∞ 2 Ih Bh u).toReal ^ 2 +
          (∫⁻ t in Ih, fractionalEnergy s Bh Bh (fun x => u (t, x))).toReal ≤
        C * (R / delta) ^ P * base :=
    hleft.trans (hWbound.trans hweightedRhs)
  refine ⟨?_, ?_, ?_⟩
  · simpa only [Ih, Bh] using hinnerNormFinite
  · simpa only [Ih, Bh] using hinnerEnergyFinite
  · simpa only [Ih, Bh, I, B, a, delta, P, β, forceSq, base] using hfinal

end MathLeanDirichletHeatKernelBounds.Internal.Variational

end
