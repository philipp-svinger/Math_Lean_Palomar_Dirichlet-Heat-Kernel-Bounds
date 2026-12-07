/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Interior.NaturalForcedMeanOscillation
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.CampanatoScaleBalance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Positive baseline quadratic Campanato decay derived from the actual
natural-data two-scale comparison. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open MeasureTheory Metric Set
open scoped ENNReal Topology

/-- For a comparison radius at most one, both actual forcing/freezing powers
are bounded by the smaller regularity exponent. -/
private theorem naturalForced_baseline_error_bound
    (d s alpha rho m R H N : ℝ)
    (hR : 0 < R) (hR1 : R ≤ 1)
    (hmAlpha : m ≤ alpha) (hmRho : m ≤ rho)
    (hH : 0 ≤ H) (hN : 0 ≤ N) :
    R ^ (2 * s) *
        (R ^ (d + 2 * alpha) * H ^ 2 + R ^ (d + 2 * rho) * N ^ 2) ≤
      R ^ (d + 2 * s + 2 * m) * (H + N) ^ 2 := by
  have hAlpha : R ^ (2 * s) * R ^ (d + 2 * alpha) =
      R ^ (d + 2 * s + 2 * alpha) := by
    rw [← Real.rpow_add hR]
    congr 1
    ring
  have hRho : R ^ (2 * s) * R ^ (d + 2 * rho) =
      R ^ (d + 2 * s + 2 * rho) := by
    rw [← Real.rpow_add hR]
    congr 1
    ring
  have hAlphaLe : R ^ (d + 2 * s + 2 * alpha) ≤
      R ^ (d + 2 * s + 2 * m) :=
    Real.rpow_le_rpow_of_exponent_ge hR hR1 (by linarith only [hmAlpha])
  have hRhoLe : R ^ (d + 2 * s + 2 * rho) ≤
      R ^ (d + 2 * s + 2 * m) :=
    Real.rpow_le_rpow_of_exponent_ge hR hR1 (by linarith only [hmRho])
  have hSquares : H ^ 2 + N ^ 2 ≤ (H + N) ^ 2 := by
    nlinarith only [mul_nonneg hH hN]
  calc
    _ = (R ^ (2 * s) * R ^ (d + 2 * alpha)) * H ^ 2 +
        (R ^ (2 * s) * R ^ (d + 2 * rho)) * N ^ 2 := by ring
    _ = R ^ (d + 2 * s + 2 * alpha) * H ^ 2 +
        R ^ (d + 2 * s + 2 * rho) * N ^ 2 := by rw [hAlpha, hRho]
    _ ≤ R ^ (d + 2 * s + 2 * m) * H ^ 2 +
        R ^ (d + 2 * s + 2 * m) * N ^ 2 :=
      add_le_add (mul_le_mul_of_nonneg_right hAlphaLe (sq_nonneg H))
        (mul_le_mul_of_nonneg_right hRhoLe (sq_nonneg N))
    _ = R ^ (d + 2 * s + 2 * m) * (H ^ 2 + N ^ 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hSquares (Real.rpow_nonneg hR.le _)

/-- Positive baseline Campanato decay for the actual original forced PDE.
The exponent is fixed by literal formulas. Both constants are chosen before
the kernel, centers, solution, source, and local bound. The source carrier is
exactly the original unit ball, and the tail is the original extended
time-infinity tail at radius one. -/
theorem publicWeak_natural_forced_campanato_baseline_exists
    {d : ℕ} (hd : 0 < d) {s alpha lambda Lambda : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hds : 2 * s < (d : ℝ))
    (halpha : 0 < alpha) (halpha2s : alpha < 2 * s)
    (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda)
    (q r : ℝ≥0∞) (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hgap : 2 * s * invExponent q + (d : ℝ) * invExponent r < 2 * s)
    (gamma : ℝ) (hgamma : 0 < gamma) (hgammaMax : gamma < min (2 * s) 1) :
    let D := (d : ℝ) + 2 * s
    let rho := 2 * s - (d : ℝ) * invExponent r - 2 * s * invExponent q
    let m := min alpha rho
    let a := (D + 2 * gamma) / (D + 2 * m + 2 * gamma)
    let beta0 := gamma * (1 - a)
    0 < beta0 ∧ beta0 < min alpha rho ∧
      ∃ C r0 : ℝ, 0 < C ∧ 0 < r0 ∧
        ∀ (K : Kernel d), IsEllipticKernel s lambda Lambda K →
          IsHolderKernelOn s alpha Lambda (cylinder s univ 1) K →
        ∀ (t₀ : ℝ) (x₀ : Space d),
          t₀ ∈ Ioo (-(1 / 2 : ℝ)) 0 → x₀ ∈ ball (0 : Space d) (1 / 4) →
        ∀ (u f : SpaceTime d → ℝ),
          IsWeakSolution s K (Ioo (-1 : ℝ) 0) (ball (0 : Space d) 1) u f →
          mixedLpNorm q r (Ioo (-1 : ℝ) 0) (ball (0 : Space d) 1) f < ∞ →
        ∀ M : ℝ, 0 ≤ M →
          (∀ᵐ z ∂volume.restrict
            (Ioo (-1 : ℝ) 0 ×ˢ ball (0 : Space d) 1), |u z| ≤ M) →
          tailTimeNorm ∞ (Ioo (-1 : ℝ) 0) s 1 (0 : Space d) u < ∞ →
        let Sunit := tailTimeNorm ∞ (Ioo (-1 : ℝ) 0) s 1 (0 : Space d) u
        let H := M + Sunit.toReal
        let N := (mixedLpNorm q r (Ioo (-1 : ℝ) 0) (ball (0 : Space d) 1) f).toReal
        ∀ h : ℝ, 0 < h → h ≤ r0 →
          MemLp u 2 (volume.restrict (centeredCylinder s univ t₀ x₀ h)) ∧
          (∫ z in centeredCylinder s univ t₀ x₀ h,
            (u z - cylinderAverage s univ t₀ x₀ h u) ^ 2) ≤
              C * (H + N) ^ 2 * h ^ (D + 2 * beta0) := by
  intro D rho m a beta0
  have hdReal : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  have hD : 0 < D := by dsimp [D]; positivity
  have hrho : 0 < rho := by dsimp [rho]; linarith only [hgap]
  have hm : 0 < m := lt_min halpha hrho
  have hBeta := campanato_target_exponent_bounds D m gamma hD hm hgamma
  refine ⟨hBeta.1, hBeta.2, ?_⟩
  obtain ⟨C0, kappa, hC0, hkappa, _hkappa8, hTwoScale⟩ :=
    publicWeak_natural_forced_two_scale_mean_oscillation_exists hd hs0 hs1 hds
      halpha.le halpha2s hlambda hLambda q r hq hr hgap gamma hgamma hgammaMax
  -- This cap is chosen before every geometric and PDE datum. It retains the
  -- actual parent's time buffer for every positive s, including small s.
  let timeRoot : ℝ := (1 / 2 : ℝ) ^ (1 / (2 * s))
  let Rmax : ℝ := min (1 / 8 : ℝ) (timeRoot / 4)
  have htimeRoot : 0 < timeRoot := Real.rpow_pos_of_pos (by norm_num) _
  have hRmax : 0 < Rmax := lt_min (by norm_num) (by positivity)
  have hRmax8 : Rmax ≤ 1 / 8 := min_le_left _ _
  have hRmaxTime : 4 * Rmax ≤ timeRoot := by
    have hle : Rmax ≤ timeRoot / 4 := min_le_right _ _
    linarith only [hle]
  have htimeRootPow : timeRoot ^ (2 * s) = (1 / 2 : ℝ) := by
    dsimp [timeRoot]
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    have he : (1 / (2 * s)) * (2 * s) = 1 := by field_simp [hs0.ne']
    rw [he, Real.rpow_one]
  obtain ⟨r0, hr0, hChoice⟩ :=
    campanato_balanced_scale_choice D m gamma kappa Rmax hD hm hgamma hkappa hRmax
  refine ⟨2 * C0, r0, mul_pos (by norm_num) hC0, hr0, ?_⟩
  intro K hK hHolder t₀ x₀ ht₀ hx₀ u f hu hf M hM hbound huTail Sunit H N h hh hsmall
  obtain ⟨hR, hRmaxBound, hhR, hBalance⟩ := hChoice h hh hsmall
  let R : ℝ := h ^ a
  have hR8 : R ≤ 1 / 8 := hRmaxBound.trans hRmax8
  have hR1 : R ≤ 1 := hR8.trans (by norm_num)
  have hparent : (4 * R) ^ (2 * s) ≤ 1 / 2 := by
    calc
      _ ≤ timeRoot ^ (2 * s) :=
        Real.rpow_le_rpow (by positivity) (by
          calc
            4 * R ≤ 4 * Rmax := mul_le_mul_of_nonneg_left hRmaxBound (by norm_num)
            _ ≤ timeRoot := hRmaxTime) (by positivity)
      _ = _ := htimeRootPow
  obtain ⟨huLp, hOsc⟩ :=
    hTwoScale K hK hHolder t₀ x₀ R ht₀ hx₀ hR hR8 hparent
      u f hu hf M hM hbound huTail h hh hhR
  have hH : 0 ≤ H := add_nonneg hM ENNReal.toReal_nonneg
  have hN : 0 ≤ N := ENNReal.toReal_nonneg
  have hForceExponent :
      (d : ℝ) + 4 * s - 2 * (d : ℝ) * invExponent r - 4 * s * invExponent q =
        (d : ℝ) + 2 * rho := by
    dsimp [rho]
    ring
  have hError : R ^ (2 * s) *
      (R ^ ((d : ℝ) + 2 * alpha) * H ^ 2 +
        R ^ ((d : ℝ) + 4 * s - 2 * (d : ℝ) * invExponent r -
          4 * s * invExponent q) * N ^ 2) ≤
      R ^ (D + 2 * m) * (H + N) ^ 2 := by
    rw [hForceExponent]
    exact naturalForced_baseline_error_bound (d : ℝ) s alpha rho m R H N
      hR hR1 (min_le_left _ _) (min_le_right _ _) hH hN
  have hBudget :
      (H + N) ^ 2 * R ^ (-2 * gamma) * h ^ (D + 2 * gamma) +
        R ^ (2 * s) *
          (R ^ ((d : ℝ) + 2 * alpha) * H ^ 2 +
            R ^ ((d : ℝ) + 4 * s - 2 * (d : ℝ) * invExponent r -
              4 * s * invExponent q) * N ^ 2) ≤
      (H + N) ^ 2 * (2 * h ^ (D + 2 * beta0)) := by
    calc
      _ ≤ (H + N) ^ 2 * R ^ (-2 * gamma) * h ^ (D + 2 * gamma) +
          R ^ (D + 2 * m) * (H + N) ^ 2 := add_le_add le_rfl hError
      _ = (H + N) ^ 2 *
          (h ^ (D + 2 * gamma) * R ^ (-2 * gamma) + R ^ (D + 2 * m)) := by ring
      _ = _ := by rw [hBalance]
  refine ⟨huLp, ?_⟩
  calc
    _ ≤ C0 * ((H + N) ^ 2 * R ^ (-2 * gamma) * h ^ (D + 2 * gamma) +
        R ^ (2 * s) *
          (R ^ ((d : ℝ) + 2 * alpha) * H ^ 2 +
            R ^ ((d : ℝ) + 4 * s - 2 * (d : ℝ) * invExponent r -
              4 * s * invExponent q) * N ^ 2)) := hOsc
    _ ≤ C0 * ((H + N) ^ 2 * (2 * h ^ (D + 2 * beta0))) :=
      mul_le_mul_of_nonneg_left hBudget hC0.le
    _ = (2 * C0) * (H + N) ^ 2 * h ^ (D + 2 * beta0) := by ring

end MathLeanDirichletHeatKernelBounds.Internal.Interior
