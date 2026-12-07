/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Interior.HigherParabolicHolder
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.CylinderAverages
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.HolderMeanOscillation
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.RealLpMoments
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Quantitative L² mean-oscillation decay for the normalized homogeneous
original PDE, obtained from its actual higher parabolic Hölder representative.
-/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open MeasureTheory Metric Set
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ENNReal Interval

/-- The normalized homogeneous weak solution has quadratic mean oscillation
of order `r ^ (d + 2s + 2gamma)` on every sufficiently small actual backward
cylinder. The mean is the repository's integral average over that cylinder.
The scale and coefficient are selected before the kernel and solution. -/
theorem publicWeak_homogeneous_mean_oscillation_decay
    {d : ℕ} (hd : 0 < d) {s lambda Lambda : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hlambda : 0 < lambda)
    (hLambda : lambda ≤ Lambda) (gamma : ℝ)
    (hgamma : 0 < gamma) (hgammaMax : gamma < min (2 * s) 1) :
    ∃ kappa C : ℝ,
      0 < kappa ∧ kappa ≤ (1 / 4 : ℝ) ∧ 0 < C ∧
      ∀ {K : Kernel d}, IsEllipticKernel s lambda Lambda K →
      ∀ {u : SpaceTime d → ℝ},
        IsWeakSolution s K (Ioo (-1 : ℝ) 0) (ball 0 2) u 0 →
        (∀ (t : ℝ) (x y a : Space d), K t (x + a) (y + a) = K t x y) →
        (∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict
          (Ioo (-1 : ℝ) 0 ×ˢ ball 0 2), |u z| ≤ 1) →
        tailTimeNorm ∞ (Ioo (-1 : ℝ) 0) s 1 0 u < ∞ →
        ∀ r : ℝ, 0 < r → r ≤ kappa →
          MemLp u (ENNReal.ofReal (2 : ℝ))
            (volume.restrict
              (centeredCylinder s (Set.univ : Set (Space d)) 0 0 r)) ∧
          eLpNorm
              (fun z => u z - cylinderAverage s (Set.univ : Set (Space d))
                0 0 r u)
              (ENNReal.ofReal (2 : ℝ))
              (volume.restrict
                (centeredCylinder s (Set.univ : Set (Space d)) 0 0 r)) ^ (2 : ℝ) ≤
            ENNReal.ofReal
              (C * (1 + (tailTimeNorm ∞ (Ioo (-1 : ℝ) 0) s 1 0 u).toReal) ^ 2 *
                r ^ ((d : ℝ) + 2 * s + 2 * gamma)) := by
  obtain ⟨TAU, RHO, C0, hTAU, hTAU1, hRHO, hRHO1, hC0, hHolder⟩ :=
    publicWeak_higher_parabolic_holder_closedTop_exists
      hd hs0 hs1 hlambda hLambda gamma hgamma hgammaMax
  have hRootPos : 0 < TAU ^ (1 / (2 * s)) :=
    Real.rpow_pos_of_pos hTAU _
  let kappa : ℝ := min RHO (min (TAU ^ (1 / (2 * s))) (1 / 4))
  have hkappa : 0 < kappa := lt_min hRHO (lt_min hRootPos (by norm_num))
  have hkappaRHO : kappa ≤ RHO := min_le_left _ _
  have hkappaRoot : kappa ≤ TAU ^ (1 / (2 * s)) :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hkappaQuarter : kappa ≤ (1 / 4 : ℝ) :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hRootIdentity : (TAU ^ (1 / (2 * s))) ^ (2 * s) = TAU := by
    rw [← Real.rpow_mul (le_of_lt hTAU)]
    have hexp : (1 / (2 * s)) * (2 * s) = 1 := by
      field_simp
    rw [hexp, Real.rpow_one]
  have hkappaTime : kappa ^ (2 * s) ≤ TAU := by
    calc
      kappa ^ (2 * s) ≤ (TAU ^ (1 / (2 * s))) ^ (2 * s) :=
        Real.rpow_le_rpow hkappa.le hkappaRoot (by positivity)
      _ = TAU := hRootIdentity
  obtain ⟨Cvol, _hCvolEq, hCvol, hOsc⟩ :=
    holder_representative_actual_quadratic_mean_oscillation hd
  let C : ℝ := Cvol * C0 ^ 2
  refine ⟨kappa, C, hkappa, hkappaQuarter, mul_pos hCvol (sq_pos_of_pos hC0), ?_⟩
  intro K hK u hweak htrans hlocal htail r hr hrk
  let Q : Set (SpaceTime d) :=
    centeredCylinder s (Set.univ : Set (Space d)) 0 0 r
  let nu : Measure (SpaceTime d) := (volume : Measure (SpaceTime d)).restrict Q
  have hQform : Q = Ioo (-r ^ (2 * s)) 0 ×ˢ ball (0 : Space d) r := by
    simp [Q, centeredCylinder, backwardInterval]
  have hrpow : r ^ (2 * s) ≤ TAU := by
    exact (Real.rpow_le_rpow hr.le hrk (by positivity)).trans hkappaTime
  have hrpowOne : r ^ (2 * s) ≤ (1 / 4 : ℝ) :=
    hrpow.trans hTAU1
  let E : Set (SpaceTime d) :=
    Ioc (-TAU) 0 ×ˢ ball (0 : Space d) RHO
  have hQsubsetE : Q ⊆ E := by
    rw [hQform]
    dsimp [E]
    intro z hz
    refine ⟨⟨?_, le_of_lt hz.1.2⟩,
      Metric.ball_subset_ball (hrk.trans hkappaRHO) hz.2⟩
    linarith only [hz.1.1, hrpow]
  have hQsubsetMeas : Q ⊆ Ioo (-1 : ℝ) 0 ×ˢ (Set.univ : Set (Space d)) := by
    rw [hQform]
    intro z hz
    exact ⟨⟨by linarith only [hz.1.1, hrpowOne], hz.1.2⟩, Set.mem_univ _⟩
  have hEmeas : MeasurableSet E := measurableSet_Ioc.prod measurableSet_ball
  have hRawMeas : AEStronglyMeasurable u nu :=
    hweak.2.2.2.1.mono_measure (Measure.restrict_mono hQsubsetMeas le_rfl)
  let A : ℝ := 1 + (tailTimeNorm ∞ (Ioo (-1 : ℝ) 0) s 1 0 u).toReal
  have hA : 0 < A := by dsimp [A]; positivity
  obtain ⟨v, _hv, hAE, hPointwise⟩ := hHolder hK hweak htrans hlocal htail
  have hcenterMem : (0, (0 : Space d)) ∈ E := by
    exact ⟨⟨neg_lt_zero.mpr hTAU, le_rfl⟩, by simpa using hRHO⟩
  have h := hOsc s gamma 1 hs0 hgamma (by norm_num) 0 0 r hr E hEmeas hQsubsetE
    hcenterMem u v (C0 * A) hRawMeas hAE (mul_nonneg hC0.le hA.le) (by
      intro z p
      simpa only [Real.one_rpow, div_one, A] using hPointwise z p)
  simpa only [C, A, Real.one_rpow, mul_one, mul_pow, mul_assoc] using h

end MathLeanDirichletHeatKernelBounds.Internal.Interior
