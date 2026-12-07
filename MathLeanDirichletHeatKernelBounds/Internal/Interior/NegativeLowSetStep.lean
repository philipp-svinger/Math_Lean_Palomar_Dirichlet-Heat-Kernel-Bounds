/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Interior.UnitNegativeCaccioppoli
public import MathLeanDirichletHeatKernelBounds.Internal.Interior.NegativeDeficitNorms
import MathLeanDirichletHeatKernelBounds.Internal.Interior.ParabolicGainBound
import MathLeanDirichletHeatKernelBounds.Internal.Interior.LowSetPowerBound
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! An actual negative-level PDE low-set step on nested unit cylinders. -/

@[expose] public section
noncomputable section
namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open MeasureTheory Set
open MathLeanDirichletHeatKernelBounds.Internal
open MathLeanDirichletHeatKernelBounds.Internal.Variational
open scoped ENNReal

/-- The Caccioppoli and Sobolev bounds produce a power gain for the actual
inner low set. All constants and the exponent precede the cylinder and PDE
data. This quadratic unforced step retains preliminary real-tail time-L². -/
theorem publicWeak_unit_negative_lowSet_step_exists
    {d : ℕ} (hd : 0 < d) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (lambda Lambda : ℝ) (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda) :
    ∃ q C : ℝ, 2 < q ∧ q < 4 ∧ 0 < C ∧
      ∀ (delta rho sigma : ℝ), 0 < delta → delta ≤ 1 →
        1 / 2 ≤ rho → rho < sigma → sigma ≤ 1 →
      ∀ (K : Kernel d), IsEllipticKernel s lambda Lambda K →
      ∀ u : SpaceTime d → ℝ,
        IsWeakSolution s K (Ioo (-delta) 0) (Metric.ball (0 : Space d) 1)
          u (fun _ => 0) →
        MemLp (fun t => (tail s (1 / 2) (0 : Space d) u t).toReal) 2
          (volume.restrict (Ioo (-delta) 0)) →
        (∀ᵐ z ∂volume.restrict
          (Ioo (-delta) 0 ×ˢ Metric.ball (0 : Space d) 1), 0 ≤ u z) →
      ∀ M : ℝ, 0 < M →
        (∀ᵐ t ∂volume.restrict (Ioo (-delta) 0),
          tail s (1 / 2) (0 : Space d) (fun z => negativePart (u z)) t ≤
            ENNReal.ofReal M) →
      ∀ k l : ℝ, 0 ≤ k → k ≤ M → l < k →
        let inner := Ioo (-delta * rho ^ (2 * s)) 0 ×ˢ Metric.ball (0 : Space d) rho
        let outer := Ioo (-delta * sigma ^ (2 * s)) 0 ×ˢ Metric.ball (0 : Space d) sigma
        ENNReal.ofReal (k - l) ^ q *
            ((volume : Measure (SpaceTime d)).restrict inner) {z | u z < l} ≤
          ENNReal.ofReal C *
            (ENNReal.ofReal (delta ^ (-1 : ℝ) *
              (sigma - rho) ^ (-((d : ℝ) + 2)) * M ^ 2 *
                (((volume : Measure (SpaceTime d)).restrict outer) {z | u z < k}).toReal))
                  ^ (q / 2) := by
  obtain ⟨Cc, Cchi, Ctime, hCc, _, _, hCaccioppoli⟩ :=
    publicWeak_unit_negative_level_caccioppoli_exists hd hs0 hs1
      lambda Lambda hlambda hLambda
  obtain ⟨q, G, hq2, hq4, hG, hGain⟩ :=
    parabolic_diagonal_common_energy_bound_exists hd s hs0 hs1
  let C : ℝ := G * (2 * Cc) ^ (q / 2)
  have hqpos : 0 < q := lt_trans (by norm_num) hq2
  have hqhalf : 0 < q / 2 := by positivity
  have hC : 0 < C := mul_pos hG (Real.rpow_pos_of_pos (by positivity) _)
  refine ⟨q, C, hq2, hq4, hC, ?_⟩
  intro delta rho sigma hdelta hdelta1 hrho hrsigma hsigma K hK u hu hTail2 hNonneg
    M hM hTailMinus k l hk hkM hlk
  obtain ⟨eta, zeta, _, _, hEtaOne, _, _, _, _, _, _, _, _, hUse⟩ :=
    hCaccioppoli delta rho sigma hdelta hdelta1 hrho hrsigma hsigma
  have hData := hUse K hK u hu hTail2 hNonneg M hM hTailMinus k hk hkM
  obtain ⟨hlevel, P, hdef, _, _, hDefEq, _, _, hPrep, htrace, _,
    _, hEnergyInt, hPotential, hEnergy⟩ := hData
  rw [hDefEq] at htrace
  let c : ℝ := -delta * rho ^ (2 * s)
  let J : Set ℝ := Ioo c 0
  let w : SpaceTime d → ℝ := fun z => eta z.2 * positivePart (k - u z)
  let inner : Set (SpaceTime d) := J ×ˢ Metric.ball (0 : Space d) rho
  let outer : Set (SpaceTime d) :=
    Ioo (-delta * sigma ^ (2 * s)) 0 ×ˢ Metric.ball (0 : Space d) sigma
  let scale : ℝ := delta ^ (-1 : ℝ) *
    (sigma - rho) ^ (-((d : ℝ) + 2)) * M ^ 2 *
      (((volume : Measure (SpaceTime d)).restrict outer) {z | u z < k}).toReal
  let A : ℝ := Cc * delta ^ (-1 : ℝ) *
    (sigma - rho) ^ (-((d : ℝ) + 2)) * M ^ 2 *
      (((volume : Measure (SpaceTime d)).restrict outer) {z | u z < k}).toReal
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hrho0 : 0 < rho := lt_of_lt_of_le (by norm_num) hrho
  have hrho1 : rho ≤ 1 := hrsigma.le.trans hsigma
  have hrpow1 : rho ^ (2 * s) ≤ 1 :=
    Real.rpow_le_one hrho0.le hrho1 (by positivity)
  have hac : -delta ≤ c := by
    dsimp [c]
    nlinarith only [hdelta, hrpow1]
  have hwidth : 0 - c ≤ 1 := by
    dsimp [c]
    nlinarith only [hdelta, hdelta1, hrpow1]
  have hNormData := negativeDeficit_inner_norm_data
    Metric.isOpen_ball.measurableSet hac hwidth A hA P w hPrep hlevel
    htrace hPotential hEnergyInt hEnergy
  obtain ⟨hwMeas, hInfSq, hL2Sq, hEnergyExt⟩ := hNormData
  have hEnergyExt' : (∫⁻ t in J, fractionalEnergy s univ univ
      (fun x => w (t, x))) ≤ ENNReal.ofReal (2 * A) :=
    hEnergyExt.trans (ENNReal.ofReal_le_ofReal (by linarith only [hA]))
  obtain ⟨_, hJoint⟩ := hGain J w (2 * A) hwMeas hInfSq hL2Sq hEnergyExt'
  have hThreshold : ENNReal.ofReal (k - l) ^ q *
      ((volume : Measure (SpaceTime d)).restrict inner) {z | u z < l} ≤
      (eLpNorm w (ENNReal.ofReal q)
        ((volume : Measure (SpaceTime d)).restrict inner)) ^ q := by
    apply lowSet_threshold_measure_bound _ w {z | u z < l}
      (sub_pos.mpr hlk) hqpos
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod Metric.isOpen_ball.measurableSet)]
      with z hz
    intro hzl
    have hux : u z < l := hzl
    have hEta : eta z.2 = 1 := hEtaOne z.2 (Metric.ball_subset_closedBall hz.2)
    have hku : 0 ≤ k - u z := (sub_pos.mpr (hux.trans hlk)).le
    dsimp [w]
    rw [hEta, one_mul, positivePart, max_eq_left hku, abs_of_nonneg hku]
    exact sub_le_sub_left hux.le k
  have hInner : inner ⊆ J ×ˢ (univ : Set (Space d)) :=
    Set.prod_mono (Subset.refl J) (subset_univ _)
  calc
    _ ≤ (eLpNorm w (ENNReal.ofReal q)
          ((volume : Measure (SpaceTime d)).restrict inner)) ^ q := hThreshold
    _ ≤ (eLpNorm w (ENNReal.ofReal q)
          ((volume : Measure (SpaceTime d)).restrict (J ×ˢ univ))) ^ q :=
      ENNReal.rpow_le_rpow
        (eLpNorm_mono_measure w (Measure.restrict_mono hInner le_rfl)) hqpos.le
    _ ≤ ENNReal.ofReal G * (ENNReal.ofReal (2 * A)) ^ (q / 2) := hJoint
    _ = ENNReal.ofReal C * (ENNReal.ofReal scale) ^ (q / 2) := by
      have hfactor : 2 * A = (2 * Cc) * scale := by dsimp [A, scale]; ring
      rw [hfactor, ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * Cc),
        ENNReal.mul_rpow_of_nonneg _ _ hqhalf.le,
        ENNReal.ofReal_rpow_of_pos (by positivity : 0 < 2 * Cc)]
      dsimp [C]
      rw [ENNReal.ofReal_mul hG.le]
      exact mul_assoc _ _ _ |>.symm

end MathLeanDirichletHeatKernelBounds.Internal.Interior
