/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Interior.ShiftedTailCutoffEstimate
import MathLeanDirichletHeatKernelBounds.Internal.Interior.ShiftedTailCaccioppoliSupport
import MathLeanDirichletHeatKernelBounds.Internal.Interior.UnitPositiveCaccioppoliInputs
import MathLeanDirichletHeatKernelBounds.Internal.Interior.MixedTailMassCauchy
import MathLeanDirichletHeatKernelBounds.Internal.Interior.OriginalTailPrimitiveShift
import MathLeanDirichletHeatKernelBounds.Internal.Interior.UnitPositiveRawRhs
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Caccioppoli estimate at a modified level after exterior-tail cancellation. See
`Kassmann2024-v2-main.tex`, lines 736–794. -/

@[expose] public section
noncomputable section
namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open MeasureTheory Set Filter
open MathLeanDirichletHeatKernelBounds.Internal
open MathLeanDirichletHeatKernelBounds.Internal.Variational
open scoped ENNReal NNReal Topology Interval

/-- Actual compact modified-level Caccioppoli bound, with a global extended
time energy. Constants and the original tail primitive precede all radii and
PDE data. The original local mixed norm is an output, not a height premise.
One localized continuous trace precedes every level k. -/
theorem publicWeak_original_shiftedTail_caccioppoli_exists
    {d : ℕ} (hd : 0 < d) {s lambda Lambda : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hds : 2 * s < (d : ℝ))
    (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda) :
    ∃ Cchi : ℝ, 0 < Cchi ∧ ∃ Cstatic : ℝ, 0 < Cstatic ∧
    ∃ Ctime : ℝ, 0 < Ctime ∧ ∃ Cstep : ℝ, 0 < Cstep ∧
    ∃ kappa : ℝ, kappa = (d : ℝ) + 2 ∧ 0 ≤ kappa ∧
    ∀ rho sigma : ℝ, 1 / 2 ≤ rho → rho < sigma → sigma ≤ 3 / 4 →
    let theta := (rho + 3 * sigma) / 4
    let E := (univ : Set (Space d)) ∩ Metric.ball (0 : Space d) theta
    ∃ (eta : Space d → ℝ) (zeta : ℝ → ℝ),
      ContDiff ℝ (↑(⊤ : ℕ∞)) eta ∧
      (∀ x, eta x ∈ Icc (0 : ℝ) 1) ∧
      (∀ x ∈ Metric.closedBall 0 rho, eta x = 1) ∧
      HasCompactSupport eta ∧
      tsupport eta ⊆ Metric.ball 0 ((rho + theta) / 2) ∧
      tsupport eta ⊆ Metric.ball 0 ((rho + sigma) / 2) ∧
      LipschitzWith (Real.toNNReal (Cchi / (sigma - rho))) eta ∧
      ContDiff ℝ (↑(⊤ : ℕ∞)) zeta ∧
      (∀ t, zeta t ∈ Icc (0 : ℝ) 1) ∧
      (∀ t, t ≤ -sigma ^ (2 * s) → zeta t = 0) ∧
      (∀ t, -rho ^ (2 * s) ≤ t → zeta t = 1) ∧
      (∀ t, |deriv (fun t => zeta t ^ 2) t| ≤ Ctime / (sigma - rho) ^ 2) ∧
    ∀ (K : Kernel d), IsEllipticKernel s lambda Lambda K →
    ∀ (u : SpaceTime d → ℝ),
      IsWeakSolution s K (Ioo (-1) 0) (Metric.ball 0 (16 / 7)) u (fun _ => 0) →
      (∀ᵐ z ∂volume.restrict (Ioo (-1) 0 ×ˢ (univ : Set (Space d))), 0 ≤ u z) →
    ∀ pTail : ℝ≥0∞, 2 ≤ pTail →
      tailTimeNorm pTail (Ioo (-1) 0) s (8 / 7) 0 u < ∞ →
    let I := Ioo (-sigma ^ (2 * s)) 0
    let T : ℝ → ℝ := fun t => (tail s 1 0 u t).toReal
    let H : ℝ → ℝ := fun t => Cstatic * ∫ τ in (-1 : ℝ)..t, T τ
    let v : SpaceTime d → ℝ := fun z => u z - H z.1
    ContinuousOn H (Icc (-1) 0) ∧
    (∀ t ∈ Icc (-1) 0, 0 ≤ H t) ∧
    ∃ h : ℝ → Lp ℝ 2 (volume.restrict E),
      ContinuousOn h (Icc (-1) 0) ∧
      (∀ᵐ t ∂volume.restrict (Ioo (-1) 0),
        (h t : Space d → ℝ) =ᵐ[volume.restrict E] (fun x => eta x * v (t, x))) ∧
    ∀ k : ℝ, 0 ≤ k →
    ∃ (cE : Lp ℝ 2 (volume.restrict E))
      (hlevel : ℝ → Lp ℝ 2 (volume.restrict E)),
      (cE : Space d → ℝ) =ᵐ[volume.restrict E] (fun x => k * eta x) ∧
      hlevel = (fun t => h t - cE) ∧
      ContinuousOn hlevel (Icc (-1) 0) ∧
      (∀ᵐ t ∂volume.restrict I,
        (positivePartL2 (hlevel t) : Space d → ℝ) =ᵐ[volume.restrict E]
          (fun x => eta x * levelPositivePart k (v (t, x)))) ∧
    let w : SpaceTime d → ℝ := fun z => levelPositivePart k (v z)
    let V : SpaceTime d → ℝ := fun z => zeta z.1 * (eta z.2 * w z)
    let M : ℝ → ℝ := fun t => ∫ x in Metric.ball 0 sigma, w (t, x) ^ 2
    let A : ℝ → ℝ := fun t =>
      (∫ x in Metric.ball 0 sigma, w (t, x)) * (∫ x in Metric.ball 0 1, u (t, x))
    let D := (∫ t in I, |deriv (fun t => zeta t ^ 2) t| *
        positivePartPotential (hlevel t)) +
      Cstatic * (sigma - rho) ^ (-2 * s) * (∫ t in I, zeta t ^ 2 * M t) +
      Cstatic * (sigma - rho) ^ (-((d : ℝ) + 2 * s)) *
        (∫ t in I, zeta t ^ 2 * A t)
    let Y : ℝ := ∫ z in I ×ˢ Metric.ball (0 : Space d) sigma, w z ^ 2
    let L : ℝ := ∫ z in I ×ˢ Metric.ball (0 : Space d) sigma, w z
    let N : ℝ := (mixedLpNorm ∞ 2 (Ioo (-1) 0) (Metric.ball (0 : Space d) 1) u).toReal
    let B : ℝ := Cstep * (sigma - rho) ^ (-kappa) * (Y + N * L)
    let energy : ℝ≥0∞ := ∫⁻ t in I, fractionalEnergy s univ univ (fun x => V (t, x))
    MemLp w 2 (volume.restrict (I ×ˢ Metric.ball (0 : Space d) sigma)) ∧
    Integrable (fun z => w z ^ 2) (volume.restrict (I ×ˢ Metric.ball (0 : Space d) sigma)) ∧
    Integrable w (volume.restrict (I ×ˢ Metric.ball (0 : Space d) sigma)) ∧
    mixedLpNorm ∞ 2 (Ioo (-1) 0) (Metric.ball (0 : Space d) 1) u < ∞ ∧
    0 ≤ Y ∧ 0 ≤ L ∧ 0 ≤ N ∧
    0 ≤ D ∧
    D ≤ (Ctime / 2 + Cstatic + Cstatic *
      Real.sqrt ((volume : Measure (Space d)) (Metric.ball (0 : Space d) 1)).toReal) *
        (sigma - rho) ^ (-kappa) * (Y + N * L) ∧
    AEStronglyMeasurable V (volume.restrict (I ×ˢ (univ : Set (Space d)))) ∧
    mixedLpNorm ∞ 2 I univ V < ∞ ∧ energy < ∞ ∧
    (mixedLpNorm ∞ 2 I univ V) ^ 2 + energy ≤ ENNReal.ofReal B ∧
    (mixedLpNorm ∞ 2 I univ V) ^ 2 ≤ ENNReal.ofReal B ∧
    energy ≤ ENNReal.ofReal B ∧
    (mixedLpNorm ∞ 2 I univ V).toReal ^ 2 ≤ B ∧ energy.toReal ≤ B := by
  obtain ⟨Cchi, hCchi, Cstatic, hCstatic, Ctime, hCtime, hfamily⟩ :=
    publicWeak_original_shiftedTail_cutoff_estimate_exists hd hs0 hs1 hds hlambda hLambda
  let S : ℝ := Real.sqrt ((volume : Measure (Space d)) (Metric.ball (0 : Space d) 1)).toReal
  let Cbase : ℝ := Ctime / 2 + Cstatic + Cstatic * S
  let Cstep : ℝ := (2 + 2 / lambda) * Cbase
  let kappa : ℝ := (d : ℝ) + 2
  have hS : 0 ≤ S := Real.sqrt_nonneg _
  have hCbase : 0 < Cbase := by
    have hprod := mul_nonneg hCstatic.le hS
    dsimp only [Cbase]
    linarith only [hCtime, hCstatic, hprod]
  have hfac : 0 < 2 + 2 / lambda := add_pos (by norm_num) (div_pos (by norm_num) hlambda)
  have hCstep : 0 < Cstep := mul_pos hfac hCbase
  have hkappa : 0 ≤ kappa := by dsimp only [kappa]; positivity
  refine ⟨Cchi, hCchi, Cstatic, hCstatic, Ctime, hCtime,
    Cstep, hCstep, kappa, rfl, hkappa, ?_⟩
  intro rho sigma hrho hrs hsigma theta E
  obtain ⟨eta, zeta, heta, herange, heone, hecompact, hesupp, hesupp', helip,
    hzeta, hzrange, hzzero, hzone, hzderiv, hPDE⟩ := hfamily rho sigma hrho hrs hsigma
  refine ⟨eta, zeta, heta, herange, heone, hecompact, hesupp, hesupp', helip,
    hzeta, hzrange, hzzero, hzone, hzderiv, ?_⟩
  intro K hK u hu hu0 pTail hpTail htail I T H v
  obtain ⟨hHcont, h, hhcont, hhrep, hlevels⟩ := hPDE K hK u hu hu0 pTail hpTail htail
  have hshift := publicWeak_original_tailPrimitive_shift_data hd hs0 hs1
    Cstatic hCstatic.le K u hu hu0 pTail hpTail htail
  have hH0 : ∀ t ∈ Icc (-1 : ℝ) 0, 0 ≤ H t := fun t ht => (hshift.2.2.2.2.1 t ht).1
  have hvweak : IsWeakSolution s K (Ioo (-1) 0) (Metric.ball 0 1) v
      (fun z => -Cstatic * T z.1) := hshift.2.2.2.2.2.2.1
  refine ⟨hHcont, hH0, h, hhcont, hhrep, ?_⟩
  intro k hk
  obtain ⟨cE, hlevel, hcE, hlevel_eq, hlevel_cont, hsections,
    hVmeas, hfinite, hD0, hnormD, henergyInt, henergyD⟩ := hlevels k hk
  refine ⟨cE, hlevel, hcE, hlevel_eq, hlevel_cont, hsections, ?_⟩
  intro w V M A D Y L N B energy
  have hsigma0 : 0 < sigma := by linarith only [hrho, hrs]
  have hsigma1 : sigma ≤ 1 := hsigma.trans (by norm_num)
  have hgap : 0 < sigma - rho := sub_pos.mpr hrs
  have hgap1 : sigma - rho < 1 := by linarith only [hrho, hsigma]
  have hsigpow : sigma ^ (2 * s) ≤ 1 := by
    simpa only [Real.one_rpow] using
      Real.rpow_le_rpow hsigma0.le hsigma1 (mul_nonneg (by norm_num) hs0.le)
  have hI : I ⊆ Ioo (-1 : ℝ) 0 := by
    intro t ht
    exact ⟨lt_of_le_of_lt (neg_le_neg hsigpow) ht.1, ht.2⟩
  have hIcc : Icc (-sigma ^ (2 * s)) 0 ⊆ Icc (-1 : ℝ) 0 := by
    intro t ht
    exact ⟨(neg_le_neg hsigpow).trans ht.1, ht.2⟩
  have hB : Metric.ball (0 : Space d) sigma ⊆ Metric.ball 0 1 :=
    Metric.ball_subset_ball hsigma1
  have hEN : E ⊆ Metric.ball (0 : Space d) sigma :=
    inter_subset_right.trans (Metric.ball_subset_ball (by
      dsimp only [theta]
      linarith only [hrs]))
  obtain ⟨hw2, hwsq, hw1, hMint, hlmass, hMY, hlL, hM0, hl0, hY0, hL0, hlocal⟩ :=
    shiftedCaccioppoli_level_data hk v hI hB hvweak.2.2.2.1 hvweak.2.2.2.2.2.2.1
  have hN0 : 0 ≤ N := ENNReal.toReal_nonneg
  let lmass : ℝ → ℝ := fun t => ∫ x in Metric.ball (0 : Space d) sigma, w (t, x)
  obtain ⟨hNfin, hNlocal, hNreal, humlocal⟩ :=
    shiftedCaccioppoli_parent_norm u hu.2.2.2.1 hu.2.2.2.2.2.1 hI
  have hu0local := ae_restrict_of_ae_restrict_of_subset
    (prod_mono hI (subset_univ (Metric.ball (0 : Space d) 1))) hu0
  have hu0slices := ae_slices_of_ae_spacetime_restrict hu0local
  have hmassEq : (fun t => (∫ x in Metric.ball (0 : Space d) 1, |u (t, x)|) * lmass t)
      =ᵐ[volume.restrict I] A := by
    filter_upwards [hu0slices] with t ht
    have heq : (∫ x in Metric.ball (0 : Space d) 1, |u (t, x)|) =
        ∫ x in Metric.ball (0 : Space d) 1, u (t, x) := by
      apply integral_congr_ae
      filter_upwards [ht] with x hx
      exact abs_of_nonneg hx
    dsimp only [A, lmass]
    rw [heq]
    exact mul_comm _ _
  obtain ⟨hAint, hA0, hAbound⟩ := shiftedCaccioppoli_parent_mass
    measurableSet_Ioo u lmass A humlocal hNlocal hNreal hlmass hl0 hlL hL0 hmassEq
  have hpot := positiveLevel_cutoff_trace_potential_le_mass I E
    (Metric.ball 0 sigma) hEN eta herange v k hlevel hsections hlocal
  have hpotentialCont : ContinuousOn (fun t => positivePartPotential (hlevel t))
      (Icc (-sigma ^ (2 * s)) 0) := by
    change ContinuousOn (fun t => (1 / 2 : ℝ) * ‖positivePartL2 (hlevel t)‖ ^ 2) _
    exact continuousOn_const.mul
      ((positivePartL2_continuous.comp_continuousOn (hlevel_cont.mono hIcc)).norm.pow 2)
  have hDbound : D ≤ Cbase * (sigma - rho) ^ (-kappa) * (Y + N * L) :=
    shiftedCaccioppoli_gap_budget d hs1 hgap hgap1 hCtime hCstatic hS hY0 hN0 hL0
      zeta hzeta hzrange hzderiv (fun t => positivePartPotential (hlevel t)) M A
      hpotentialCont (fun _ => by rw [positivePartPotential]; positivity)
      hMint hM0 hAint hA0 hMY hAbound hpot
  have hcoarse : 0 ≤ Cbase * (sigma - rho) ^ (-kappa) * (Y + N * L) := by positivity
  have hFinal := shiftedCaccioppoli_finish hlambda hD0 hcoarse hDbound zeta
    (fun z : SpaceTime d => eta z.2 * w z)
    (hfinite.mono fun _ ht => ht.2) henergyInt henergyD hnormD
  refine ⟨hw2, hwsq, hw1, hNfin, hY0, hL0, hN0, hD0, hDbound, hVmeas, ?_⟩
  simpa only [B, Cstep, mul_assoc] using hFinal

end MathLeanDirichletHeatKernelBounds.Internal.Interior
