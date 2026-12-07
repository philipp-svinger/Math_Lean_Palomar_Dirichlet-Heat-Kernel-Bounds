/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Interior.FiniteJointBesovBootstrap
public import MathLeanDirichletHeatKernelBounds.Internal.Interior.PhysicalTerminalPowerMomentGain
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.CappedExponentChain
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.RealLpMoments
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The final spatial Besov gain for globally translation-invariant kernels. The spatial shift is
fixed before the almost-everywhere time bound. See `Byun2023-main.tex`, lines 1390–1490. -/

public section
noncomputable section
namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open MeasureTheory Metric Set
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ENNReal

/-- Actual joint moment integrability precedes the real Fubini conversion. -/
private theorem finiteTerminal_nested_moment
    {d : ℕ} (I : Set ℝ) (B : Set (Space d)) (p A : ℝ)
    (hp : 0 < p) (hA : 0 ≤ A) (v : SpaceTime d → ℝ)
    (hv : MemLp v (ENNReal.ofReal p) (volume.restrict (I ×ˢ B)))
    (hb : eLpNorm v (ENNReal.ofReal p) (volume.restrict (I ×ˢ B)) ^ p ≤
      ENNReal.ofReal A) :
    (∫ t in I, ∫ x in B, |v (t, x)| ^ p) ≤ A := by
  obtain ⟨hi, heq⟩ := memLp_real_moment_integrable
    (volume.restrict (I ×ˢ B)) p hp v hv
  have hreal : (∫ z in I ×ˢ B, |v z| ^ p) ≤ A :=
    (ENNReal.ofReal_le_ofReal_iff hA).mp (heq.trans_le hb)
  rw [spacetime_restrict_eq_prod] at hi hreal
  rw [integral_prod _ hi] at hreal
  exact hreal

/-- A normalized unforced weak solution satisfies a terminal spatial Besov bound at any prescribed
subcritical order. -/
theorem publicWeak_finite_terminal_besov_gain
    {d : ℕ} (hd : 0 < d) {s lambda Lambda : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hlambda : 0 < lambda)
    (hLambda : lambda ≤ Lambda) (gamma : ℝ)
    (hgamma : 0 < gamma) (hgammaMax : gamma < min (2 * s) 1) :
    ∃ pReal betaT R C : ℝ,
      1 < pReal ∧ 0 < betaT ∧ betaT < 1 ∧
      gamma < betaT - (d : ℝ) / pReal ∧
      0 < R ∧ R ≤ (1 : ℝ) / 8 ∧ R ^ (2 * s) ≤ (1 : ℝ) / 2 ∧ 0 < C ∧
    ∀ {K : Kernel d}, IsEllipticKernel s lambda Lambda K →
    ∀ {u : SpaceTime d → ℝ},
      IsWeakSolution s K (Ioo (-1 : ℝ) 0) (ball 0 2) u 0 →
      (∀ (t : ℝ) (x y a : Space d), K t (x + a) (y + a) = K t x y) →
      (∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict
        (Ioo (-1 : ℝ) 0 ×ˢ ball (0 : Space d) 2), |u z| ≤ 1) →
      tailTimeNorm ∞ (Ioo (-1 : ℝ) 0) s 1 0 u ≤ 1 →
      ∀ h : Space d, ‖h‖ ≤ R / 256 →
      ∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioo (-(R ^ (2 * s)) / 2) 0),
        MemLp (fun x => u (t, x + h) - u (t, x))
          (ENNReal.ofReal pReal) (volume.restrict (ball (0 : Space d) (R / 8))) ∧
        eLpNorm (fun x => u (t, x + h) - u (t, x))
          (ENNReal.ofReal pReal) (volume.restrict (ball (0 : Space d) (R / 8))) ≤
          ENNReal.ofReal (C * ‖h‖ ^ betaT) := by
  have hdReal : 0 < (d : ℝ) := by exact_mod_cast hd
  obtain ⟨cap, hgammaCap, hcapMax, N, hN, hchain⟩ :=
    capped_exponent_chain (d : ℝ) s gamma hdReal hs0 hs1 hgamma hgammaMax
  let q : ℕ → ℝ := fun n => (n : ℝ) + 2
  let β : ℕ → ℝ := fun n => min cap (2 * s * ((n : ℝ) + 1) / ((n : ℝ) + 2))
  change (∀ n, 0 < β n ∧ β n ≤ cap ∧ β n < 1 ∧
    β n < 2 * s ∧ 0 < q n ∧ 0 < q n + 1 ∧
    β n ≤ β (n + 1) ∧ β (n + 1) ≤ (2 * s + q n * β n) / (q n + 1)) ∧
    β N = cap ∧ (β N * q N - (d : ℝ)) / (q N + 1) > gamma ∧
    β N - (d : ℝ) / q N > gamma at hchain
  have hβpos : 0 < β N := (hchain.1 N).1
  have hβone : β N < 1 := (hchain.1 N).2.2.1
  have hq : 2 ≤ q N := by
    dsimp [q]
    linarith only [show (0 : ℝ) ≤ (N : ℝ) from Nat.cast_nonneg N]
  have hqpos : 0 < q N := by linarith only [hq]
  let pReal : ℝ := q N + 1
  let betaT : ℝ := q N * β N / pReal
  have hpOne : 1 < pReal := by dsimp [pReal]; linarith only [hq]
  have hp : 0 < pReal := lt_trans zero_lt_one hpOne
  have hbetaT : 0 < betaT := div_pos (mul_pos hqpos hβpos) hp
  have hbetaTOne : betaT < 1 := by
    apply (div_lt_iff₀ hp).2
    have hmul : q N * β N < q N := by
      simpa only [mul_one] using mul_lt_mul_of_pos_left hβone hqpos
    dsimp [pReal]
    linarith only [hmul]
  have hgain : gamma < betaT - (d : ℝ) / pReal := by
    have heq : betaT - (d : ℝ) / pReal =
        (β N * q N - (d : ℝ)) / (q N + 1) := by
      dsimp [betaT, pReal]
      ring
    rw [heq]
    exact hchain.2.2.1
  have hexponent : pReal * betaT = q N * β N := by
    dsimp [betaT]
    field_simp [hp.ne']
  obtain ⟨κ, hκ, hκsmall, hκtime, hbootstrap⟩ :=
    publicWeak_finite_joint_besov_bootstrap hd hs0 hs1 hlambda hLambda
      cap (hgamma.trans hgammaCap) hcapMax
  let R : ℝ := κ ^ (N + 1)
  have hR : 0 < R := pow_pos hκ _
  have hκone : κ ≤ 1 := hκsmall.trans (by norm_num)
  have hRκ : R ≤ κ := by
    dsimp [R]
    rw [pow_succ]
    exact mul_le_of_le_one_left hκ.le (pow_le_one₀ hκ.le hκone)
  have hRsmall : R ≤ (1 : ℝ) / 8 :=
    hRκ.trans (hκsmall.trans (by norm_num))
  have hRtime : R ^ (2 * s) ≤ (1 : ℝ) / 2 :=
    ((Real.rpow_le_rpow hR.le hRκ (by positivity)).trans hκtime).trans (by norm_num)
  obtain ⟨CN, hCN, hjoint⟩ := hbootstrap N
  obtain ⟨Ct, hCt, hterminal⟩ := publicWeak_physical_terminal_power_moment_gain
    hd hs0 hs1 hlambda hLambda (q N) (β N) hq hβpos R hR hRsmall hRtime
  let M : ℝ := 2 * Ct * CN
  let C : ℝ := M ^ (1 / pReal)
  have hM : 0 < M := by dsimp [M]; positivity
  have hC : 0 < C := Real.rpow_pos_of_pos hM _
  refine ⟨pReal, betaT, R, C, hpOne, hbetaT, hbetaTOne, hgain,
    hR, hRsmall, hRtime, hC, ?_⟩
  intro K hK u hu htrans hlocal htail
  have hfinite : tailTimeNorm ∞ (Ioo (-1 : ℝ) 0) s 1 0 u < ∞ :=
    htail.trans_lt (by norm_num)
  have hS : (tailTimeNorm ∞ (Ioo (-1 : ℝ) 0) s 1 0 u).toReal ≤ 1 := by
    simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono (by norm_num) htail
  have hmoment : ∀ a : Space d, ‖a‖ ≤ R / 256 →
      (∫ t in Ioo (0 - R ^ (2 * s)) 0,
        ∫ x in ball (0 : Space d) (R / 2),
          |u (t, x + a) - u (t, x)| ^ q N) ≤ CN * ‖a‖ ^ (q N * β N) := by
    intro a ha
    obtain ⟨hm, hb⟩ := hjoint hK hu htrans hlocal htail a ha
    simpa only [zero_sub] using finiteTerminal_nested_moment
      (Ioo (-(R ^ (2 * s))) 0) (ball (0 : Space d) (R / 2))
      (q N) (CN * ‖a‖ ^ (q N * β N)) hqpos (by positivity)
      (fun z : SpaceTime d => u (z.1, z.2 + a) - u z) hm hb
  intro h hh
  have hterminalAE := hterminal hK hu htrans hfinite hlocal
    0 (by norm_num) 0 (by norm_num) CN hCN.le hmoment h hh
  have hterminalAE' : ∀ᵐ t ∂(volume : Measure ℝ).restrict
      (Ioo (-(R ^ (2 * s)) / 2) 0),
      MemLp (fun x => u (t, x + h) - u (t, x))
        (ENNReal.ofReal pReal) (volume.restrict (ball (0 : Space d) (R / 8))) ∧
      eLpNorm (fun x => u (t, x + h) - u (t, x))
        (ENNReal.ofReal pReal) (volume.restrict (ball (0 : Space d) (R / 8))) ^ pReal ≤
        ENNReal.ofReal (Ct *
          (1 + (tailTimeNorm ∞ (Ioo (-1 : ℝ) 0) s 1 0 u).toReal) *
          CN * ‖h‖ ^ (q N * β N)) := by
    simpa only [zero_sub, neg_div] using hterminalAE
  have hcoef : Ct *
      (1 + (tailTimeNorm ∞ (Ioo (-1 : ℝ) 0) s 1 0 u).toReal) * CN ≤ M := by
    dsimp [M]
    have ht : Ct *
        (1 + (tailTimeNorm ∞ (Ioo (-1 : ℝ) 0) s 1 0 u).toReal) ≤ 2 * Ct := by
      calc
        _ ≤ Ct * 2 := mul_le_mul_of_nonneg_left (by linarith only [hS]) hCt.le
        _ = _ := mul_comm _ _
    exact mul_le_mul_of_nonneg_right ht hCN.le
  filter_upwards [hterminalAE'] with t ht
  have hb : eLpNorm (fun x => u (t, x + h) - u (t, x))
      (ENNReal.ofReal pReal) (volume.restrict (ball (0 : Space d) (R / 8))) ^ pReal ≤
      ENNReal.ofReal (M * ‖h‖ ^ (pReal * betaT)) := by
    rw [hexponent]
    exact ht.2.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right hcoef (Real.rpow_nonneg (norm_nonneg h) _)))
  exact eLpNorm_le_of_rpow_le
    (volume.restrict (ball (0 : Space d) (R / 8)))
    pReal M ‖h‖ betaT hp hM.le (norm_nonneg h) hbetaT.le
    (fun x => u (t, x + h) - u (t, x)) ht.1.aestronglyMeasurable hb

end MathLeanDirichletHeatKernelBounds.Internal.Interior
