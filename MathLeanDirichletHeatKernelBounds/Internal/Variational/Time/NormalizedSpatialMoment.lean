/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.OriginalScalarBalance
import MathLeanDirichletHeatKernelBounds.Internal.Interior.BufferedTailTimeNorm
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.WeakSolutionTransport
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! The actual normalized original weak solution produces a fixed squared
ball-cutoff moment on a displaced interior cylinder. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set
open MathLeanDirichletHeatKernelBounds.Internal
open MathLeanDirichletHeatKernelBounds.Internal.Interior
open scoped ENNReal Interval

/-- The squared-cutoff moment has an absolutely continuous representative on the closed interval.
Its increments are given by the original energy form, without assigning endpoint values to the raw
solution. -/
theorem publicWeak_normalized_original_ballCutoffSquared_spatialMoment
    {d : ℕ} (hd : 0 < d) {s lambda Lambda : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) {K : Kernel d}
    (hK : IsEllipticKernel s lambda Lambda K)
    (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda)
    {u : SpaceTime d → ℝ}
    (hweak : IsWeakSolution s K (Ioo (-1 : ℝ) 0)
      (Metric.ball (0 : Space d) 2) u 0)
    (htail : tailTimeNorm ∞ (Ioo (-1 : ℝ) 0) s 1 (0 : Space d) u < ∞)
    (hbound : ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict
      (Ioo (-1 : ℝ) 0 ×ˢ Metric.ball (0 : Space d) 2), |u z| ≤ 1)
    {r : ℝ} (hr : 0 < r) (hrsmall : r ≤ 1 / 16)
    (x₀ : Space d) (hx₀ : ‖x₀‖ ≤ 1 / 4) :
    ∃ h : ℝ → Lp ℝ 2 (volume.restrict (Metric.ball x₀ (2 * r))),
      ContinuousOn h (Icc (-(1 / 4 : ℝ)) 0) ∧
      (∀ᵐ t ∂volume.restrict (Ioo (-(1 / 4 : ℝ)) 0),
        (h t : Space d → ℝ) =ᵐ[volume.restrict (Metric.ball x₀ (2 * r))]
          (fun x => ballCutoff x₀ (16 * r / 7) (by positivity) x * u (t, x))) ∧
      ∃ m : ℝ → ℝ,
        (∀ t, m t = weightedScalarPotential (fun q : ℝ => q)
          (fun x => (ballCutoff x₀ r hr x) ^ 2) (h t)) ∧
        ContinuousOn m (Icc (-(1 / 4 : ℝ)) 0) ∧
        AbsolutelyContinuousOnInterval m (-(1 / 4 : ℝ)) 0 ∧
        Integrable (fun t => energyForm K t (fun x => u (t, x))
          (fun x => (ballCutoff x₀ r hr x) ^ 2))
          (volume.restrict (Ioo (-(1 / 4 : ℝ)) 0)) ∧
        (∀ᵐ t ∂volume.restrict (Ioo (-(1 / 4 : ℝ)) 0),
          Integrable (energyIntegrand K t (fun x => u (t, x))
            (fun x => (ballCutoff x₀ r hr x) ^ 2)) volume) ∧
        (∀ rtime ttime : ℝ, rtime ∈ Icc (-(1 / 4 : ℝ)) 0 →
          ttime ∈ Icc (-(1 / 4 : ℝ)) 0 → rtime ≤ ttime →
          m ttime - m rtime =
            -(∫ t in rtime..ttime, energyForm K t
              (fun x => u (t, x))
              (fun x => (ballCutoff x₀ r hr x) ^ 2))) ∧
        (∀ᵐ t ∂volume.restrict (Ioo (-(1 / 4 : ℝ)) 0),
          m t = ∫ x in Metric.ball x₀ (2 * r),
            (ballCutoff x₀ r hr x) ^ 2 * u (t, x)) := by
  let Iorig : Set ℝ := Ioo (-1 : ℝ) 0
  let I : Set ℝ := Ioo (-(1 / 4 : ℝ)) 0
  have hIincl : I ⊆ Iorig := by
    intro t ht
    exact ⟨by linarith [ht.1], ht.2⟩
  have hrOuter : 16 * r / 7 ≤ (1 : ℝ) / 7 := by
    nlinarith [hrsmall]
  have hBallSubset : Metric.ball x₀ (16 * r / 7) ⊆
      Metric.ball (0 : Space d) 2 := by
    intro x hx
    apply Metric.mem_ball.mpr
    have hdx : dist x x₀ < 16 * r / 7 := Metric.mem_ball.mp hx
    have hx₀dist : dist x₀ (0 : Space d) ≤ (1 : ℝ) / 4 := by
      simpa [dist_eq_norm] using hx₀
    calc
      dist x (0 : Space d) ≤ dist x x₀ + dist x₀ (0 : Space d) :=
        dist_triangle x x₀ 0
      _ < 2 := by linarith only [hdx, hx₀dist, hrOuter]
  /- Restrict the original weak equation before deriving the displaced tail. -/
  have hweakSmall : IsWeakSolution s K I
      (Metric.ball x₀ (16 * r / 7)) u 0 :=
    IsWeakSolution.restrict_space s K I (Metric.ball (0 : Space d) 2)
      (Metric.ball x₀ (16 * r / 7)) u 0
      (IsWeakSolution.restrict_time s K Iorig I (Metric.ball (0 : Space d) 2)
        u 0 hweak isOpen_Ioo hIincl) Metric.isOpen_ball hBallSubset
  have huMeas : AEStronglyMeasurable u
      (volume.restrict (I ×ˢ (Set.univ : Set (Space d)))) :=
    hweakSmall.2.2.2.1
  have hlocal : ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict
      (I ×ˢ Metric.ball (0 : Space d) 2), |u z| ≤ 1 :=
    ae_restrict_of_ae_restrict_of_subset
      (Set.prod_mono hIincl (Set.Subset.rfl :
        Metric.ball (0 : Space d) 2 ⊆ Metric.ball (0 : Space d) 2)) hbound
  have htailParent : tailTimeNorm ∞ I s 1 (0 : Space d) u < ∞ := by
    have hle : tailTimeNorm ∞ I s 1 (0 : Space d) u ≤
        tailTimeNorm ∞ Iorig s 1 (0 : Space d) u :=
      eLpNorm_mono_measure _ (Measure.restrict_mono hIincl le_rfl)
    exact hle.trans_lt htail
  have hrSmall : 0 < 8 * r / 7 := by positivity
  have hrSmallParent : 8 * r / 7 ≤ 1 := by nlinarith [hrsmall]
  have hx₀Parent : dist x₀ (0 : Space d) ≤ (2 : ℝ) / 4 := by
    have hx₀dist : dist x₀ (0 : Space d) ≤ (1 : ℝ) / 4 := by
      simpa [dist_eq_norm] using hx₀
    linarith
  obtain ⟨htailSmall, _hboundSmall⟩ :=
    ordinaryTailTimeNorm_top_buffered_center_bound
      hd (s := s) (R := 2) hs0 (by norm_num)
      (0 : Space d) x₀ hx₀Parent (r := 8 * r / 7) hrSmall (by norm_num; exact hrSmallParent)
      I (1 : ℝ) (by norm_num) u huMeas hlocal (by simpa only [show (2 : ℝ) / 2 = 1 by norm_num]
        using htailParent)
  have hab : -(1 / 4 : ℝ) < 0 := by norm_num
  obtain ⟨h, hcont, htrace, hbalance⟩ :=
    publicWeak_original_scalar_balance hd hs0 hs1 hab x₀ hr hK
      hlambda hLambda hweakSmall ∞ (by simp) htailSmall
  let Φ : ℝ → ℝ := fun q => q
  let g : ℝ → ℝ := fun _ => 1
  have hΦ : ∀ q, HasDerivAt Φ (g q) q := by
    intro q
    change HasDerivAt (fun q : ℝ => q) (1 : ℝ) q
    exact hasDerivAt_id' q
  have hg : LipschitzWith 0 g := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro x y
    simp [g]
  have hB : ∀ q, ‖g q‖ ≤ (1 : ℝ) := by
    intro q
    norm_num [g]
  obtain ⟨hEnergyTimeRaw, hEnergyAERaw, hAC, hinc⟩ :=
    hbalance Φ g 0 1 hΦ hg hB
  let weight : Space d → ℝ := fun x => (ballCutoff x₀ r hr x) ^ 2
  have hEnergyTime : Integrable
      (fun t => energyForm K t (fun x => u (t, x))
        (fun x => weight x)) (volume.restrict I) := by
    simpa only [weight, g, mul_one, I] using hEnergyTimeRaw
  have hEnergyAE : ∀ᵐ t ∂volume.restrict I,
      Integrable (energyIntegrand K t (fun x => u (t, x))
        (fun x => weight x)) volume := by
    filter_upwards [hEnergyAERaw] with t ht
    simpa only [weight, g, mul_one, I] using ht
  let m : ℝ → ℝ := fun t => weightedScalarPotential Φ weight (h t)
  have hmAC : AbsolutelyContinuousOnInterval m (-(1 / 4 : ℝ)) 0 := by
    simpa only [m, weight] using hAC
  have hmcont : ContinuousOn m (Icc (-(1 / 4 : ℝ)) 0) := by
    simpa only [uIcc_of_le hab.le] using hmAC.continuousOn
  have hmEq : ∀ t, m t = weightedScalarPotential Φ weight (h t) := by
    intro t
    rfl
  have hmInc : ∀ rtime ttime : ℝ,
      rtime ∈ Icc (-(1 / 4 : ℝ)) 0 →
      ttime ∈ Icc (-(1 / 4 : ℝ)) 0 → rtime ≤ ttime →
      m ttime - m rtime =
        -(∫ t in rtime..ttime, energyForm K t
          (fun x => u (t, x)) (fun x => weight x)) := by
    intro rtime ttime hrtime httime hrt
    have he := hinc rtime ttime hrtime httime hrt
    simp only [g, mul_one] at he
    change weightedScalarPotential Φ weight (h ttime) -
      weightedScalarPotential Φ weight (h rtime) +
        (∫ t in rtime..ttime, energyForm K t
          (fun x => u (t, x)) (fun x => weight x)) = 0 at he
    linarith only [he]
  have hmoment : ∀ᵐ t ∂volume.restrict I,
      m t = ∫ x in Metric.ball x₀ (2 * r), weight x * u (t, x) := by
    filter_upwards [htrace] with t ht
    unfold m weightedScalarPotential
    apply integral_congr_ae
    filter_upwards [ht] with x hx
    by_cases hcut : ballCutoff x₀ r hr x = 0
    · simp [weight, Φ, hcut]
    · have hsupport : x ∈ Function.support (ballCutoff x₀ r hr) :=
        Function.mem_support.mpr hcut
      rw [ballCutoff_support] at hsupport
      have houter : ballCutoff x₀ (16 * r / 7) (by positivity) x = 1 := by
        apply ballCutoff_one
        apply Metric.mem_closedBall.mpr
        have hdist := Metric.mem_ball.mp hsupport
        linarith only [hdist, hr]
      calc
        weight x * Φ ((h t : Space d → ℝ) x) =
            weight x * Φ (ballCutoff x₀ (16 * r / 7) (by positivity) x * u (t, x)) := by
              rw [hx]
        _ = weight x * u (t, x) := by simp [weight, Φ, houter]
  refine ⟨h, hcont, htrace, m, hmEq, hmcont, hmAC, hEnergyTime,
    hEnergyAE, hmInc, hmoment⟩

end MathLeanDirichletHeatKernelBounds.Internal.Variational
