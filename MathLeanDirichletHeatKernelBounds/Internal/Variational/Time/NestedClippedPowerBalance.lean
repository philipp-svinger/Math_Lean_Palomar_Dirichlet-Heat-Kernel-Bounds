/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.NestedOriginalScalarBalance
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.WeightedPowerPotential
public import MathLeanDirichletHeatKernelBounds.Internal.Interior.ClosedTraceUpperBound

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Nested-cutoff power balance on a common closed-time trace for all regularization and cutoff
parameters. See Kassmann–Weidner's Lemma MSgen. -/

public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set Filter
open MathLeanDirichletHeatKernelBounds.Internal
open scoped NNReal ENNReal Topology InnerProductSpace Interval

/-- Actual nested-cutoff power testing, retaining one nonnegative closed trace
before all regularizations and exponents, and the original signed pair integrability. -/
theorem publicWeak_nested_original_clipped_power_balance
    {d : ℕ} (hd : 0 < d) {s lambda Lambda : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1)
    (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda) :
    ∃ Cchi : ℝ, 0 < Cchi ∧ ∃ Cenergy : ℝ, 0 < Cenergy ∧
      ∀ (x₀ : Space d) (r : ℝ) (hr : 0 < r),
        ∀ rho sigma : ℝ, 0 ≤ rho → rho < sigma → sigma ≤ r / 2 →
        ∃ eta : Space d → ℝ,
          ContDiff ℝ (↑(⊤ : ℕ∞)) eta ∧
          (∀ x, eta x ∈ Icc (0 : ℝ) 1) ∧
          (∀ x ∈ Metric.closedBall x₀ rho, eta x = 1) ∧
          HasCompactSupport eta ∧
          tsupport eta ⊆ Metric.ball x₀ ((rho + sigma) / 2) ∧
          LipschitzWith (Real.toNNReal (Cchi / (sigma - rho))) eta ∧
          ∀ (a b : ℝ), a < b → ∀ (K : Kernel d),
            IsEllipticKernel s lambda Lambda K → ∀ u : SpaceTime d → ℝ,
            IsWeakSolution s K (Ioo a b) (Metric.ball x₀ (16 * r / 7)) u 0 →
            ∀ p : ℝ≥0∞, 2 ≤ p →
            tailTimeNorm p (Ioo a b) s (8 * r / 7) x₀ u < ∞ →
            (∀ᵐ z ∂volume.restrict
              (Ioo a b ×ˢ (univ : Set (Space d))), 0 ≤ u z) →
            ∃ h : ℝ → Lp ℝ 2 (volume.restrict (Metric.ball x₀ (2 * r))),
              ContinuousOn h (Icc a b) ∧
              (∀ᵐ t ∂volume.restrict (Ioo a b),
                (h t : Space d → ℝ) =ᵐ[volume.restrict (Metric.ball x₀ (2 * r))]
                  (fun x => ballCutoff x₀ (16 * r / 7) (by positivity) x * u (t, x))) ∧
              (∀ t ∈ Icc a b, ∀ᵐ x ∂volume.restrict (Metric.ball x₀ (2 * r)),
                0 ≤ (h t : Space d → ℝ) x) ∧
              ∀ (ε θ : ℝ), 0 < ε → θ < 1 → θ ≠ 0 →
                (∀ t ∈ Icc a b, Integrable
                  (fun x => eta x ^ 2 * (((h t : Space d → ℝ) x + ε) ^ θ))
                  (volume.restrict (Metric.ball x₀ (2 * r)))) ∧
                (∀ᵐ t ∂volume.restrict (Ioo a b),
                  Integrable (energyIntegrand K t (fun x => u (t, x))
                    (fun x => -(eta x ^ 2) * (u (t, x) + ε) ^ (θ - 1))) volume) ∧
                Integrable
                  (fun t => energyForm K t (fun x => u (t, x))
                    (fun x => eta x ^ 2 *
                      (u (t, x) + ε) ^ (θ - 1)))
                  (volume.restrict (Ioo a b)) ∧
                AbsolutelyContinuousOnInterval
                  (fun t => ∫ x,
                    eta x ^ 2 *
                      (((h t : Space d → ℝ) x + ε) ^ θ)
                    ∂volume.restrict (Metric.ball x₀ (2 * r))) a b ∧
                ∀ rtime ttime : ℝ, rtime ∈ Icc a b → ttime ∈ Icc a b →
                  rtime ≤ ttime →
                  (∫ x,
                    eta x ^ 2 *
                      (((h ttime : Space d → ℝ) x + ε) ^ θ)
                    ∂volume.restrict (Metric.ball x₀ (2 * r))) -
                  (∫ x,
                    eta x ^ 2 *
                      (((h rtime : Space d → ℝ) x + ε) ^ θ)
                    ∂volume.restrict (Metric.ball x₀ (2 * r))) +
                  θ * (∫ t in rtime..ttime,
                    energyForm K t (fun x => u (t, x))
                      (fun x => eta x ^ 2 *
                        (u (t, x) + ε) ^ (θ - 1))) = 0 := by
  obtain ⟨Cchi, hCchi, Cenergy, hCenergy, hfamily⟩ :=
    publicWeak_nested_original_scalar_balance hd hs0 hs1 hlambda hLambda
  refine ⟨Cchi, hCchi, Cenergy, hCenergy, ?_⟩
  intro x₀ r hr rho sigma hrho hrs hsig
  obtain ⟨eta, hsmooth, hrange, hone, hcompact, hsupp, hlip, _, hbase⟩ :=
    hfamily x₀ r hr rho sigma hrho hrs hsig
  refine ⟨eta, hsmooth, hrange, hone, hcompact, hsupp, hlip, ?_⟩
  intro a b hab K hK u hu p hp htail hnonneg
  let D : Set (Space d) := Metric.ball x₀ (2 * r)
  let I : Set ℝ := Ioo a b
  let μ : Measure (Space d) := volume.restrict D
  let finiteBall : IsFiniteMeasure μ := scalarTestBall_finiteMeasure x₀ r hr
  have hR : 0 < 16 * r / 7 := by positivity
  obtain ⟨h, hcont, htrace, hscalar⟩ := hbase a b hab K hK u hu p hp htail
  have huNonnegSlices : ∀ᵐ t ∂volume.restrict I,
      ∀ᵐ x ∂volume, 0 ≤ u (t, x) := by
    simpa only [Measure.restrict_univ] using
      (ae_slices_of_ae_spacetime_restrict hnonneg)
  have hnonnegClosed := continuousOn_lp_ae_nonneg μ hab h hcont <| by
    filter_upwards [htrace, huNonnegSlices] with t ht hu_t
    filter_upwards [ht, ae_restrict_of_ae hu_t] with x hrep hu_x
    rw [hrep]
    exact mul_nonneg (ballCutoff_mem_Icc x₀ (16 * r / 7) hR x).1 hu_x
  refine ⟨h, hcont, htrace, hnonnegClosed, ?_⟩
  intro ε θ hε hθ hθ0
  let weight : Space d → ℝ := fun x => eta x ^ 2
  let Φ : ℝ → ℝ := clippedPowerPotential ε θ
  let g : ℝ → ℝ := clippedPowerGradient ε θ
  let L : ℝ≥0 := Real.toNNReal ((1 - θ) * ε ^ (θ - 2))
  let B : ℝ≥0 := Real.toNNReal (ε ^ (θ - 1))
  let J : Lp ℝ 2 μ → ℝ := weightedScalarPotential Φ weight
  let Eraw : ℝ → ℝ := fun t => energyForm K t (fun x => u (t, x))
    (fun x => weight x * g (u (t, x)))
  let Eθ : ℝ → ℝ := fun t => energyForm K t (fun x => u (t, x))
    (fun x => weight x * (u (t, x) + ε) ^ (θ - 1))
  let H : ℝ → ℝ := fun t => ∫ x,
    weight x * (((h t : Space d → ℝ) x + ε) ^ θ) ∂μ
  let C : ℝ := ε ^ θ * ∫ x, weight x ∂μ
  have hBval : (B : ℝ) = ε ^ (θ - 1) :=
    Real.coe_toNNReal _ (Real.rpow_pos_of_pos hε _).le
  have hB : ∀ q, ‖g q‖ ≤ (B : ℝ) := by
    intro q
    have hq := clippedPowerGradient_nonneg_le (r := q) hε hθ
    change ‖clippedPowerGradient ε θ q‖ ≤ (B : ℝ)
    rw [Real.norm_eq_abs, abs_of_nonneg hq.1, hBval]
    exact hq.2
  have hΦ : ∀ q, HasDerivAt Φ (g q) q := by
    intro q
    exact hasDerivAt_clippedPowerPotential hε hθ
  have hg : LipschitzWith L g := clippedPowerGradient_lipschitz hε hθ
  have hweightMeas : Measurable weight := by
    exact hsmooth.continuous.measurable.pow_const 2
  have hweight01 : ∀ x, 0 ≤ weight x ∧ weight x ≤ 1 := by
    exact givenScalarWeight_sq_mem_Icc eta hrange
  have hdata := hscalar Φ g L B hΦ hg hB
  rcases hdata with ⟨hErawInt, hpairRaw, _, hbalance0⟩
  have hErawInt' : Integrable Eraw (volume.restrict I) := by
    simpa only [Eraw, weight] using hErawInt
  have hbalance : ∀ rtime ttime : ℝ, rtime ∈ Icc a b →
      ttime ∈ Icc a b → rtime ≤ ttime →
      J (h ttime) - J (h rtime) +
        (∫ t in rtime..ttime, Eraw t) = 0 := by
    simpa only [J, Eraw, weight] using hbalance0
  have hgradAE : ∀ᵐ t ∂volume.restrict I,
      (fun x => weight x * g (u (t, x))) =ᵐ[volume]
        (fun x => weight x * (u (t, x) + ε) ^ (θ - 1)) := by
    filter_upwards [huNonnegSlices] with t ht
    filter_upwards [ht] with x hx
    apply congrArg (fun q : ℝ => weight x * q)
    change (ε + max (u (t, x) : ℝ) 0) ^ (θ - 1) =
      (u (t, x) + ε) ^ (θ - 1)
    rw [max_eq_left hx, add_comm ε (u (t, x))]
  have hEeq : Eraw =ᵐ[volume.restrict I] Eθ := by
    filter_upwards [hgradAE] with t ht
    exact energyForm_congr_ae K t
      (Filter.EventuallyEq.rfl : (fun x => u (t, x)) =ᵐ[volume] (fun x => u (t, x))) ht
  have hEθInt : Integrable Eθ (volume.restrict I) := hErawInt'.congr hEeq
  have hnegativePair : ∀ᵐ t ∂volume.restrict I,
      Integrable (energyIntegrand K t (fun x => u (t, x))
        (fun x => -(eta x ^ 2) * (u (t, x) + ε) ^ (θ - 1))) volume := by
    filter_upwards [hpairRaw, hgradAE] with t ht hg_t
    have hpositive : Integrable (energyIntegrand K t (fun x => u (t, x))
        (fun x => weight x * (u (t, x) + ε) ^ (θ - 1))) volume := by
      apply ht.congr
      filter_upwards [ae_pair_difference_product
        (Filter.EventuallyEq.rfl : (fun x => u (t, x)) =ᵐ[volume]
          (fun x => u (t, x))) hg_t] with z hz
      exact congrArg (fun q : ℝ => q * (K t z.1 z.2).toReal) hz
    apply hpositive.neg.congr
    filter_upwards [] with z
    simp only [Pi.neg_apply]
    change -((u (t, z.1) - u (t, z.2)) *
        (weight z.1 * (u (t, z.1) + ε) ^ (θ - 1) -
          weight z.2 * (u (t, z.2) + ε) ^ (θ - 1)) * (K t z.1 z.2).toReal) =
      (u (t, z.1) - u (t, z.2)) *
        (-(weight z.1) * (u (t, z.1) + ε) ^ (θ - 1) -
          -(weight z.2) * (u (t, z.2) + ε) ^ (θ - 1)) * (K t z.1 z.2).toReal
    ring
  have hinterval : ∀ rtime ttime : ℝ, rtime ∈ Icc a b →
      ttime ∈ Icc a b → rtime ≤ ttime →
      (∫ t in rtime..ttime, Eraw t) = (∫ t in rtime..ttime, Eθ t) := by
    intro rtime ttime hrtI httI hrt
    apply intervalIntegral.integral_congr_ae_restrict
    rw [uIoc_of_le hrt, ← restrict_Ioo_eq_restrict_Ioc]
    exact ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo hrtI.1 httI.2) hEeq
  have hpower (t : ℝ) (ht : t ∈ Icc a b) :=
    weighted_clipped_power_potential_identity weight hweightMeas hweight01
      hε hθ hθ0 (h t) (hnonnegClosed t ht)
  have hHid (t : ℝ) (ht : t ∈ Icc a b) : H t = θ * J (h t) + C :=
    (hpower t ht).2
  have hρInt : IntervalIntegrable (fun t => -(θ * Eθ t)) volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).2
      ((hEθInt.const_mul θ).neg)
  have hprimitive : ∀ t ∈ uIcc a b,
      H t = H a + (∫ q in a..t, -(θ * Eθ q)) := by
    intro t ht
    have htI : t ∈ Icc a b := by
      simpa only [uIcc_of_le hab.le] using ht
    have hbalAt := hbalance a t ⟨le_rfl, hab.le⟩ htI htI.1
    rw [hinterval a t ⟨le_rfl, hab.le⟩ htI htI.1] at hbalAt
    rw [hHid t htI, hHid a ⟨le_rfl, hab.le⟩, intervalIntegral.integral_neg,
      intervalIntegral.integral_const_mul]
    have hs := congrArg (fun z : ℝ => θ * z) hbalAt
    nlinarith only [hs]
  have hHac : AbsolutelyContinuousOnInterval H a b :=
    energyBalance_absolutelyContinuous H (fun t => -(θ * Eθ t)) hρInt hprimitive
  refine ⟨fun t ht => (hpower t ht).1, hnegativePair, hEθInt, ?_, ?_⟩
  · change AbsolutelyContinuousOnInterval H a b
    exact hHac
  · intro rtime ttime hrtI httI hrt
    have hbalanceAt := hbalance rtime ttime hrtI httI hrt
    have hHdiff : H ttime - H rtime = θ * (J (h ttime) - J (h rtime)) := by
      rw [hHid ttime httI, hHid rtime hrtI]
      ring
    change H ttime - H rtime + θ * (∫ t in rtime..ttime, Eθ t) = 0
    calc
      _ = θ * (J (h ttime) - J (h rtime) +
          (∫ t in rtime..ttime, Eraw t)) := by
        rw [hHdiff, ← hinterval rtime ttime hrtI httI hrt]
        ring
      _ = 0 := by rw [hbalanceAt]; ring

end MathLeanDirichletHeatKernelBounds.Internal.Variational

end
