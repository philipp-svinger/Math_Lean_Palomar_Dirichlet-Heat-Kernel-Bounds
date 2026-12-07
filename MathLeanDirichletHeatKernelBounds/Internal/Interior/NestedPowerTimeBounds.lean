/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Interior.NestedPowerEnergyData
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.WeightedPowerTimeBounds
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.MeasureBasics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Time estimates for nested cutoff powers of unforced symmetric weak solutions. One closed trace
works for all exponents, regularizations, and temporal cutoffs. -/

public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open MeasureTheory Set Filter
open MathLeanDirichletHeatKernelBounds.Internal
open MathLeanDirichletHeatKernelBounds.Internal.Variational
open scoped ENNReal NNReal Topology Interval

/-- Joint actual temporal and energy estimates for any chosen nonnegative
smooth temporal test cutoff vanishing at both endpoints. All spatial and
integrability inputs are produced from the original PDE data internally.
The original closed balance and the same continuous nonnegative trace remain
available alongside the two estimates. -/
theorem publicWeak_nested_power_time_bounds
    {d : ℕ} (hd : 0 < d) {s lambda Lambda : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1)
    (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda) :
    ∃ Cchi : ℝ, 0 < Cchi ∧ ∃ Cdata : ℝ, 0 < Cdata ∧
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
                let M : ℝ → ℝ := fun t =>
                  ∫ x in Metric.ball x₀ sigma, (u (t, x) + ε) ^ θ
                let Eplus : ℝ → ℝ := fun t =>
                  energyForm K t (fun x => u (t, x))
                    (fun x => eta x ^ 2 * (u (t, x) + ε) ^ (θ - 1))
                let D : ℝ → ℝ := fun t => (fractionalEnergy s univ univ
                  (fun x => eta x * (u (t, x) + ε) ^ (θ / 2))).toReal
                let H : ℝ → ℝ := fun t => ∫ x in Metric.ball x₀ (2 * r),
                  eta x ^ 2 * (((h t : Space d → ℝ) x + ε) ^ θ)
                Integrable M (volume.restrict (Ioo a b)) ∧
                Integrable Eplus (volume.restrict (Ioo a b)) ∧
                Integrable D (volume.restrict (Ioo a b)) ∧
                (∀ᵐ t ∂volume.restrict (Ioo a b),
                  MemHs s (fun x => eta x * (u (t, x) + ε) ^ (θ / 2))) ∧
                (∀ t ∈ Icc a b, 0 ≤ H t) ∧
                (∀ᵐ t ∂volume.restrict (Ioo a b), H t ≤ M t) ∧
                AbsolutelyContinuousOnInterval H a b ∧
                (∀ rtime ttime : ℝ, rtime ∈ Icc a b → ttime ∈ Icc a b →
                  rtime ≤ ttime → H ttime - H rtime +
                    θ * (∫ t in rtime..ttime, Eplus t) = 0) ∧
                ∀ chi : ℝ → ℝ, ContDiff ℝ 1 chi →
                  (∀ t ∈ Icc a b, 0 ≤ chi t) → chi a = 0 → chi b = 0 →
                  (∀ t ∈ Icc a b,
                    chi t * H t ≤ ∫ τ in a..b,
                      (|deriv chi τ| + |θ| *
                        (Cdata * (1 + 2 / (1 - θ)) *
                          ((sigma - rho) / 2) ^ (-2 * s)) * chi τ) * M τ) ∧
                  (lambda * (1 - θ) / (4 * θ ^ 2)) *
                      (∫ τ in a..b, chi τ * D τ) ≤
                    (1 / |θ|) * (∫ τ in a..b, |deriv chi τ| * M τ) +
                      (Cdata * (1 + 2 / (1 - θ) + (1 - θ) / θ ^ 2) *
                        ((sigma - rho) / 2) ^ (-2 * s)) *
                          (∫ τ in a..b, chi τ * M τ) := by
  obtain ⟨Cchi, hCchi, Cdata, hCdata, hfamily⟩ :=
    publicWeak_nested_power_energy_data hd hs0 hs1 hlambda hLambda
  refine ⟨Cchi, hCchi, Cdata, hCdata, ?_⟩
  intro x₀ r hr rho sigma hrho hrs hsig
  obtain ⟨eta, hsmooth, hrange, hone, hcompact, hsupp, hlip, hPDE⟩ :=
    hfamily x₀ r hr rho sigma hrho hrs hsig
  refine ⟨eta, hsmooth, hrange, hone, hcompact, hsupp, hlip, ?_⟩
  intro a b hab K hK u hu p hp htail hu0
  obtain ⟨h, hcont, htrace, hh0, hdata⟩ :=
    hPDE a b hab K hK u hu p hp htail hu0
  refine ⟨h, hcont, htrace, hh0, ?_⟩
  intro ε θ hε hθ hθ0
  dsimp only
  let M : ℝ → ℝ := fun t =>
    ∫ x in Metric.ball x₀ sigma, (u (t, x) + ε) ^ θ
  let E : ℝ → ℝ := fun t =>
    energyForm K t (fun x => u (t, x))
      (fun x => eta x ^ 2 * (u (t, x) + ε) ^ (θ - 1))
  let D : ℝ → ℝ := fun t => (fractionalEnergy s univ univ
    (fun x => eta x * (u (t, x) + ε) ^ (θ / 2))).toReal
  let H : ℝ → ℝ := fun t => ∫ x in Metric.ball x₀ (2 * r),
    eta x ^ 2 * (((h t : Space d → ℝ) x + ε) ^ θ)
  let alpha : ℝ := lambda * (1 - θ) / (4 * θ ^ 2)
  let B : ℝ := Cdata * (1 + 2 / (1 - θ)) *
    ((sigma - rho) / 2) ^ (-2 * s)
  let C : ℝ := Cdata * (1 + 2 / (1 - θ) + (1 - θ) / θ ^ 2) *
    ((sigma - rho) / 2) ^ (-2 * s)
  obtain ⟨hMint, hEint, _hnegative, hDint, hHs, hspatial, hcoarse,
      _hHint, hHnonneg, hHM, hHac, hclosedBalance⟩ := hdata ε θ hε hθ hθ0
  refine ⟨hMint, hEint, hDint, hHs, hHnonneg, hHM, hHac, hclosedBalance, ?_⟩
  intro chi hchi hchiNonneg hchiA hchiB
  have halpha : 0 < alpha := by
    dsimp only [alpha]
    exact div_pos (mul_pos hlambda (sub_pos.mpr hθ))
      (mul_pos (by norm_num) (sq_pos_of_ne_zero hθ0))
  have hgap : 0 < (sigma - rho) / 2 := by linarith only [hrs]
  have hBtheta : 0 ≤ 1 + 2 / (1 - θ) :=
    add_nonneg zero_le_one (div_nonneg (by norm_num) (sub_pos.mpr hθ).le)
  have hqtheta : 0 ≤ (1 - θ) / θ ^ 2 :=
    div_nonneg (sub_pos.mpr hθ).le (sq_nonneg θ)
  have hB : 0 ≤ B := by
    dsimp only [B]
    exact mul_nonneg (mul_nonneg hCdata.le hBtheta)
      (Real.rpow_nonneg hgap.le _)
  have hC : 0 ≤ C := by
    dsimp only [C]
    exact mul_nonneg (mul_nonneg hCdata.le (add_nonneg hBtheta hqtheta))
      (Real.rpow_nonneg hgap.le _)
  have hEInt : IntervalIntegrable E volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).mpr hEint
  have hMInt : IntervalIntegrable M volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).mpr hMint
  -- The raw power need only be nonnegative almost everywhere. Global
  -- nonnegativity is sliced first, then restricted to the actual outer ball.
  have huNonnegSlices : ∀ᵐ t ∂volume.restrict (Ioo a b),
      ∀ᵐ x ∂volume, 0 ≤ u (t, x) := by
    simpa only [Measure.restrict_univ] using
      ae_slices_of_ae_spacetime_restrict hu0
  have hMnonneg : ∀ᵐ t ∂volume.restrict (Ioo a b), 0 ≤ M t := by
    filter_upwards [huNonnegSlices] with t ht
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_of_ae ht] with x hx
    exact Real.rpow_nonneg (add_nonneg hx hε.le) θ
  have hbalance : ∀ rt tt, a ≤ rt → rt ≤ tt → tt ≤ b →
      H tt - H rt + θ * (∫ τ in rt..tt, E τ) = 0 := by
    intro rt tt har hrt htb
    exact hclosedBalance rt tt ⟨har, hrt.trans htb⟩ ⟨har.trans hrt, htb⟩ hrt
  have hDsm : AEStronglyMeasurable D (volume.restrict (Ioo a b)) :=
    hDint.aestronglyMeasurable
  have hDnonneg : ∀ᵐ t ∂volume.restrict (Ioo a b), 0 ≤ D t :=
    Filter.Eventually.of_forall fun _ => ENNReal.toReal_nonneg
  exact weighted_power_time_bounds H E M D chi hab hθ0 halpha hB hC
    hEInt hMInt hMnonneg hHnonneg hHM hbalance hDsm hDnonneg
    hspatial hcoarse hchi hchiNonneg hchiA hchiB

end MathLeanDirichletHeatKernelBounds.Internal.Interior

end
