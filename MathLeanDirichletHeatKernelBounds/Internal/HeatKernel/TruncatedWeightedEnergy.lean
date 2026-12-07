/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Hilbert.TruncatedForms

/-! A spatial lower bound for testing a truncated energy form by a squared
multiplier times the physical section. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

open MeasureTheory
open MathLeanDirichletHeatKernelBounds.Internal
open MathLeanDirichletHeatKernelBounds.Internal.Variational

/-- The truncated energy paired with `u` and `w²u` is bounded below by the
weighted squared multiplier difference. The two product-space integrability
hypotheses are the concrete inputs used by Fubini and by the pointwise estimate. -/
theorem truncated_weighted_energy_lower_bound
    {d : ℕ} {s lower upper : ℝ} {K : Kernel d}
    (hK : IsEllipticKernel s lower upper K) (ρ t : ℝ)
    (u w : Space d → ℝ)
    (hEnergy : Integrable
      (energyIntegrand (jumpTruncatedKernel K ρ) t u
        (fun x => w x ^ 2 * u x))
      (volume : Measure (Space d × Space d)))
    (hWeight : Integrable
      (fun z : Space d × Space d =>
        u z.1 ^ 2 * (w z.1 - w z.2) ^ 2 *
          (jumpTruncatedKernel K ρ t z.1 z.2).toReal)
      (volume : Measure (Space d × Space d))) :
    energyForm (jumpTruncatedKernel K ρ) t u
        (fun x => w x ^ 2 * u x) ≥
      -(1 / 2 : ℝ) * ∫ x : Space d,
        u x ^ 2 * ∫ y : Space d,
          (w x - w y) ^ 2 * (jumpTruncatedKernel K ρ t x y).toReal := by
  let M : Space d × Space d → ℝ := fun z =>
    u z.1 ^ 2 * (w z.1 - w z.2) ^ 2 *
      (jumpTruncatedKernel K ρ t z.1 z.2).toReal
  let L : Space d × Space d → ℝ := fun z =>
    -(1 / 2 : ℝ) * (M z + M z.swap)
  have hMomentSwapEq (z : Space d × Space d) :
      M z.swap = u z.2 ^ 2 * (w z.1 - w z.2) ^ 2 *
        (jumpTruncatedKernel K ρ t z.1 z.2).toReal := by
    change u z.2 ^ 2 * (w z.2 - w z.1) ^ 2 *
        (jumpTruncatedKernel K ρ t z.2 z.1).toReal = _
    rw [jumpTruncatedKernel_symmetric hK ρ t z.2 z.1]
    ring
  have hMomentProd : Integrable M
      ((volume : Measure (Space d)).prod (volume : Measure (Space d))) := by
    rw [← space_pair_volume_eq_prod]
    exact hWeight
  have hswap := Measure.measurePreserving_swap
    (μ := (volume : Measure (Space d)))
    (ν := (volume : Measure (Space d)))
  have hMomentSwapProd : Integrable (fun z : Space d × Space d => M z.swap)
      ((volume : Measure (Space d)).prod (volume : Measure (Space d))) :=
    hswap.integrable_comp_of_integrable hMomentProd
  have hMomentSwap : Integrable (fun z : Space d × Space d => M z.swap)
      (volume : Measure (Space d × Space d)) := by
    rw [space_pair_volume_eq_prod]
    exact hMomentSwapProd
  have hSwapIntegral :
      (∫ z : Space d × Space d, M z.swap) =
        ∫ z : Space d × Space d, M z := by
    have h := hswap.integral_comp
      MeasurableEquiv.prodComm.measurableEmbedding M
    rw [← space_pair_volume_eq_prod] at h
    exact h
  have hL : Integrable L (volume : Measure (Space d × Space d)) := by
    dsimp only [L]
    exact (hWeight.add hMomentSwap).const_mul (-(1 / 2 : ℝ))
  have hpoint : ∀ z : Space d × Space d, L z ≤
      energyIntegrand (jumpTruncatedKernel K ρ) t u
        (fun x => w x ^ 2 * u x) z := by
    intro z
    let q : ℝ := (w z.1 - w z.2) ^ 2
    let k : ℝ := (jumpTruncatedKernel K ρ t z.1 z.2).toReal
    have hk : 0 ≤ k := by
      dsimp [k]
      exact ENNReal.toReal_nonneg
    have hEnergyPoint :
        energyIntegrand (jumpTruncatedKernel K ρ) t u
          (fun x => w x ^ 2 * u x) z =
          ((w z.1 * u z.1 - w z.2 * u z.2) ^ 2 -
            u z.1 * u z.2 * q) * k := by
      dsimp [energyIntegrand, q, k]
      ring
    have hYoung :
        -(u z.1 * u z.2) * q * k ≥
          -((u z.1) ^ 2 + (u z.2) ^ 2) / 2 * q * k := by
      have hqk : 0 ≤ q * k := mul_nonneg (sq_nonneg _) hk
      have hs := mul_nonneg (sq_nonneg (u z.1 - u z.2)) hqk
      nlinarith [hs]
    change -(1 / 2 : ℝ) * (M z + M z.swap) ≤ _
    rw [hMomentSwapEq z, hEnergyPoint]
    change -(1 / 2 : ℝ) *
        (u z.1 ^ 2 * q * k + u z.2 ^ 2 * q * k) ≤ _
    have hsquare :
        0 ≤ (w z.1 * u z.1 - w z.2 * u z.2) ^ 2 * k :=
      mul_nonneg (sq_nonneg _) hk
    nlinarith [hsquare, hYoung]
  have hIntegralLower :
      (∫ z : Space d × Space d, L z) ≤
        ∫ z : Space d × Space d,
          energyIntegrand (jumpTruncatedKernel K ρ) t u
            (fun x => w x ^ 2 * u x) z :=
    integral_mono hL hEnergy hpoint
  have hLowerIntegral :
      (∫ z : Space d × Space d, L z) =
        -(1 / 2 : ℝ) *
          ((∫ z : Space d × Space d, M z) +
            ∫ z : Space d × Space d, M z.swap) := by
    dsimp only [L]
    rw [integral_const_mul, integral_add hWeight hMomentSwap]
  have hLowerScaled :
      (1 / 2 : ℝ) * (∫ z : Space d × Space d, L z) =
        -(1 / 2 : ℝ) * (∫ z : Space d × Space d, M z) := by
    rw [hLowerIntegral, hSwapIntegral]
    ring
  have hMomentIterated :
      (∫ z : Space d × Space d, M z) =
        ∫ x : Space d, u x ^ 2 *
          ∫ y : Space d,
            (w x - w y) ^ 2 * (jumpTruncatedKernel K ρ t x y).toReal := by
    calc
      _ = ∫ x : Space d, ∫ y : Space d, M (x, y) :=
        integral_space_pair_eq_iterated M hWeight
      _ = _ := by
        apply integral_congr_ae
        filter_upwards [] with x
        simp only [M, mul_assoc]
        rw [integral_const_mul]
  have hForm :
      energyForm (jumpTruncatedKernel K ρ) t u
          (fun x => w x ^ 2 * u x) =
        (1 / 2 : ℝ) * ∫ z : Space d × Space d,
          energyIntegrand (jumpTruncatedKernel K ρ) t u
            (fun x => w x ^ 2 * u x) z := by
    unfold energyForm
    rw [integral_space_pair_eq_iterated _ hEnergy]
    rfl
  calc
    energyForm (jumpTruncatedKernel K ρ) t u
        (fun x => w x ^ 2 * u x) =
        (1 / 2 : ℝ) * ∫ z : Space d × Space d,
          energyIntegrand (jumpTruncatedKernel K ρ) t u
            (fun x => w x ^ 2 * u x) z := hForm
    _ ≥ (1 / 2 : ℝ) * (∫ z : Space d × Space d, L z) :=
      mul_le_mul_of_nonneg_left hIntegralLower (by norm_num)
    _ = -(1 / 2 : ℝ) * ∫ x : Space d,
          u x ^ 2 * ∫ y : Space d,
            (w x - w y) ^ 2 * (jumpTruncatedKernel K ρ t x y).toReal := by
      rw [hLowerScaled, hMomentIterated]

end MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

end
