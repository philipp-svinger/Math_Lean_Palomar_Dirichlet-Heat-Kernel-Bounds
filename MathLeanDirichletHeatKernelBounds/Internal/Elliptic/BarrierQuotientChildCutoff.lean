/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.BarrierQuotientExcess
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.TailTimeL1Split
import MathLeanDirichletHeatKernelBounds.Internal.Interior.InitialOscillationTailBounds
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications.InteriorShiftedData

/-! Convert the homogeneous child tail to the smaller variable-coefficient cutoff. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Metric Set
open scoped ENNReal

/-- The intervening annulus from `ρ/128` to `ρ/4` is paid for by the actual
local quotient section oscillation. This leaves the child cylinder, its
quotient mean, and its time interval unchanged. -/
theorem barrier_quotient_child_excess_le_of_sections
    {d : ℕ} {s H ρ S : ℝ} (hs : 0 < s) (hH : 0 ≤ H) (hρ : 0 < ρ) (hS : 0 ≤ S)
    (Ω : Set (Space d)) (hΩ : IsOpen Ω) (t₀ : ℝ) (x₀ : Space d)
    (ψ : Space d → ℝ) (hψ : Continuous ψ) (u : SpaceTime d → ℝ) :
    let I := backwardInterval s t₀ ρ
    let B := ball x₀ ρ
    let D := Ω ∩ B
    let q (z : SpaceTime d) := u z / ψ z.2
    let m := cylinderAverage s Ω t₀ x₀ ρ q
    let ℓ := max ρ (boundaryDistance Ω x₀)
    AEStronglyMeasurable u (volume.restrict (I ×ˢ univ)) →
    IntegrableOn q (I ×ˢ D) volume →
    u =ᵐ[volume.restrict (I ×ˢ (B \ Ω))] 0 →
    (∀ x ∈ B \ Ω, ψ x = 0) →
    (∀ x ∈ D, 0 < ψ x ∧ ψ x ≤ H * ℓ ^ s) →
    (∀ᵐ t ∂volume.restrict I, (∫ x in D, |q (t, x) - m|) ≤ S) →
    barrierQuotientTailNorm s Ω t₀ x₀ ψ u ρ (ρ / 4) < ∞ →
    barrierQuotientTailNorm s Ω t₀ x₀ ψ u ρ (ρ / 128) < ∞ ∧
    barrierQuotientExcess s Ω t₀ x₀ ψ u ρ (ρ / 128) ≤
      barrierQuotientExcess s Ω t₀ x₀ ψ u ρ (ρ / 4) +
        (128 : ℝ) ^ (d : ℝ) * H * ρ ^ (2 * s) * S := by
  intro I B D q m ℓ hu hq huZero hψZero hHeight hSection hT
  let U := barrierQuotientShift s Ω t₀ x₀ ψ u ρ
  let r := ρ / 128
  let a := ρ / 4
  let T := (barrierQuotientTailNorm s Ω t₀ x₀ ψ u ρ a).toReal
  let F := r ^ (-(d : ℝ)) * (H * ℓ ^ s * S)
  let p := (d : ℝ) + 2 * s
  have hr : 0 < r := by dsimp only [r]; positivity
  have ha : 0 < a := by dsimp only [a]; positivity
  have hra : r ≤ a := by dsimp only [r, a]; linarith only [hρ]
  have haρ : a ≤ ρ := by dsimp only [a]; linarith only [hρ]
  have hℓ : 0 < ℓ := hρ.trans_le (le_max_left _ _)
  have hF : 0 ≤ F := by dsimp only [F]; positivity
  have hT₀ : 0 ≤ T := ENNReal.toReal_nonneg
  have hU : AEStronglyMeasurable U (volume.restrict (I ×ˢ univ)) :=
    hu.sub ((continuous_const.mul (hψ.comp continuous_snd)).aestronglyMeasurable)
  have hTail := (Interior.ordinaryTail_ae_le_of_tailTimeNorm_top_lt_top
    I s a x₀ U hU hT).2
  have hqProd : Integrable q ((volume.restrict I).prod (volume.restrict D)) := by
    rw [← spacetime_restrict_eq_prod]
    exact hq
  have hqSlice := hqProd.prod_right_ae
  have hZero : ∀ᵐ t ∂volume.restrict I,
      ∀ᵐ x ∂volume.restrict (B \ Ω), u (t, x) = 0 ∧ ψ x = 0 := by
    apply ae_slices_of_ae_spacetime_restrict (p := fun z => u z = 0 ∧ ψ z.2 = 0)
    have hSet : MeasurableSet (I ×ˢ (B \ Ω)) :=
      measurableSet_Ioo.prod (measurableSet_ball.diff hΩ.measurableSet)
    filter_upwards [huZero, ae_restrict_mem hSet] with z hz hz'
    exact ⟨hz, hψZero _ hz'.2⟩
  have hRatio : ENNReal.ofReal ((r / a) ^ (2 * s)) ≤ 1 := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_one (div_nonneg hr.le ha.le)
      ((div_le_one ha).mpr hra) (by positivity))
  have hBound : ∀ᵐ t ∂volume.restrict I, tail s r x₀ U t ≤ ENNReal.ofReal (T + F) := by
    filter_upwards [hTail, hqSlice, hZero, hSection] with t ht hqt hzt hst
    have hMass := shifted_ball_lintegral_le_of_quotient hΩ x₀ ρ (fun x => u (t, x)) ψ m
      (H * ℓ ^ s) hqt hHeight hzt
    have hSmallMass :
        (∫⁻ x in ball x₀ a, ENNReal.ofReal |U (t, x)|) ≤ ENNReal.ofReal (H * ℓ ^ s * S) :=
      (lintegral_mono_set (ball_subset_ball haρ)).trans
        (hMass.trans (ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_left hst (by positivity))))
    have hSplit := tail_le_radius_split_add_ball_mass s r a hs hr ha hra x₀ U t
    refine hSplit.trans ((add_le_add (mul_le_mul' hRatio ht)
      (mul_le_mul' le_rfl hSmallMass)).trans_eq ?_)
    rw [one_mul, ← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _)]
    exact (ENNReal.ofReal_add hT₀ hF).symm
  have hNorm : barrierQuotientTailNorm s Ω t₀ x₀ ψ u ρ r ≤ ENNReal.ofReal (T + F) :=
    Variational.Applications.ordinaryTailTimeNorm_top_le_of_ae s r I x₀ U hU _ hBound
  refine ⟨hNorm.trans_lt ENNReal.ofReal_lt_top, ?_⟩
  have hReal := (ENNReal.toReal_mono ENNReal.ofReal_ne_top hNorm).trans_eq
    (ENNReal.toReal_ofReal (add_nonneg hT₀ hF))
  have hScale : ℓ ^ (-s) * ρ ^ p * F = (128 : ℝ) ^ (d : ℝ) * H * ρ ^ (2 * s) * S := by
    have hCancel : ℓ ^ (-s) * ℓ ^ s = 1 := by
      rw [← Real.rpow_add hℓ, neg_add_cancel, Real.rpow_zero]
    have hRadius : ρ ^ p * ρ ^ (-(d : ℝ)) = ρ ^ (2 * s) := by
      rw [← Real.rpow_add hρ, show p + -(d : ℝ) = 2 * s by dsimp only [p]; ring]
    dsimp only [F, r]
    rw [Real.div_rpow hρ.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 128) (d : ℝ),
      div_inv_eq_mul]
    calc
      _ = (ℓ ^ (-s) * ℓ ^ s) * (ρ ^ p * ρ ^ (-(d : ℝ))) * ((128 : ℝ) ^ (d : ℝ) * H * S) := by
        ring
      _ = _ := by rw [hCancel, hRadius, one_mul]; ring
  change barrierQuotientMass s Ω t₀ x₀ ψ u ρ +
    ℓ ^ (-s) * ρ ^ p * (barrierQuotientTailNorm s Ω t₀ x₀ ψ u ρ r).toReal ≤
      barrierQuotientMass s Ω t₀ x₀ ψ u ρ + ℓ ^ (-s) * ρ ^ p * T + _
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left hReal (by positivity))).trans_eq ?_
  rw [mul_add, hScale, add_assoc]

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic

end
