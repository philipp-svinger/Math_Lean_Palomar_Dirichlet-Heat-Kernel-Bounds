/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.BoundaryDistance
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.Tails
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.QuantitativeWeightedTail
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.HolderCenteredTailRadius
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Ordinary physical tails from a local pointwise distance-to-boundary
power bound and the original weighted exterior data. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open MeasureTheory Metric Set
open scoped ENNReal

/-- An almost-everywhere boundary-distance bound controls the full nonlocal
tail at any interior scale whose depth is comparable to its radius. The
larger local neighborhood and its surrounding weighted tail are explicit. -/
theorem tail_le_of_ae_boundaryDistance_power_exists
    {d : ℕ} (hd : 0 < d) {s κ : ℝ} (hs : 0 < s) (hs₁ : s < 1)
    (hκ : 0 < κ) (hκ₂ : κ < 2 * s) (a : ℝ) (ha : 0 ≤ a) (L : ℝ)
    (hL : 0 < L) (hL₁ : L ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Ω N : Set (Space d)) (u : Space d → ℝ),
      AEMeasurable u volume → weightedTailNorm s u < ⊤ →
      ∀ A : ℝ, 0 ≤ A →
        (∀ᵐ y ∂(volume : Measure (Space d)).restrict N, |u y| ≤ A * boundaryDistance Ω y ^ κ) →
      ∀ (x : Space d), ‖x‖ ≤ 1 → ball x L ⊆ N → ∀ r : ℝ, 0 < r → r ≤ L →
        boundaryDistance Ω x ≤ a * r →
        tail s r x (fun z => u z.2) 0 < ⊤ ∧
        (tail s r x (fun z => u z.2) 0).toReal ≤
          C * (A + (weightedTailNorm s u).toReal) * r ^ κ := by
  obtain ⟨C₀, hC₀, hCentered⟩ := tail_sub_const_le_holder_centered_radius hd hs hs₁ hκ hκ₂ L hL
  obtain ⟨C₁, _, hWeight⟩ := weighted_tail_local_mass_and_tail_comparisons_exists hd hs
  have ha' : 0 < a + 1 := add_pos_of_nonneg_of_pos ha zero_lt_one
  let B := max ((a + 1) ^ κ) (C₁ * L ^ (-(d : ℝ)))
  have hB : 0 < B := (Real.rpow_pos_of_pos ha' _).trans_le (le_max_left _ _)
  refine ⟨C₀ * B, mul_pos hC₀ hB, ?_⟩
  intro Ω N u hu hTail A hA hPower x hxNorm hSub r hr hrL hDepth
  let v := (ball x r)ᶜ.indicator u
  have hv : AEStronglyMeasurable v volume :=
    (hu.indicator measurableSet_ball.compl).aestronglyMeasurable
  have hTailEq (R : ℝ) (hrR : r ≤ R) :
      tail s R x (fun z => v z.2) 0 = tail s R x (fun z => u z.2) 0 := by
    unfold tail
    congr 1
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_ball.compl] with y hy
    have hy' : y ∈ (ball x r)ᶜ := fun hy' => hy (ball_subset_ball hrR hy')
    simp only [v, indicator_of_mem hy']
  have hNear : ∀ᵐ y ∂volume.restrict (ball x L), |v y - 0| ≤ A * (a + 1) ^ κ * ‖y - x‖ ^ κ := by
    filter_upwards [ae_restrict_mem measurableSet_ball,
      ae_restrict_of_ae_restrict_of_subset hSub hPower] with y hy hPowerY
    by_cases hyr : y ∈ ball x r
    · have hcompl : y ∉ (ball x r)ᶜ := fun h => h hyr
      simp only [v, indicator_of_notMem hcompl, sub_zero, abs_zero]
      exact mul_nonneg (mul_nonneg hA (Real.rpow_nonneg ha'.le _))
        (Real.rpow_nonneg (norm_nonneg _) _)
    · have hdist : r ≤ ‖y - x‖ := le_of_not_gt (by simpa only [mem_ball, dist_eq_norm] using hyr)
      have hδ := boundaryDistance_le_add_dist Ω y x
      rw [dist_eq_norm] at hδ
      have hδa : boundaryDistance Ω y ≤ (a + 1) * ‖y - x‖ := by
        linarith only [hδ, hDepth, mul_le_mul_of_nonneg_left hdist ha]
      simp only [v, indicator_of_mem (show y ∈ (ball x r)ᶜ from hyr), sub_zero]
      calc
        _ ≤ A * boundaryDistance Ω y ^ κ := hPowerY
        _ ≤ A * ((a + 1) * ‖y - x‖) ^ κ := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (boundaryDistance_nonneg _ _) hδa hκ.le) hA
        _ = _ := by rw [Real.mul_rpow ha'.le (norm_nonneg _), mul_assoc]
  obtain ⟨hFar, hFarBound, _⟩ := (hWeight u hu hTail).2.2 x hxNorm L hL hL₁
  have hFarEq := hTailEq L hrL
  have hR_eq := hTailEq r le_rfl
  obtain ⟨_, hEstimate⟩ := hCentered x v 0 (A * (a + 1) ^ κ) r hv
    (mul_nonneg hA (Real.rpow_nonneg ha'.le _)) hr (le_min hrL (hrL.trans hL₁))
    hNear (by rwa [hFarEq])
  simp only [sub_zero, abs_zero, add_zero, hFarEq, hR_eq] at hEstimate
  have hFinite := hEstimate.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hFinite, ?_⟩
  have hNonneg : 0 ≤ C₀ * (A * (a + 1) ^ κ + (tail s L x (fun z => u z.2) 0).toReal) * r ^ κ :=
    mul_nonneg (mul_nonneg hC₀.le (add_nonneg
      (mul_nonneg hA (Real.rpow_nonneg ha'.le _)) ENNReal.toReal_nonneg))
      (Real.rpow_nonneg hr.le _)
  have hReal := (ENNReal.toReal_le_toReal hFinite.ne ENNReal.ofReal_ne_top).mpr hEstimate
  rw [ENNReal.toReal_ofReal hNonneg] at hReal
  have hSum : A * (a + 1) ^ κ + (tail s L x (fun z => u z.2) 0).toReal ≤
      B * (A + (weightedTailNorm s u).toReal) := by
    rw [mul_add]
    exact add_le_add (by rw [mul_comm A]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) hA)
      (hFarBound.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) ENNReal.toReal_nonneg))
  calc
    _ ≤ C₀ * (A * (a + 1) ^ κ + (tail s L x (fun z => u z.2) 0).toReal) * r ^ κ := hReal
    _ ≤ C₀ * (B * (A + (weightedTailNorm s u).toReal)) * r ^ κ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hSum hC₀.le) (Real.rpow_nonneg hr.le _)
    _ = _ := by ring

/-- Boundary-distance growth on `B₃⁄₄` controls the physical tail at every
center in `B₃⁄₅` whose distance to the exterior is at most `a * r`.
The coefficient is independent of the domain, center, and radius. -/
theorem tail_le_of_boundaryDistance_power_exists
    {d : ℕ} (hd : 0 < d) {s κ : ℝ} (hs : 0 < s) (hs₁ : s < 1)
    (hκ : 0 < κ) (hκ₂ : κ < 2 * s) (a : ℝ) (ha : 0 ≤ a) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Ω : Set (Space d)) (u : Space d → ℝ),
      AEMeasurable u volume → weightedTailNorm s u < ⊤ →
      ∀ A : ℝ, 0 ≤ A →
        (∀ y ∈ ball (0 : Space d) (3 / 4), |u y| ≤ A * boundaryDistance Ω y ^ κ) →
      ∀ x ∈ ball (0 : Space d) (3 / 5), ∀ r : ℝ, 0 < r → r ≤ 1 / 8 →
        boundaryDistance Ω x ≤ a * r →
        tail s r x (fun z => u z.2) 0 < ⊤ ∧
        (tail s r x (fun z => u z.2) 0).toReal ≤
          C * (A + (weightedTailNorm s u).toReal) * r ^ κ := by
  obtain ⟨C, hC, hBound⟩ := tail_le_of_ae_boundaryDistance_power_exists hd hs hs₁
    hκ hκ₂ a ha (1 / 8) (by norm_num) (by norm_num)
  refine ⟨C, hC, ?_⟩
  intro Ω u hu hTail A hA hPower x hx r hr hrL hDepth
  have hxNorm : ‖x‖ ≤ 1 := by
    have hx' : ‖x‖ < 3 / 5 := by simpa only [mem_ball, dist_zero_right] using hx
    linarith only [hx']
  have hParent : ball x (1 / 8) ⊆ ball (0 : Space d) (3 / 4) := by
    intro y hy
    simp only [mem_ball] at hx hy ⊢
    exact (dist_triangle y x 0).trans_lt (by linarith only [hx, hy])
  have hPowerAE : ∀ᵐ y ∂(volume : Measure (Space d)).restrict (ball 0 (3 / 4)),
      |u y| ≤ A * boundaryDistance Ω y ^ κ := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
    exact hPower y hy
  exact hBound Ω (ball 0 (3 / 4)) u hu hTail A hA hPowerAE x hxNorm hParent r hr hrL hDepth


end MathLeanDirichletHeatKernelBounds.Internal
