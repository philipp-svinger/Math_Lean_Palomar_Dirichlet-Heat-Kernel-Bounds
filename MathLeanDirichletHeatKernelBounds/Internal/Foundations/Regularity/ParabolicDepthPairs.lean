/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.BoundaryDistance
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.WLOG

/-! From the interior depth scale and the boundary power to a joint pair estimate. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open Metric Set

/-- Pairs within a depth-scale cylinder satisfy its interior modulus.
For the remaining pairs both depths are controlled by the parabolic gap. -/
theorem parabolic_pair_bound_of_boundary_depth
    {d : ℕ} {s κ θ : ℝ} (hs : 0 < s) (hκ : 0 < κ) (hθ : 0 < θ) :
    ∃ B : ℝ, 0 < B ∧
      ∀ (H D : Set (Space d)) (a b A C : ℝ), 0 ≤ A → 0 ≤ C →
      ∀ v : SpaceTime d → ℝ,
        let S := Ioc a b ×ˢ D
        (∀ z ∈ S, |v z| ≤ A * boundaryDistance H z.2 ^ κ) →
        (∀ x ∈ D, ∀ t ∈ Ioc a b,
          let R := θ * boundaryDistance H x
          let Q := Ioc (t - (1 / 2) * R ^ (2 * s)) t ×ˢ ball x (R / 2)
          ∀ z ∈ Q ∩ S, ∀ w ∈ Q ∩ S,
            |v z - v w| ≤ C * (‖z.2 - w.2‖ ^ κ + |z.1 - w.1| ^ (κ / (2 * s)))) →
        ∀ z ∈ S, ∀ w ∈ S,
          |v z - v w| ≤ (C + A * B) * (‖z.2 - w.2‖ ^ κ + |z.1 - w.1| ^ (κ / (2 * s))) := by
  let p := 2 * s
  have hp : 0 < p := by dsimp only [p]; positivity
  let η := min (θ / 2) ((1 / 2 : ℝ) ^ p⁻¹ * θ)
  have hη : 0 < η :=
    lt_min (half_pos hθ) (mul_pos (Real.rpow_pos_of_pos (by norm_num) _) hθ)
  let B := (η⁻¹ + 1) ^ κ + (η⁻¹) ^ κ
  have hB : 0 < B := by dsimp only [B]; positivity
  refine ⟨B, hB, ?_⟩
  intro H D a b A C hA hC v S hHeight hLocal z hz w hw
  wlog hOrder : z.1 ≤ w.1 generalizing z w
  · have h := this w hw z hz (le_of_not_ge hOrder)
    simpa only [abs_sub_comm (v w), norm_sub_rev w.2 z.2, abs_sub_comm w.1 z.1] using h
  let δ := boundaryDistance H w.2
  let R := θ * δ
  let g := max ‖z.2 - w.2‖ (|z.1 - w.1| ^ p⁻¹)
  have hδ : 0 ≤ δ := boundaryDistance_nonneg H _
  have hxg : ‖z.2 - w.2‖ ≤ g := le_max_left _ _
  have htg : |z.1 - w.1| ^ p⁻¹ ≤ g := le_max_right _ _
  have hg : 0 ≤ g := (norm_nonneg _).trans hxg
  have hMod : 0 ≤ ‖z.2 - w.2‖ ^ κ + |z.1 - w.1| ^ (κ / (2 * s)) := by positivity
  by_cases hNear : g < η * δ
  · have hδpos : 0 < δ := by
      rcases eq_or_lt_of_le hδ with h | h
      · rw [← h, mul_zero] at hNear
        exact False.elim ((not_lt_of_ge hg) hNear)
      · exact h
    have hR : 0 < R := mul_pos hθ hδpos
    have hSpace : ‖z.2 - w.2‖ < R / 2 := by
      have hScale := mul_le_mul_of_nonneg_right (min_le_left (θ / 2) ((1 / 2 : ℝ) ^ p⁻¹ * θ)) hδ
      exact (hxg.trans_lt hNear).trans_le (hScale.trans_eq (by dsimp only [R]; ring))
    have hTimeSmall : |z.1 - w.1| ^ p⁻¹ < (1 / 2 : ℝ) ^ p⁻¹ * R := by
      have hScale := mul_le_mul_of_nonneg_right (min_le_right (θ / 2) ((1 / 2 : ℝ) ^ p⁻¹ * θ)) hδ
      exact (htg.trans_lt hNear).trans_le (hScale.trans_eq (mul_assoc _ _ _))
    have hTime : |z.1 - w.1| < (1 / 2) * R ^ p := by
      have h := Real.rpow_lt_rpow (Real.rpow_nonneg (abs_nonneg (z.1 - w.1)) _) hTimeSmall hp
      rwa [← Real.rpow_mul (abs_nonneg _), inv_mul_cancel₀ hp.ne', Real.rpow_one,
        Real.mul_rpow (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) _) hR.le,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 2), inv_mul_cancel₀ hp.ne', Real.rpow_one] at h
    let Q := Ioc (w.1 - (1 / 2) * R ^ p) w.1 ×ˢ ball w.2 (R / 2)
    have hzQ : z ∈ Q := by
      rw [abs_of_nonpos (sub_nonpos.mpr hOrder)] at hTime
      exact ⟨⟨by linarith only [hTime], hOrder⟩,
        mem_ball.mpr (by rwa [dist_eq_norm])⟩
    have hwQ : w ∈ Q := ⟨⟨sub_lt_self _ (by positivity), le_rfl⟩, mem_ball_self (half_pos hR)⟩
    exact (hLocal w.2 hw.2 w.1 hw.1 z ⟨hzQ, hz⟩ w ⟨hwQ, hw⟩).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (mul_nonneg hA hB.le)) hMod)
  · have hFar := le_of_not_gt hNear
    have hδw : δ ≤ η⁻¹ * g := by
      have h := mul_le_mul_of_nonneg_left hFar (inv_nonneg.mpr hη.le)
      rwa [← mul_assoc, inv_mul_cancel₀ hη.ne', one_mul] at h
    have hδz : boundaryDistance H z.2 ≤ (η⁻¹ + 1) * g := by
      have h := boundaryDistance_le_add_dist H z.2 w.2
      rw [dist_eq_norm] at h
      exact h.trans ((add_le_add hδw hxg).trans_eq (by ring))
    have hPowW : δ ^ κ ≤ (η⁻¹) ^ κ * g ^ κ := by
      rw [← Real.mul_rpow (inv_nonneg.mpr hη.le) hg]
      exact Real.rpow_le_rpow hδ hδw hκ.le
    have hPowZ : boundaryDistance H z.2 ^ κ ≤ (η⁻¹ + 1) ^ κ * g ^ κ := by
      rw [← Real.mul_rpow (by positivity) hg]
      exact Real.rpow_le_rpow (boundaryDistance_nonneg H _) hδz hκ.le
    have hGap : g ^ κ ≤ ‖z.2 - w.2‖ ^ κ + |z.1 - w.1| ^ (κ / (2 * s)) := by
      rcases le_total ‖z.2 - w.2‖ (|z.1 - w.1| ^ p⁻¹) with h | h
      · dsimp only [g]
        rw [max_eq_right h, ← Real.rpow_mul (abs_nonneg _)]
        have hEq : p⁻¹ * κ = κ / (2 * s) := by dsimp only [p]; ring
        rw [hEq]
        exact le_add_of_nonneg_left (by positivity)
      · dsimp only [g]
        rw [max_eq_left h]
        exact le_add_of_nonneg_right (by positivity)
    calc
      |v z - v w| ≤ |v z| + |v w| := abs_sub _ _
      _ ≤ A * boundaryDistance H z.2 ^ κ + A * δ ^ κ := add_le_add (hHeight z hz) (hHeight w hw)
      _ ≤ A * ((η⁻¹ + 1) ^ κ * g ^ κ) + A * ((η⁻¹) ^ κ * g ^ κ) :=
        add_le_add (mul_le_mul_of_nonneg_left hPowZ hA) (mul_le_mul_of_nonneg_left hPowW hA)
      _ = A * B * g ^ κ := by dsimp only [B]; ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left hGap (mul_nonneg hA hB.le)).trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC) hMod)

end MathLeanDirichletHeatKernelBounds.Internal
