/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.Tails
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.BoundaryDistance
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.ExteriorPowerTail
import MathLeanDirichletHeatKernelBounds.Internal.Interior.TruncatedTailBounds

/-! Ordinary and modified tails at the true depth scale of the auxiliary
harmonic profile. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open MeasureTheory Metric Set
open scoped ENNReal

/-- A restriction of the tail with shifted order lies below the full
ordinary tail at that order. -/
theorem modifiedTail_le_effective_ordinary_tail
    {d : ℕ} (s σ : ℝ) (S : Set (Space d)) (R : ℝ) (x : Space d)
    (u : SpaceTime d → ℝ) (t : ℝ) :
    modifiedTail s σ S R x u t ≤ tail (s - σ / 2) R x u t := by
  unfold modifiedTail tail
  rw [show 2 * s - σ = 2 * (s - σ / 2) by ring,
    show -(d : ℝ) - 2 * s + σ = -((d : ℝ) + 2 * (s - σ / 2)) by ring]
  apply mul_le_mul_of_nonneg_left _ bot_le
  simp_rw [Real.rpow_neg (norm_nonneg _), ← div_eq_mul_inv]
  exact lintegral_mono_set (fun _ hy => hy.2)

private theorem stationary_tail_le_height_add_holder_exists
    {d : ℕ} (hd : 0 < d) {a s : ℝ} (ha : 0 < a) (_hs : 0 < s) (hsa : s < 2 * a) :
    ∃ C : ℝ, 0 < C ∧ ∀ (u : Space d → ℝ) (x : Space d) (R M H : ℝ),
      0 < R → 0 ≤ M → 0 ≤ H →
      (∀ y, |u y| ≤ M + H * ‖y - x‖ ^ s) →
      tail a R x (fun z => u z.2) 0 ≤ ENNReal.ofReal (C * (M + H * R ^ s)) := by
  obtain ⟨Q, hQ, hTail⟩ := tail_le_of_exterior_power_exists hd (s := a) (κ := s) hsa
  let c := (d : ℝ) * (volume : Measure (Space d)).real (ball 0 1) / (2 * a)
  have hc : 0 < c := div_pos (mul_pos (Nat.cast_pos.mpr hd) (unit_ball_volume_real_pos hd))
    (by positivity)
  refine ⟨c + Q, add_pos hc hQ, ?_⟩
  intro u x R M H hR hM hH hu
  let v (y : Space d) := H * ‖y - x‖ ^ s
  have hv (y : Space d) : 0 ≤ v y := mul_nonneg hH (Real.rpow_nonneg (norm_nonneg _) _)
  have hDom : tail a R x (fun z => u z.2) 0 ≤ tail a R x (fun z => M + v z.2) 0 := by
    unfold tail
    apply mul_le_mul_of_nonneg_left _ bot_le
    apply lintegral_mono
    intro y
    change ENNReal.ofReal (|u y| / _) ≤ ENNReal.ofReal (|M + v y| / _)
    rw [abs_of_nonneg (add_nonneg hM (hv y))]
    exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (hu y)
      (Real.rpow_nonneg (norm_nonneg _) _))
  have hSum := tail_add_le a R x (u := fun _ => M) (v := fun z => v z.2) 0 measurable_const
  have hConst := Interior.ordinaryTail_constant_eq hd ha hR x M hM 0
  have hPower := hTail v x R H hR hH (fun y _ => by rw [abs_of_nonneg (hv y)])
  calc
    _ ≤ _ := hDom.trans hSum
    _ ≤ ENNReal.ofReal (c * M) + ENNReal.ofReal (Q * H * R ^ s) :=
      add_le_add hConst.le hPower
    _ ≤ _ := by
      rw [← ENNReal.ofReal_add (mul_nonneg hc.le hM) (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      have hBudget : 0 ≤ Q * M + c * (H * R ^ s) := by positivity
      nlinarith only [hBudget]

/-- A global spatial Hölder bound and a pointwise depth bound control the ordinary and modified
tails at the larger of the tail radius and boundary distance. -/
theorem auxiliary_barrier_tails_at_depth_exists
    {d : ℕ} (hd : 0 < d) {s σ : ℝ} (hs : 0 < s) (_hσ : 0 < σ) (hσs : σ < s) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (Ω D : Set (Space d)), Ω ∩ ball (0 : Space d) 1 ⊆ D →
        (∀ x ∈ ball (0 : Space d) (1 / 2), boundaryDistance Ω x = boundaryDistance D x) →
      ∀ (u : Space d → ℝ) (A H : ℝ), 0 ≤ A → 0 ≤ H →
        (∀ x ∈ D, |u x| ≤ A * boundaryDistance D x ^ s) →
        (∀ x y, |u x - u y| ≤ H * ‖x - y‖ ^ s) →
      ∀ x ∈ Ω ∩ ball (0 : Space d) (1 / 4), ∀ R : ℝ, 0 < R →
        tail s R x (fun z => u z.2) 0 +
          modifiedTail s σ (ball (0 : Space d) 1) R x (fun z => u z.2) 0 ≤
          ENNReal.ofReal (C * (A + H) * (max R (boundaryDistance Ω x)) ^ s) := by
  obtain ⟨C, hC, hOrdinary⟩ := stationary_tail_le_height_add_holder_exists hd hs hs
    (by linarith only [hs])
  let a := s - σ / 2
  have ha : 0 < a := by dsimp only [a]; linarith only [hs, hσs]
  have hsa : s < 2 * a := by dsimp only [a]; linarith only [hσs]
  obtain ⟨C', hC', hModified⟩ := stationary_tail_le_height_add_holder_exists hd ha hs hsa
  refine ⟨C + C', add_pos hC hC', ?_⟩
  intro Ω D hSub hAgree u A H hA hH hHeight hHolder x hx R hR
  let δ := boundaryDistance Ω x
  have hδ : 0 ≤ δ := boundaryDistance_nonneg _ _
  have hxHalf : x ∈ ball (0 : Space d) (1 / 2) := ball_subset_ball (by norm_num) hx.2
  have hxD : x ∈ D := hSub ⟨hx.1, ball_subset_ball (by norm_num) hx.2⟩
  have hxHeight : |u x| ≤ A * δ ^ s := by
    dsimp only [δ]
    rw [hAgree x hxHalf]
    exact hHeight x hxD
  have hPoint (y : Space d) : |u y| ≤ A * δ ^ s + H * ‖y - x‖ ^ s := by
    have h := abs_add_le (u y - u x) (u x)
    rw [sub_add_cancel] at h
    exact h.trans ((add_le_add (hHolder y x) hxHeight).trans_eq (add_comm _ _))
  let M := A * δ ^ s
  have hM : 0 ≤ M := mul_nonneg hA (Real.rpow_nonneg hδ _)
  have hBudget : M + H * R ^ s ≤ (A + H) * (max R δ) ^ s := by
    dsimp only [M]
    rw [add_mul]
    exact add_le_add
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hδ (le_max_right _ _) hs.le) hA)
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hR.le (le_max_left _ _) hs.le) hH)
  have hOne := hOrdinary u x R M H hR hM hH hPoint
  have hTwo := (modifiedTail_le_effective_ordinary_tail s σ (ball (0 : Space d) 1)
    R x (fun z => u z.2) 0).trans (hModified u x R M H hR hM hH hPoint)
  calc
    _ ≤ ENNReal.ofReal (C * (M + H * R ^ s)) + ENNReal.ofReal (C' * (M + H * R ^ s)) :=
      add_le_add hOne hTwo
    _ ≤ _ := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← add_mul]
      apply ENNReal.ofReal_le_ofReal
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hBudget (add_nonneg hC.le hC'.le)

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic
