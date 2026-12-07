/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.BoundaryDistance

/-! Fitting the Harnack window and the near-diagonal donor to the interior depth. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

open Metric Set

/-- A data-only radius ratio fits the Harnack cylinder and makes the entire
donor ball near-diagonal over the reversed-time past window. -/
theorem off_diagonal_donor_radius_exists {d : ℕ} (hd : 0 < d) {s a κNear κFar : ℝ}
    (hs : 0 < s) (ha : 0 < a) (hκNear : 0 < κNear) (hκFar : 0 < κFar) :
    ∃ η : ℝ, 0 < η ∧
      ∀ (Ω : Set (Space d)), IsOpen Ω → Bornology.IsBounded Ω →
      ∀ (b : ℝ), 0 < b → ∀ x y : Space d, x ∈ Ω → y ∈ Ω →
        let L := b ^ (1 / (2 * s))
        let R := η * L
        let p := R ^ (2 * s)
        let J := Ioo (b - (19 / 16) * p) (b - (13 / 16) * p)
        a * L ≤ boundaryDistance Ω x → a * L ≤ boundaryDistance Ω y →
        κFar * L ≤ dist x y →
        2 * R ≤ dist x y ∧ (3 / 2) * p < b ∧ ball y (16 * R / 7) ⊆ Ω ∧
        ball x R ⊆ Ω ∧
        ∀ t ∈ J, t ∈ Ioo (b / 2) b ∧
          ∀ z ∈ ball x R, (a / 2) * t ^ (1 / (2 * s)) ≤ boundaryDistance Ω x ∧
            (a / 2) * t ^ (1 / (2 * s)) ≤ boundaryDistance Ω z ∧
            dist x z ≤ κNear * t ^ (1 / (2 * s)) := by
  let e := 1 / (2 * s)
  let c := (1 / 2 : ℝ) ^ e
  let q := (1 / 4 : ℝ) ^ e
  let η := min (a / 4) (min (κFar / 2) (min (κNear * c) q))
  have h2s : 0 < 2 * s := by positivity
  have he : 0 < e := one_div_pos.mpr h2s
  have he2s : e * (2 * s) = 1 := one_div_mul_cancel h2s.ne'
  have hc : 0 < c := Real.rpow_pos_of_pos (by norm_num) _
  have hq : 0 < q := Real.rpow_pos_of_pos (by norm_num) _
  have hη : 0 < η :=
    lt_min (by positivity) (lt_min (by positivity) (lt_min (mul_pos hκNear hc) hq))
  have hηa : η ≤ a / 4 := min_le_left _ _
  have hηFar : η ≤ κFar / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hηNear : η ≤ κNear * c :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hηq : η ≤ q :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨η, hη, ?_⟩
  intro Ω hΩ hBounded b hb x y hx hy L R p J hxDepth hyDepth hFar
  have hL : 0 < L := Real.rpow_pos_of_pos hb _
  have hR : 0 < R := mul_pos hη hL
  have hp : 0 < p := Real.rpow_pos_of_pos hR _
  have hRa : R ≤ (a / 4) * L := mul_le_mul_of_nonneg_right hηa hL.le
  have hRfar : R ≤ (κFar / 2) * L := mul_le_mul_of_nonneg_right hηFar hL.le
  have hRnear : R ≤ κNear * c * L := mul_le_mul_of_nonneg_right hηNear hL.le
  have hLtime : L ^ (2 * s) = b := by
    change (b ^ e) ^ (2 * s) = b
    rw [← Real.rpow_mul hb.le, he2s, Real.rpow_one]
  have hqtime : q ^ (2 * s) = 1 / 4 := by
    change ((1 / 4 : ℝ) ^ e) ^ (2 * s) = 1 / 4
    rw [← Real.rpow_mul (by norm_num), he2s, Real.rpow_one]
  have hpUpper : p ≤ b / 4 := by
    change (η * L) ^ (2 * s) ≤ b / 4
    rw [Real.mul_rpow hη.le hL.le, hLtime, show b / 4 = (1 / 4) * b by ring, ← hqtime]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hη.le hηq h2s.le) hb.le
  have hSep : 2 * R ≤ dist x y := by linarith only [hRfar, hFar]
  have hRoom : (3 / 2) * p < b := by linarith only [hb, hpUpper]
  have hComplement := boundedDomain_compl_nonempty hd hBounded
  have hYBall : ball y (16 * R / 7) ⊆ Ω :=
    (ball_subset_ball (by linarith only [hRa, hyDepth, mul_pos ha hL])).trans
      (ball_boundaryDistance_subset hy hΩ hComplement)
  have hXBall : ball x R ⊆ Ω :=
    (ball_subset_ball (by linarith only [hRa, hxDepth, mul_pos ha hL])).trans
      (ball_boundaryDistance_subset hx hΩ hComplement)
  refine ⟨hSep, hRoom, hYBall, hXBall, ?_⟩
  intro t ht
  have ht' : t ∈ Ioo (b / 2) b :=
    ⟨by linarith only [ht.1, hb, hpUpper], by linarith only [ht.2, hp]⟩
  have ht0 : 0 < t := (by positivity : 0 < b / 2).trans ht'.1
  have hTupper : t ^ e ≤ L := Real.rpow_le_rpow ht0.le ht'.2.le he.le
  have hTlower : c * L ≤ t ^ e := by
    have h := Real.rpow_le_rpow (by positivity : 0 ≤ b / 2) ht'.1.le he.le
    rw [show b / 2 = (1 / 2 : ℝ) * b by ring, Real.mul_rpow (by norm_num) hb.le] at h
    exact h
  refine ⟨ht', ?_⟩
  intro z hz
  have hxz : dist x z < R := by simpa only [mem_ball, dist_comm] using hz
  have hD := boundaryDistance_le_add_dist Ω x z
  have hDistz : (a / 2) * L ≤ boundaryDistance Ω z := by
    linarith only [hD, hxDepth, hxz, hRa, mul_pos ha hL]
  have hLowerScale : (a / 2) * t ^ e ≤ (a / 2) * L :=
    mul_le_mul_of_nonneg_left hTupper (by positivity)
  exact ⟨hLowerScale.trans (by linarith only [hxDepth, mul_pos ha hL]),
    hLowerScale.trans hDistz,
    hxz.le.trans (hRnear.trans (by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hTlower hκNear.le))⟩

end MathLeanDirichletHeatKernelBounds.Internal.HeatKernel
