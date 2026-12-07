/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.Cylinders
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.BoundaryDistance
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.RadialIntegrals
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.MeasureBasics

/-! Physical slabs for the weak-Harnack transfer near the inward normal. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open MeasureTheory Metric Set
open scoped ENNReal

/-- A fixed fraction of the actual depth gives an interior weak-Harnack
cylinder. Its early cylinder lies in the stationary lower ball and the
child cap of radius twice the depth. Its later segment below the target
time stays within the original comparison interval. -/
theorem hopf_harnack_geometry_of_normal_depth_exists
    {d : ℕ} (hd : 0 < d) {s η : ℝ} (hs : 0 < s) (hη : 0 < η) :
    ∃ k V : ℝ, 0 < k ∧ 0 < V ∧
      ∀ (Ω : Set (Space d)), IsOpen Ω → Ωᶜ.Nonempty →
      ∀ (t₀ : ℝ) (z x : Space d), x ∈ Ω →
      ∀ {R m : ℝ}, 0 < m → m ≤ R / 4 → boundaryDistance Ω x = m → dist x z = m →
      let r := k * m
      let T := r ^ (2 * s)
      let t₁ := t₀ - T / 2
      let I := Ioo (t₁ - T) (t₁ + T)
      let B := ball x (16 * r / 7)
      let Q := Ioo (t₁ + T * (-1 / 2 - (1 / 2 : ℝ) / 2))
          (t₁ + T * (-1 / 2 + (1 / 2 : ℝ) / 2)) ×ˢ ball x (r * (1 / 2 : ℝ) / 2)
      let A := Ioo (t₁ + T * (1 / 2 - (1 / 4 : ℝ) / 2)) t₀ ×ˢ
        ball x (r * (1 / 4 : ℝ) / 2)
      I ⊆ Ioo (t₀ - R ^ (2 * s)) (t₀ + R ^ (2 * s)) ∧ B ⊆ Ω ∩ ball z R ∧
      Q ⊆ backwardInterval s t₀ (R / 2) ×ˢ ball x (η * m) ∧
      Q ⊆ centeredCylinder s Ω t₀ z (2 * m) ∧
      A ⊆ backwardInterval s t₀ R ×ˢ B ∧
      (volume : Measure (SpaceTime d)).real Q = V * m ^ ((d : ℝ) + 2 * s) := by
  let k₀ := (1 / 4 : ℝ) ^ (2 * s)⁻¹
  let k := min η (min (1 / 16 : ℝ) k₀)
  have hk₀ : 0 < k₀ := Real.rpow_pos_of_pos (by norm_num) _
  have hk : 0 < k := lt_min hη (lt_min (by norm_num) hk₀)
  have hkη : k ≤ η := min_le_left _ _
  have hk16 : k ≤ 1 / 16 := (min_le_right _ _).trans (min_le_left _ _)
  have hkPow : k ^ (2 * s) ≤ 1 / 4 := by
    have h := Real.rpow_le_rpow hk.le ((min_le_right _ _).trans (min_le_right _ _))
      (show 0 ≤ 2 * s by positivity)
    exact h.trans_eq (Real.rpow_inv_rpow (by norm_num : (0 : ℝ) ≤ 1 / 4)
      (show (2 * s) ≠ 0 by positivity))
  let W := (volume : Measure (Space d)).real (ball (0 : Space d) 1)
  let V := (k ^ (2 * s) / 2) * ((k / 4) ^ d * W)
  have hW : 0 < W := unit_ball_volume_real_pos hd
  have hV : 0 < V := by dsimp only [V]; positivity
  refine ⟨k, V, hk, hV, ?_⟩
  intro Ω hΩ hΩc t₀ z x hx R m hm hmR hDepth hDist r T t₁ I B Q A
  have hr : 0 < r := mul_pos hk hm
  have hR : 0 < R := by linarith only [hmR, hm]
  have hT : 0 < T := Real.rpow_pos_of_pos hr _
  have hTcap : T ≤ m ^ (2 * s) / 4 := by
    change (k * m) ^ (2 * s) ≤ _
    rw [Real.mul_rpow hk.le hm.le]
    exact (mul_le_mul_of_nonneg_right hkPow (Real.rpow_nonneg hm.le _)).trans_eq (by ring)
  have hTupper : m ^ (2 * s) ≤ R ^ (2 * s) :=
    Real.rpow_le_rpow hm.le (by linarith only [hmR, hR]) (by positivity)
  have hThalf : m ^ (2 * s) ≤ (R / 2) ^ (2 * s) :=
    Real.rpow_le_rpow hm.le (by linarith only [hmR, hR]) (by positivity)
  have hTchild : m ^ (2 * s) ≤ (2 * m) ^ (2 * s) :=
    Real.rpow_le_rpow hm.le (by linarith only [hm]) (by positivity)
  have hI : I ⊆ Ioo (t₀ - R ^ (2 * s)) (t₀ + R ^ (2 * s)) := by
    apply Ioo_subset_Ioo <;> dsimp only [t₁] <;> linarith only [hTcap, hTupper, hT]
  have hrCap : r ≤ m / 16 :=
    (mul_le_mul_of_nonneg_right hk16 hm.le).trans_eq (by ring)
  have hB₁ : B ⊆ Ω :=
    (ball_subset_ball (by linarith only [hrCap, hm] : 16 * r / 7 ≤ m)).trans
      (hDepth ▸ ball_boundaryDistance_subset hx hΩ hΩc)
  have hB₂ : B ⊆ ball z R := by
    intro y hy
    exact mem_ball.mpr ((dist_triangle y x z).trans_lt (by
      linarith only [mem_ball.mp hy, hDist, hrCap, hmR, hm]))
  have hQspace : ball x (r * (1 / 2 : ℝ) / 2) ⊆ ball x (η * m) :=
    ball_subset_ball (by have h := mul_le_mul_of_nonneg_right hkη hm.le
                         change r ≤ η * m at h
                         linarith only [h, hr])
  have hQinside : ball x (r * (1 / 2 : ℝ) / 2) ⊆ Ω ∩ ball z (2 * m) := by
    intro y hy
    have hY := mem_ball.mp hy
    refine ⟨hB₁ (mem_ball.mpr (by linarith only [hY, hr])), ?_⟩
    exact mem_ball.mpr ((dist_triangle y x z).trans_lt (by
      linarith only [hY, hDist, hrCap, hm]))
  have hQtime {a : ℝ} (ha : m ^ (2 * s) ≤ a) :
      Ioo (t₁ + T * (-1 / 2 - (1 / 2 : ℝ) / 2))
          (t₁ + T * (-1 / 2 + (1 / 2 : ℝ) / 2)) ⊆ Ioo (t₀ - a) t₀ := by
    apply Ioo_subset_Ioo <;> dsimp only [t₁] <;> linarith only [hTcap, hT, ha]
  have hA : A ⊆ backwardInterval s t₀ R ×ˢ B :=
    prod_mono (Ioo_subset_Ioo (by dsimp only [t₁]; linarith only [hTcap, hTupper, hT]) le_rfl)
      (ball_subset_ball (by linarith only [hr]))
  refine ⟨hI, fun y hy => ⟨hB₁ hy, hB₂ hy⟩, prod_mono (hQtime hThalf) hQspace,
    prod_mono (hQtime hTchild) hQinside, hA, ?_⟩
  let a := t₁ + T * (-1 / 2 - (1 / 2 : ℝ) / 2)
  let b := t₁ + T * (-1 / 2 + (1 / 2 : ℝ) / 2)
  let q := r * (1 / 2 : ℝ) / 2
  have hq : 0 < q := by dsimp only [q]; positivity
  have hBA : b - a = T / 2 := by dsimp only [a, b]; ring
  have hVol : (volume : Measure (SpaceTime d)).real Q =
      T / 2 * (q ^ d * W) := by
    change ((volume : Measure (SpaceTime d)) (Ioo a b ×ˢ ball x q)).toReal = _
    rw [spacetime_volume_eq_prod, Measure.prod_prod, ENNReal.toReal_mul,
      Real.volume_Ioo, hBA, ENNReal.toReal_ofReal (half_pos hT).le]
    exact congrArg (fun u : ℝ => T / 2 * u) (ball_volume_real_eq_radius_pow hd x hq)
  rw [hVol]
  have hqEq : q = (k / 4) * m := by dsimp only [q, r]; ring
  have hTExact : T = k ^ (2 * s) * m ^ (2 * s) := Real.mul_rpow hk.le hm.le
  rw [hqEq, mul_pow, hTExact, Real.rpow_add hm, Real.rpow_natCast]
  dsimp only [V]
  ring

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic

end
