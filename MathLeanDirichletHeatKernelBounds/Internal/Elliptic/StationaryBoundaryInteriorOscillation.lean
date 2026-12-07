/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.StationaryMeanTailExcess
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.StationaryMassTailRecentering
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.BoundaryDistance

/-! The geometric combination of boundary mass decay and interior
mean-centered decay. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Metric Set
open scoped ENNReal

/-- Boundary mass and interior mean-tail decay give the local L¹ Campanato
bound at every ambient center for the same zero-exterior function. -/
theorem stationary_global_oscillation_of_boundary_and_interior_exists
    {d : ℕ} (hd : 0 < d) {s p Rb Ri I : ℝ}
    (hs : 0 < s) (_hp : 0 < p) (hRb : 0 < Rb) (hRi : 0 < Ri) (hI : 0 < I)
    (D : Set (Space d)) (hD : IsOpen D) (hne : Dᶜ.Nonempty) :
    ∃ r₀ C : ℝ, 0 < r₀ ∧ r₀ ≤ 1 / 4 ∧ 0 < C ∧
      ∀ u : Space d → ℝ, AEMeasurable u volume → weightedTailNorm s u < ∞ →
        u =ᵐ[volume.restrict Dᶜ] 0 →
      ∀ B : ℝ, 0 ≤ B →
        (∀ x r, 0 < r → stationaryMassTail s u x r ≤ B) →
        (∀ z ∈ frontier D, ∀ R, 0 < R → R ≤ Rb → stationaryMassTail s u z R ≤ B * R ^ p) →
        (∀ x R, 0 < R → R ≤ Ri → ball x R ⊆ D → ∀ r, 0 < r → r ≤ R →
          stationaryMeanTail s u x r ≤ I * (stationaryMeanTail s u x R / R ^ p + B) * r ^ p) →
        ∀ x r, 0 < r → r ≤ r₀ →
          (∫ y in ball x r, |u y - (⨍ z in ball x r, u z)|) ≤ C * B * r ^ p := by
  obtain ⟨S, hS, hMean⟩ := stationary_mean_tail_le_shift_exists hd hs
  obtain ⟨P, hP, hRecenter⟩ := stationary_mass_tail_recenter_le_exists hd hs
  let r₀ := min Ri (min (Rb / 4) (1 / 4))
  have hr₀ : 0 < r₀ := lt_min hRi (lt_min (div_pos hRb (by norm_num)) (by norm_num))
  have hr₀i : r₀ ≤ Ri := min_le_left _ _
  have hr₀b : r₀ ≤ Rb / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hr₀₁ : r₀ ≤ 1 / 4 := (min_le_right _ _).trans (min_le_right _ _)
  let A := S * P * (4 : ℝ) ^ p
  let G := A + S / r₀ ^ p
  let C := A + I * (G + 1)
  have hA : 0 < A := by dsimp only [A]; positivity
  have hG : 0 < G := by dsimp only [G]; positivity
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨r₀, C, hr₀, hr₀₁, hC, ?_⟩
  intro u hu hW huZero B hB hGlobal hBoundary hInterior
  have hMean0 (x : Space d) (r : ℝ) (hr : 0 < r) :
      stationaryMeanTail s u x r ≤ S * stationaryMassTail s u x r := by
    simpa only [sub_zero] using hMean u hu hW 0 x r hr
  have hNear (z : Space d) (hz : z ∈ frontier D) (x : Space d) (r : ℝ)
      (hr : 0 < r) (hr₀' : r ≤ r₀) (hx : ‖x - z‖ ≤ 2 * r) :
      stationaryMeanTail s u x r ≤ A * B * r ^ p := by
    have h4 : 4 * r ≤ Rb := by
      have h := hr₀'.trans hr₀b
      linarith only [h]
    have h8 : r ≤ (4 * r) / 2 := by linarith only [hr]
    have hx' : ‖x - z‖ ≤ (4 * r) / 2 := by linarith only [hx]
    calc
      _ ≤ S * stationaryMassTail s u x r := hMean0 x r hr
      _ ≤ S * (P * stationaryMassTail s u z (4 * r)) :=
        mul_le_mul_of_nonneg_left (hRecenter u hu hW z x r (4 * r) hr h8 hx') hS.le
      _ ≤ S * (P * (B * (4 * r) ^ p)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (hBoundary z hz (4 * r) (by positivity) h4) hP.le) hS.le
      _ = _ := by
        rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) hr.le]
        dsimp only [A]
        ring
  have hRemainder (x : Space d) (r : ℝ) (hr : 0 < r) :
      (∫ y in ball x r, |u y - (⨍ z in ball x r, u z)|) ≤ stationaryMeanTail s u x r :=
    le_add_of_nonneg_right (mul_nonneg (pow_nonneg hr.le _) ENNReal.toReal_nonneg)
  have hA₀ : A ≤ C := le_add_of_nonneg_right (by positivity)
  have hG₀ : I * (G + 1) ≤ C := le_add_of_nonneg_left hA.le
  intro x r hr hrSmall
  by_cases hx : x ∈ D
  · let δ := boundaryDistance D x
    have hδ : 0 < δ := boundaryDistance_pos hD hne hx
    obtain ⟨z, hz, hDist⟩ := exists_nearest_frontier hx hne
    have hNorm : ‖x - z‖ = δ := by simpa only [dist_eq_norm] using hDist.symm
    let R := min r₀ (δ / 2)
    have hR : 0 < R := lt_min hr₀ (div_pos hδ (by norm_num))
    have hRr₀ : R ≤ r₀ := min_le_left _ _
    have hRδ : R ≤ δ / 2 := min_le_right _ _
    have hBall : ball x R ⊆ D := (ball_subset_ball (hRδ.trans (half_le_self hδ.le))).trans
      (ball_boundaryDistance_subset hx hD hne)
    by_cases hrR : r ≤ R
    · have hBase : stationaryMeanTail s u x R ≤ G * B * R ^ p := by
        by_cases hHit : δ / 2 ≤ r₀
        · have hReq : R = δ / 2 := min_eq_right hHit
          have hNearx : ‖x - z‖ ≤ 2 * R := by
            rw [hNorm, hReq]
            linarith
          exact (hNear z hz x R hR hRr₀ hNearx).trans
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hB)
              (Real.rpow_nonneg hR.le _))
        · have hReq : R = r₀ := min_eq_left (le_of_not_ge hHit)
          calc
            _ ≤ S * B := (hMean0 x R hR).trans
              (mul_le_mul_of_nonneg_left (hGlobal x R hR) hS.le)
            _ = (S / r₀ ^ p) * B * R ^ p := by
              rw [hReq]
              calc
                _ = (S / r₀ ^ p * r₀ ^ p) * B := by
                  rw [div_mul_cancel₀ _ (Real.rpow_pos_of_pos hr₀ _).ne']
                _ = _ := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hA.le) hB)
              (Real.rpow_nonneg hR.le _)
      have hRpow := Real.rpow_pos_of_pos hR p
      have hRate := hInterior x R hR (hRr₀.trans hr₀i) hBall r hr hrR
      have hStart : stationaryMeanTail s u x R / R ^ p ≤ G * B := (div_le_iff₀ hRpow).2 hBase
      refine (hRemainder x r hr).trans (hRate.trans ?_)
      calc
        _ ≤ I * (G * B + B) * r ^ p :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add hStart le_rfl) hI.le)
            (Real.rpow_nonneg hr.le _)
        _ = I * (G + 1) * B * r ^ p := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hG₀ hB)
          (Real.rpow_nonneg hr.le _)
    · have hHit : δ / 2 ≤ r₀ := by
        by_contra! hContra
        exact hrR (by rwa [show R = r₀ from min_eq_left hContra.le])
      have hReq : R = δ / 2 := min_eq_right hHit
      have hx' : ‖x - z‖ ≤ 2 * r := by
        rw [hNorm]
        have h' := lt_of_not_ge hrR
        rw [hReq] at h'
        linarith only [h']
      exact (hRemainder x r hr).trans ((hNear z hz x r hr hrSmall hx').trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hA₀ hB) (Real.rpow_nonneg hr.le _)))
  · by_cases hHit : (D ∩ ball x r).Nonempty
    · obtain ⟨y, hy, hyBall⟩ := hHit
      obtain ⟨z, hz, hDist⟩ := exists_nearest_frontier hy hne
      have hδ := boundaryDistance_le_add_dist D y x
      rw [boundaryDistance_zero_of_compl hx, zero_add, hDist] at hδ
      have hxy : dist y x < r := mem_ball.mp hyBall
      have hxz := dist_triangle x y z
      rw [dist_comm x y, dist_eq_norm x z] at hxz
      have hx' : ‖x - z‖ ≤ 2 * r := by linarith only [hδ, hxy, hxz]
      exact (hRemainder x r hr).trans ((hNear z hz x r hr hrSmall hx').trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hA₀ hB) (Real.rpow_nonneg hr.le _)))
    · have hBall : ball x r ⊆ Dᶜ := fun y hy hyD => hHit ⟨y, hyD, hy⟩
      have hZero : u =ᵐ[volume.restrict (ball x r)] 0 :=
        ae_restrict_of_ae_restrict_of_subset hBall huZero
      have hAvg : (⨍ y in ball x r, u y) = 0 := by
        simpa only [Pi.zero_apply, average_zero] using average_congr hZero
      rw [hAvg]
      have hInt : (∫ y in ball x r, |u y - 0|) = 0 := by
        calc
          _ = ∫ _ in ball x r, (0 : ℝ) := by
            apply integral_congr_ae
            filter_upwards [hZero] with y hy
            rw [show u y = 0 from hy, sub_zero, abs_zero]
          _ = _ := by simp
      rw [hInt]
      positivity

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic
