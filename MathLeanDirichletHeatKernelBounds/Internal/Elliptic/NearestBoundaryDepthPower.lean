/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.NearestBoundaryRemainder
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.BoundaryDistance
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.MeasureBasics

/-! One expansion coefficient controls both the depth cap and its surrounding annulus. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Metric Set
open scoped ENNReal

/-- At small positive depth, the same fitted boundary expansion controls
the original bounded cutoff throughout the smaller depth cylinder and
the annulus needed for the centered ordinary tail. -/
theorem nearest_boundary_cutoff_depth_power_exists
    {d : ℕ} {s ε a₀ C : ℝ} (hs : 0 < s) (hε : 0 < ε)
    (ha₀ : 0 < a₀) (hC : 0 < C) :
    ∃ κ A : ℝ, 0 < κ ∧ κ ≤ 1 / 8 ∧ 0 < A ∧
      ∀ (Ω : Set (Space d)), IsOpen Ω → Ωᶜ.Nonempty →
      ∀ (K : Kernel d) (ψ : Space d → ℝ),
      HasPhysicalBoundaryExpansionOnPatch s ε a₀ C Ω K ψ →
      ∀ (t₀ : ℝ) (x₀ : Space d), x₀ ∈ Ω ∩ ball (0 : Space d) (1 / 8) →
      ∀ R : ℝ, 0 < R → R ≤ 1 / 8 →
      ∀ (w f : SpaceTime d → ℝ) (M : ℝ), 0 ≤ M →
        let J := backwardInterval s t₀ (R / 2)
        let D := Ω ∩ ball x₀ (R / 4)
        let b := boundaryDistance Ω x₀
        let a := κ * R
        let I := backwardInterval s t₀ b
        IsWeakSolution s K J D w f →
        w =ᵐ[volume.restrict (J ×ˢ (ball x₀ (R / 2) \ Ω))] 0 →
        (∀ᵐ z ∂volume.restrict (J ×ˢ univ), |w z| ≤ M) →
        (∀ᵐ z ∂volume.restrict (J ×ˢ D), |f z| ≤ R ^ (-(2 * s)) * M) →
        b ≤ a / 4 →
        ∃ q : ℝ, |q| ≤ A * M * R ^ (-s) ∧
          (∀ᵐ z ∂volume.restrict (I ×ˢ ball x₀ b),
            |w z - q * ψ z.2| ≤ A * M * (b / R) ^ (s + ε)) ∧
          (∀ᵐ z ∂volume.restrict (I ×ˢ ((ball x₀ (b / 4))ᶜ ∩ ball x₀ (a / 2))),
            |w z - q * ψ z.2| ≤ A * M * R ^ (-(s + ε)) * ‖z.2 - x₀‖ ^ (s + ε)) := by
  let κ := min a₀ (1 / 8)
  have hκ : 0 < κ := lt_min ha₀ (by norm_num)
  have hκ₈ : κ ≤ 1 / 8 := min_le_right _ _
  let γ := s + ε
  have hγ : 0 < γ := add_pos hs hε
  let Cq := 2 * C * κ ^ (-s)
  let Cb := 2 * C * ((2 : ℝ) ^ γ + 1) * (κ⁻¹) ^ γ
  let Ca := Cb * (5 : ℝ) ^ γ
  let A := Cq + Cb + Ca
  have hCq : 0 < Cq := by dsimp only [Cq]; positivity
  have hCb : 0 < Cb := by dsimp only [Cb]; positivity
  have hCa : 0 < Ca := by dsimp only [Ca]; positivity
  have hCqA : Cq ≤ A := (le_add_of_nonneg_right hCb.le).trans (le_add_of_nonneg_right hCa.le)
  have hCbA : Cb ≤ A := (le_add_of_nonneg_left hCq.le).trans (le_add_of_nonneg_right hCa.le)
  have hCaA : Ca ≤ A := le_add_of_nonneg_left (add_nonneg hCq.le hCb.le)
  refine ⟨κ, A, hκ, hκ₈, add_pos (add_pos hCq hCb) hCa, ?_⟩
  intro Ω hΩ hΩc K ψ hExpand t₀ x₀ hx₀ R hR hR₈ w f M hM J D b a I hw hwZ hwB hfB hDepth
  have hb : 0 < b := boundaryDistance_pos hΩ hΩc hx₀.1
  have ha : 0 < a := mul_pos hκ hR
  have haR : a ≤ R / 8 := by
    change κ * R ≤ R / 8
    exact (mul_le_mul_of_nonneg_right hκ₈ hR.le).trans_eq (by ring)
  have haCap : a ≤ a₀ :=
    (mul_le_of_le_one_right hκ.le (hR₈.trans (by norm_num))).trans (min_le_left _ _)
  obtain ⟨c, hc, hcDist⟩ := exists_nearest_frontier hx₀.1 hΩc
  have hcDist' : dist x₀ c = b := hcDist.symm
  have hcPatch : c ∈ frontier Ω ∩ closedBall (0 : Space d) (3 / 16) := by
    refine ⟨hc, mem_closedBall.mpr ((dist_triangle c x₀ 0).trans ?_)⟩
    rw [dist_comm c x₀, hcDist']
    linarith only [mem_ball.mp hx₀.2, hDepth, haR, hR₈]
  have hBa : ball c a ⊆ ball x₀ (R / 4) := by
    apply ball_subset_of_center_distance
    rw [← dist_eq_norm, dist_comm c x₀, hcDist']
    linarith only [hDepth, haR, hR]
  obtain ⟨q, hq, hExp⟩ := cutoff_boundary_expansion_at_center hs hC Ω hΩ K ψ hExpand
    t₀ x₀ c hcPatch R a hR ha haCap (haR.trans (by linarith only [hR])) hBa
    w f M hM hw hwZ hwB hfB
  have hCoeff : 2 * C * M / a ^ s = Cq * M * R ^ (-s) := by
    change 2 * C * M / (κ * R) ^ s = Cq * M * R ^ (-s)
    rw [Real.mul_rpow hκ.le hR.le, Real.rpow_neg hR.le]
    dsimp only [Cq]
    rw [Real.rpow_neg hκ.le, div_eq_mul_inv, mul_inv]
    ring
  have hTime {r r' : ℝ} (hr : 0 < r) (hrr' : r ≤ r') :
      backwardInterval s t₀ r ⊆ backwardInterval s t₀ r' :=
    backwardInterval_subset
      (sub_le_sub_left (Real.rpow_le_rpow hr.le hrr' (by positivity)) _) le_rfl
  have hFit : I ×ˢ ball x₀ (a / 2) ⊆ centeredCylinder s univ t₀ c a := by
    simp only [centeredCylinder, univ_inter]
    refine prod_mono (hTime hb (by linarith only [hDepth, ha])) ?_
    apply ball_subset_of_center_distance
    rw [← dist_eq_norm, hcDist']
    linarith only [hDepth, ha]
  have hScale (r : ℝ) (hr : 0 ≤ r) : (r / a) ^ γ = (κ⁻¹) ^ γ * (r / R) ^ γ := by
    rw [← Real.mul_rpow (inv_nonneg.mpr hκ.le) (div_nonneg hr hR.le)]
    congr 1
    dsimp only [a]
    field_simp [hκ.ne', hR.ne']
  refine ⟨q, hq.trans (hCoeff.trans_le
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCqA hM) (by positivity))), ?_, ?_⟩
  · let S := I ×ˢ ball x₀ b
    have hS : S ⊆ centeredCylinder s univ t₀ c a := (prod_mono_right
      (ball_subset_ball (by linarith only [hDepth, ha] : b ≤ a / 2))).trans hFit
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hS hExp,
      ae_restrict_mem (measurableSet_Ioo.prod measurableSet_ball : MeasurableSet S)] with z hz hmem
    have hPower := boundary_expansion_weight_le hs hγ ha hb x₀ c hcDist'.le z hmem.1 hmem.2
    calc
      _ ≤ (2 * C * M) * (((2 : ℝ) ^ γ + 1) * (b / a) ^ γ) :=
        hz.trans (mul_le_mul_of_nonneg_left hPower (by positivity))
      _ = Cb * M * (b / R) ^ γ := by rw [hScale b hb.le]; dsimp only [Cb]; ring
      _ ≤ A * M * (b / R) ^ γ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCbA hM) (by positivity)
  · let S := I ×ˢ ((ball x₀ (b / 4))ᶜ ∩ ball x₀ (a / 2))
    have hS : S ⊆ centeredCylinder s univ t₀ c a :=
      (prod_mono_right inter_subset_right).trans hFit
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hS hExp,
      ae_restrict_mem (measurableSet_Ioo.prod
        (measurableSet_ball.compl.inter measurableSet_ball) : MeasurableSet S)] with z hz hmem
    let ℓ := ‖z.2 - x₀‖
    have hℓ : 0 ≤ ℓ := norm_nonneg _
    have hFar : b / 4 ≤ ℓ := by
      simpa only [Set.mem_compl_iff, mem_ball, dist_eq_norm, not_lt, ℓ] using hmem.2.1
    have hr : 0 < 5 * ℓ := by linarith only [hFar, hb]
    have hTr : z.1 ∈ backwardInterval s t₀ (5 * ℓ) :=
      hTime hb (by linarith only [hFar, hℓ]) hmem.1
    have hBr : z.2 ∈ ball x₀ (5 * ℓ) := by
      rw [mem_ball, dist_eq_norm]
      change ℓ < 5 * ℓ
      linarith only [hr]
    have hPower := boundary_expansion_weight_le hs hγ ha hr x₀ c
      (hcDist'.trans_le (by linarith only [hFar, hℓ])) z hTr hBr
    have hAnnScale : (5 * ℓ / a) ^ γ = (κ⁻¹) ^ γ * ((5 : ℝ) ^ γ * (ℓ ^ γ * R ^ (-γ))) := by
      rw [hScale _ hr.le, mul_div_assoc, Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 5)
        (div_nonneg hℓ hR.le), Real.div_rpow hℓ hR.le, Real.rpow_neg hR.le, div_eq_mul_inv]
    calc
      _ ≤ (2 * C * M) * (((2 : ℝ) ^ γ + 1) * (5 * ℓ / a) ^ γ) :=
        hz.trans (mul_le_mul_of_nonneg_left hPower (by positivity))
      _ = Ca * M * R ^ (-γ) * ℓ ^ γ := by rw [hAnnScale]; dsimp only [Ca, Cb]; ring
      _ ≤ A * M * R ^ (-γ) * ℓ ^ γ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCaA hM) (by positivity))
        (Real.rpow_nonneg hℓ _)

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic

end
