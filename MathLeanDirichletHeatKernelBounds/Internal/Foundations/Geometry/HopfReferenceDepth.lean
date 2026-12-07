/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.HopfReferenceDomain
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.HopfDonorGeometry
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-! Depth and actual domain inclusion for the fixed Hopf reference domain. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.DomainClosing

open Metric Set
open scoped InnerProductSpace

/-- The fixed model contains a ball of radius proportional to the height
around every normal point through height one half. -/
theorem hopf_reference_domain_normal_depth
    {d : ℕ} {α : ℝ} (hα : 0 < α) (hα₁ : α ≤ 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ ν : Space d, ‖ν‖ = 1 →
      ∀ t : ℝ, 0 < t → t ≤ 1 / 2 →
        ball (t • ν) (c * t) ⊆ hopfReferenceDomain α ν ∧
        c * t ≤ boundaryDistance (hopfReferenceDomain α ν) (t • ν) := by
  let b := (1 / 2 : ℝ) ^ α
  have hb₀ : 0 < b := Real.rpow_pos_of_pos (by norm_num) _
  have hb₁ : b < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hα
  let c := (1 - b) / 8
  have hc : 0 < c := div_pos (sub_pos.mpr hb₁) (by norm_num)
  have hc₁ : c ≤ 1 := by dsimp only [c]; linarith only [hb₀]
  have hcB : (1 + c) ^ (1 + α) * b < 1 - c := by
    have hPow : (1 + c) ^ (1 + α) ≤ (1 + c) ^ 2 := by
      rw [← Real.rpow_natCast (1 + c) 2]
      norm_num only [Nat.cast_ofNat]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith only [hc]) (by linarith only [hα₁])
    have hSquare : (1 + c) ^ 2 ≤ 1 + 3 * c := by
      nlinarith only [mul_nonneg hc.le (sub_nonneg.mpr hc₁)]
    calc
      _ ≤ (1 + 3 * c) * b := mul_le_mul_of_nonneg_right (hPow.trans hSquare) hb₀.le
      _ ≤ b + 3 * c := by nlinarith only [mul_nonneg hc.le (sub_nonneg.mpr hb₁.le)]
      _ < _ := by dsimp only [c]; linarith only [hb₁]
  refine ⟨c, hc, ?_⟩
  intro ν hν t ht htHalf
  let D := hopfReferenceDomain α ν
  have htNorm : ‖t • ν‖ = t := by
    rw [norm_smul, hν, mul_one, Real.norm_eq_abs, abs_of_pos ht]
  have hBall : ball (t • ν) (c * t) ⊆ D := by
    intro x hx
    have hDist := mem_ball.mp hx
    rw [dist_eq_norm] at hDist
    have hX : ‖x‖ ≤ (1 + c) * t := by
      calc
        _ = ‖(x - t • ν) + t • ν‖ := by rw [sub_add_cancel]
        _ ≤ ‖x - t • ν‖ + ‖t • ν‖ := norm_add_le _ _
        _ ≤ _ := by rw [htNorm]; linarith only [hDist]
    have hInn : (1 - c) * t ≤ inner ℝ x ν := by
      have h := (abs_real_inner_le_norm (x - t • ν) ν)
      rw [hν, mul_one, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
        hν, one_pow, mul_one] at h
      linarith only [(abs_le.mp (h.trans hDist.le)).1]
    have hT : t ^ α ≤ b :=
      Real.rpow_le_rpow ht.le htHalf hα.le
    have hP : ‖x‖ ^ (1 + α) < (1 - c) * t := by
      calc
        _ ≤ ((1 + c) * t) ^ (1 + α) :=
          Real.rpow_le_rpow (norm_nonneg _) hX (by positivity)
        _ = (1 + c) ^ (1 + α) * t ^ α * t := by
          rw [Real.mul_rpow (by positivity : 0 ≤ 1 + c) ht.le, Real.rpow_add ht, Real.rpow_one]
          ring
        _ ≤ (1 + c) ^ (1 + α) * b * t :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hT (Real.rpow_nonneg (by positivity) _)) ht.le
        _ < _ := mul_lt_mul_of_pos_right hcB ht
    exact hP.trans_le hInn
  refine ⟨hBall, ?_⟩
  have hD := (hopf_reference_domain_isC1Alpha hα hα₁ ν hν).2
  have hDc : Dᶜ.Nonempty := ⟨ν, fun h => (by
    simpa only [mem_ball, dist_zero_right, hν] using hD h : (1 : ℝ) < 1).false⟩
  apply (le_infDist hDc).2
  intro x hx
  by_contra! h
  have hxBall : x ∈ ball (t • ν) (c * t) := mem_ball.mpr (by rwa [dist_comm])
  exact hx (hBall hxBall)

/-- A normalized copy of the fixed model lies inside the actual domain.
The quantitative restriction involves the actual tangent-strip error, and
the normal is the same one that identifies the nearest interior segment. -/
theorem TangentIntersectionChart.hopf_reference_domain_mapsTo
    {d : ℕ} {Ω : Set (Space d)} {z : Space d} {α A C R : ℝ}
    (c : TangentIntersectionChart Ω z α A C) (hA : 0 < A)
    (hα : 0 < α) (hR : 0 < R) (hRA : R ≤ A) (hSmall : C * R ^ α ≤ 1) :
    MapsTo (fun x => z + R • x) (hopfReferenceDomain α c.normal) (Ω ∩ ball z R) := by
  intro x hx
  have hxNorm : ‖x‖ < 1 := mem_ball_zero_iff.mp
    (hopf_reference_domain_subset_unit_ball hα c.normal c.normal_unit hx)
  have hNorm : ‖R • x‖ = R * ‖x‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR]
  have hRad : ‖R • x‖ < R := by
    rw [hNorm]
    simpa only [mul_one] using mul_lt_mul_of_pos_left hxNorm hR
  have hBall : R • x ∈ ball (0 : Space d) A :=
    mem_ball_zero_iff.mpr (hRad.trans_le hRA)
  have hX : ‖x‖ ^ (1 + α) < inner ℝ x c.normal := hx
  have hInner : R * ‖x‖ ^ (1 + α) < inner ℝ (R • x) c.normal := by
    rw [real_inner_smul_left]
    exact mul_lt_mul_of_pos_left hX hR
  refine ⟨?_, ?_⟩
  · by_contra hout
    have hInp := ((c.mismatch_bounds hA).2 (R • x) hBall).2 hout
      ((mul_nonneg hR.le (Real.rpow_nonneg (norm_nonneg _) _)).trans hInner.le)
    have hBound : C * ‖R • x‖ ^ (1 + α) ≤ R * ‖x‖ ^ (1 + α) := by
      calc
        _ = (C * R ^ α) * (R * ‖x‖ ^ (1 + α)) := by
          rw [hNorm, Real.mul_rpow hR.le (norm_nonneg _), Real.rpow_add hR, Real.rpow_one]
          ring
        _ ≤ _ := by
          simpa only [one_mul] using
            mul_le_mul_of_nonneg_right hSmall
              (mul_nonneg hR.le (Real.rpow_nonneg (norm_nonneg _) _))
    exact (hInner.trans_le (hInp.trans hBound)).false
  · rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
    exact hRad

/-- An orthogonal reflection identifies the fixed reference direction with
the actual inward normal without changing Euclidean lengths. -/
theorem exists_reference_normal_isometry {d : ℕ} (e ν : Space d) (he : ‖e‖ = 1) (hν : ‖ν‖ = 1) :
    ∃ O : Space d ≃ₗᵢ[ℝ] Space d, O e = ν :=
  ⟨Submodule.reflection ((ℝ ∙ (e - ν))ᗮ), Submodule.reflection_sub (he.trans hν.symm)⟩

end MathLeanDirichletHeatKernelBounds.Internal.DomainClosing

end
