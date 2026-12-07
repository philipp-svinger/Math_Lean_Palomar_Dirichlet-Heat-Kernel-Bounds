/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.HopfUpperGraphDomain
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.CompactTangentIntersectionCharts
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.ParabolicChangeOfVariables

/-! A fixed graph domain contains the unit rescaling of each actual small cap. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.DomainClosing

open Metric Set
open scoped InnerProductSpace

private theorem mem_upper_graph_of_small_signed_height {d : ℕ} {α : ℝ}
    (hα : 0 < α) (hα₁ : α ≤ 1) (e : Space d) (he : ‖e‖ = 1)
    (x : Space d) (hx : ‖x‖ ≤ 1)
    (h : -((1 / 4 : ℝ) * ‖x‖ ^ (1 + α)) < inner ℝ x e) :
    x ∈ hopfUpperGraphDomain α e := by
  let a := inner ℝ x e
  let y := x - a • e
  change 0 < a + ‖y‖ ^ (1 + α)
  by_cases ha : 0 < a
  · exact add_pos_of_pos_of_nonneg ha (Real.rpow_nonneg (norm_nonneg _) _)
  have hA : |a| ≤ ‖x‖ / 4 := by
    rw [abs_of_nonpos (le_of_not_gt ha)]
    have hN := Real.rpow_le_self_of_le_one (norm_nonneg x) hx
      (show 1 ≤ 1 + α by linarith only [hα])
    change -((1 / 4 : ℝ) * ‖x‖ ^ (1 + α)) < a at h
    linarith only [hN, h]
  have hTriangle : ‖x‖ ≤ ‖y‖ + |a| := by
    have hTri := norm_add_le y (a • e)
    simpa only [y, sub_add_cancel, norm_smul, he, mul_one, Real.norm_eq_abs] using hTri
  have hy : (1 / 2 : ℝ) * ‖x‖ ≤ ‖y‖ := by
    linarith only [hA, hTriangle, norm_nonneg x]
  have hHalf : (1 / 4 : ℝ) ≤ (1 / 2 : ℝ) ^ (1 + α) := by
    have hR := Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num) (show 1 + α ≤ 2 by linarith only [hα₁])
    rw [Real.rpow_two] at hR
    norm_num at hR
    exact hR
  have hDepth : (1 / 4 : ℝ) * ‖x‖ ^ (1 + α) ≤ ‖y‖ ^ (1 + α) := calc
    _ ≤ (1 / 2 : ℝ) ^ (1 + α) * ‖x‖ ^ (1 + α) :=
      mul_le_mul_of_nonneg_right hHalf (Real.rpow_nonneg (norm_nonneg _) _)
    _ = ((1 / 2 : ℝ) * ‖x‖) ^ (1 + α) :=
      (Real.mul_rpow (by norm_num) (norm_nonneg x)).symm
    _ ≤ _ := Real.rpow_le_rpow (by positivity) hy (by positivity)
  change -((1 / 4 : ℝ) * ‖x‖ ^ (1 + α)) < a at h
  linarith only [h, hDepth]

/-- Every normalized actual cap is contained in the same upper graph cap
after aligning the true inward normal. The bound on R is exactly on the
chart remainder used to make this containment quantitative. -/
theorem TangentIntersectionChart.preimage_cap_subset_hopf_upper_graph
    {d : ℕ} {Ω : Set (Space d)} {z : Space d} {α A C R : ℝ}
    (chart : TangentIntersectionChart Ω z α A C)
    (hA : 0 < A) (hα : 0 < α) (hα₁ : α ≤ 1) (hR : 0 < R)
    (hRA : R ≤ A) (hSmall : C * R ^ α ≤ 1 / 4)
    (e : Space d) (O : Space d ≃ₗᵢ[ℝ] Space d) (hO : O e = chart.normal) :
    spatialAffine z R hR O ⁻¹' (Ω ∩ ball z R) ⊆ hopfUpperGraphDomain α e ∩ ball 0 1 := by
  let S := spatialAffine z R hR O
  have hS₀ : S 0 = z := by simp only [S, spatialAffine_apply, map_zero, smul_zero, add_zero]
  have hGeom : S ⁻¹' ball z R = ball (0 : Space d) 1 := by
    have h := spatialAffine_preimage_ball z R hR O (0 : Space d) 1
    change S ⁻¹' ball (S 0) (R * 1) = ball (0 : Space d) 1 at h
    simpa only [hS₀, mul_one] using h
  intro x hx
  have hxΩ : S x ∈ Ω := hx.1
  have hxBall : x ∈ ball (0 : Space d) 1 := hGeom ▸ (show x ∈ S ⁻¹' ball z R from hx.2)
  refine ⟨?_, hxBall⟩
  let a := inner ℝ x e
  by_cases ha : 0 < a
  · change 0 < a + ‖x - a • e‖ ^ (1 + α)
    exact add_pos_of_pos_of_nonneg ha (Real.rpow_nonneg (norm_nonneg _) _)
  let y := R • O x
  have hy : ‖y‖ = R * ‖x‖ := by
    simp only [y, norm_smul, O.norm_map, Real.norm_eq_abs, abs_of_pos hR]
  have hx_norm : ‖x‖ < 1 := mem_ball_zero_iff.mp hxBall
  have hyR : ‖y‖ < R := by
    rw [hy]
    simpa only [mul_one] using mul_lt_mul_of_pos_left hx_norm hR
  have hyA : y ∈ ball (0 : Space d) A := mem_ball_zero_iff.mpr (hyR.trans_le hRA)
  have hy4A : y ∈ ball (0 : Space d) (4 * A) :=
    ball_subset_ball (by linarith only [hA]) hyA
  have hY : z + y ∈ Ω := hxΩ
  have hSide := (chart.mem_iff y hy4A).mp hY
  have hRem := (abs_le.mp (chart.remainder_le y hyA)).1
  have hLower := hRem.trans_lt (sub_lt_sub_right hSide (chart.tangent y))
  rw [chart.tangent_height y] at hLower
  have hInner : inner ℝ y chart.normal = R * a := by
    rw [show y = R • O x from rfl, real_inner_smul_left, ← hO, O.inner_map_map]
  rw [hInner] at hLower
  have hNormalScale : chart.normalScale * (R * a) ≤ R * a := by
    have hNeg : 0 ≥ R * a := mul_nonpos_of_nonneg_of_nonpos hR.le (le_of_not_gt ha)
    simpa only [one_mul] using
      mul_le_mul_of_nonpos_right chart.one_le_normalScale hNeg
  have hRewrite : -(C * ‖y‖ ^ (1 + α)) = R * (-(C * R ^ α * ‖x‖ ^ (1 + α))) := by
    rw [hy, Real.mul_rpow hR.le (norm_nonneg _), Real.rpow_add hR, Real.rpow_one]
    ring
  rw [hRewrite] at hLower
  have hHeight : -(C * R ^ α * ‖x‖ ^ (1 + α)) < a :=
    lt_of_mul_lt_mul_left (hLower.trans_le hNormalScale) hR.le
  have hHeight' : -((1 / 4 : ℝ) * ‖x‖ ^ (1 + α)) < a :=
    (neg_le_neg (mul_le_mul_of_nonneg_right hSmall (Real.rpow_nonneg (norm_nonneg _) _))).trans_lt
      hHeight
  have he : ‖e‖ = 1 := by rw [← O.norm_map e, hO, chart.normal_unit]
  exact mem_upper_graph_of_small_signed_height hα hα₁ e he x hx_norm.le hHeight'

end MathLeanDirichletHeatKernelBounds.Internal.DomainClosing

end
