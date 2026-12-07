/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.WeakSolutionTransport
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.KernelScaling
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.NaturalStationaryDilation

/-! Physical scaling of the homogeneous parabolic half-space equation. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open Filter MeasureTheory Metric Set
open scoped ENNReal InnerProductSpace

/-- A positive origin dilation keeps the literal kernel structure and the
actual homogeneous weak equation and exterior data on the unit cap. -/
theorem parabolic_halfspace_origin_dilation_data
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ} (hs : 0 < s)
    (K₀ : Space d → Space d → ℝ≥0∞) (hK : IsEllipticKernel s lower upper (fun _ : ℝ => K₀))
    (htrans : ∀ x y a : Space d, K₀ (x + a) (y + a) = K₀ x y)
    (ν : Space d) (R : ℝ) (hR : 0 < R) (u : SpaceTime d → ℝ)
    (hWeak : IsWeakSolution s (fun _ => K₀) (Ioo (-(R ^ (2 * s))) 0)
      ({x | 0 < inner ℝ x ν} ∩ ball (0 : Space d) R) u 0)
    (hZero : u =ᵐ[(volume : Measure (SpaceTime d)).restrict
      (Ioo (-(R ^ (2 * s))) 0 ×ˢ (ball (0 : Space d) R \ {x | 0 < inner ℝ x ν}))] 0) :
    let Kᵣ : Space d → Space d → ℝ≥0∞ := fun x y =>
      ENNReal.ofReal (R ^ ((d : ℝ) + 2 * s)) * K₀ (R • x) (R • y)
    let v : SpaceTime d → ℝ := fun z => u (R ^ (2 * s) * z.1, R • z.2)
    IsEllipticKernel s lower upper (fun _ : ℝ => Kᵣ) ∧
      (∀ x y a : Space d, Kᵣ (x + a) (y + a) = Kᵣ x y) ∧
      IsWeakSolution s (fun _ => Kᵣ) (Ioo (-1 : ℝ) 0)
        ({x | 0 < inner ℝ x ν} ∩ ball (0 : Space d) 1) v 0 ∧
      v =ᵐ[(volume : Measure (SpaceTime d)).restrict
        (Ioo (-1 : ℝ) 0 ×ˢ (ball (0 : Space d) 1 \ {x | 0 < inner ℝ x ν}))] 0 := by
  intro Kᵣ v
  let O := LinearIsometryEquiv.refl ℝ (Space d)
  let A := timeAffine 0 R s hR
  let S := spatialAffine (0 : Space d) R hR O
  let P := spacetimeAffine 0 (0 : Space d) R s hR O
  let H : Set (Space d) := {x | 0 < inner ℝ x ν}
  let I := Ioo (-(R ^ (2 * s))) 0
  let I₁ := Ioo (-1 : ℝ) 0
  have hS (x : Space d) : S x = R • x := by
    change (0 : Space d) + R • x = R • x
    exact zero_add _
  have hA (t : ℝ) : A t = R ^ (2 * s) * t := by rw [show A = timeAffine 0 R s hR from rfl,
    timeAffine_apply, zero_add]
  have hP (z : SpaceTime d) : P z = (R ^ (2 * s) * z.1, R • z.2) := by
    change (A z.1, S z.2) = _
    rw [hA, hS]
  have hTime : A ⁻¹' I = I₁ := by
    ext t
    change -(R ^ (2 * s)) < A t ∧ A t < 0 ↔ -1 < t ∧ t < 0
    rw [hA]
    have hp : 0 < R ^ (2 * s) := Real.rpow_pos_of_pos hR _
    have he : R ^ (2 * s) * t < 0 ↔ t < 0 := by
      constructor
      · intro h
        by_contra! ht
        exact (not_lt_of_ge (mul_nonneg hp.le ht)) h
      · exact mul_neg_of_pos_of_neg hp
    rw [← mul_neg_one (R ^ (2 * s)), mul_lt_mul_iff_right₀ hp, he]
  have hH : S ⁻¹' H = H := by
    ext x
    change 0 < inner ℝ (S x) ν ↔ 0 < inner ℝ x ν
    rw [hS, real_inner_smul_left]
    exact mul_pos_iff_of_pos_left hR
  have hS₀ : S (0 : Space d) = 0 := by rw [hS, smul_zero]
  have hBall : S ⁻¹' ball (0 : Space d) R = ball (0 : Space d) 1 := by
    have h := spatialAffine_preimage_ball (0 : Space d) R hR O (0 : Space d) 1
    change S ⁻¹' ball (S (0 : Space d)) (R * 1) = ball (0 : Space d) 1 at h
    simpa only [hS₀, mul_one] using h
  have hCap : S ⁻¹' (H ∩ ball (0 : Space d) R) = H ∩ ball (0 : Space d) 1 := by
    rw [preimage_inter, hH, hBall]
  have hExt : S ⁻¹' (ball (0 : Space d) R \ H) = ball (0 : Space d) 1 \ H := by
    rw [preimage_sdiff, hH, hBall]
  have hKernel : energyFormScaledKernel (fun _ : ℝ => K₀) s 0 0 R hR O = (fun _ => Kᵣ) := by
    funext t x y
    change ENNReal.ofReal (R ^ ((d : ℝ) + 2 * s)) * K₀ (S x) (S y) = Kᵣ x y
    rw [hS, hS]
  have hKᵣ : IsEllipticKernel s lower upper (fun _ : ℝ => Kᵣ) := by
    have he := IsEllipticKernel.rescale hK 0 0 R hR O
    change IsEllipticKernel s lower upper
      (energyFormScaledKernel (fun _ : ℝ => K₀) s 0 0 R hR O) at he
    rwa [hKernel] at he
  have hKTr : ∀ x y a : Space d, Kᵣ (x + a) (y + a) = Kᵣ x y := by
    intro x y a
    change ENNReal.ofReal (R ^ ((d : ℝ) + 2 * s)) * K₀ (R • (x + a)) (R • (y + a)) =
      ENNReal.ofReal (R ^ ((d : ℝ) + 2 * s)) * K₀ (R • x) (R • y)
    rw [smul_add, smul_add, htrans]
  refine ⟨hKᵣ, hKTr, ?_, ?_⟩
  · have he := IsWeakSolution.rescale hd s hs (fun _ => K₀) I (H ∩ ball 0 R)
      u (fun _ => 0) hWeak 0 0 R 1 hR zero_lt_one O
    change IsWeakSolution s (energyFormScaledKernel (fun _ => K₀) s 0 0 R hR O)
      (A ⁻¹' I) (S ⁻¹' (H ∩ ball 0 R))
      (fun z => (1 : ℝ)⁻¹ * u (P z)) (fun _ => R ^ (2 * s) / 1 * 0) at he
    rw [hKernel, hTime, hCap] at he
    change IsWeakSolution s (fun _ => Kᵣ) I₁ (H ∩ ball 0 1)
      (fun z => u (R ^ (2 * s) * z.1, R • z.2)) (fun _ => 0)
    simpa only [inv_one, one_mul, mul_zero, hP] using he
  · have hPre : P ⁻¹' (I ×ˢ (ball (0 : Space d) R \ H)) =
        I₁ ×ˢ (ball (0 : Space d) 1 \ H) := by
      change (A ⁻¹' I) ×ˢ (S ⁻¹' (ball (0 : Space d) R \ H)) = _
      rw [hTime, hExt]
    have he := spacetimeAffine_ae_pull 0 0 R s hR O _ hZero
    change ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict
      (P ⁻¹' (I ×ˢ (ball 0 R \ H))), u (P z) = 0 at he
    rw [hPre] at he
    change ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict
      (I₁ ×ˢ (ball 0 1 \ H)), v z = 0
    simpa only [hP, v] using he

end MathLeanDirichletHeatKernelBounds.Internal.Variational
