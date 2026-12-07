/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.WeakSolutionTransport
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.KernelScaling
import MathLeanDirichletHeatKernelBounds.Internal.Interior.ActualLpInterpolation

/-! Exact normalized weak data and coordinate geometry for the physical
boundary expansion. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

/-- Apply the kernel scaling in coordinates centered at the original spatial
point, preserving stationarity and simultaneous translation invariance. -/
theorem stationary_affine_kernel_data
    {d : ℕ} {s lower upper : ℝ} (K : Space d → Space d → ℝ≥0∞)
    (hK : IsEllipticKernel s lower upper (fun _ : ℝ => K))
    (hTrans : ∀ x y a, K (x + a) (y + a) = K x y)
    (x₀ : Space d) (R : ℝ) (hR : 0 < R) (O : Space d ≃ₗᵢ[ℝ] Space d) :
    let A := spatialAffine x₀ R hR O
    let K₁ := fun x y => ENNReal.ofReal (R ^ ((d : ℝ) + 2 * s)) * K (A x) (A y)
    IsEllipticKernel s lower upper (fun _ : ℝ => K₁) ∧
      ∀ x y a, K₁ (x + a) (y + a) = K₁ x y := by
  intro A K₁
  refine ⟨IsEllipticKernel.rescale hK 0 x₀ R hR O, ?_⟩
  intro x y a
  have hAdd (z : Space d) : A (z + a) = A z + R • O a := by
    simp only [A, spatialAffine_apply, map_add, smul_add, add_assoc]
  change ENNReal.ofReal _ * K (A (x + a)) (A (y + a)) =
    ENNReal.ofReal _ * K (A x) (A y)
  rw [hAdd x, hAdd y, hTrans]

private theorem eLpNorm_infty_bound_and_finite
    {X : Type*} [MeasurableSpace X] {μ : Measure X} {u : X → ℝ} {M : ℝ}
    (hu : AEStronglyMeasurable u μ) (hM : 0 ≤ M) (hB : ∀ᵐ z ∂μ, |u z| ≤ M) :
    eLpNorm u ∞ μ < ∞ ∧ (eLpNorm u ∞ μ).toReal ≤ M := by
  have h := eLpNormEssSup_le_of_ae_bound
    (show ∀ᵐ z ∂μ, ‖u z‖ ≤ M by simpa only [Real.norm_eq_abs] using hB)
  rw [eLpNorm_exponent_top hu]
  have hlt := h.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hlt, ?_⟩
  simpa only [ENNReal.toReal_ofReal hM] using
    (ENNReal.toReal_le_toReal hlt.ne ENNReal.ofReal_ne_top).2 h

/-- Normalize the same physical weak solution and its exterior zero condition,
with the exact factor on the forcing and no enlargement of either bounded
datum. -/
theorem parabolic_boundary_expansion_affine_data
    {d : ℕ} (hd : 0 < d) {s : ℝ} (hs : 0 < s) (Ω : Set (Space d))
    (K : Space d → Space d → ℝ≥0∞) (t₀ : ℝ) (x₀ : Space d) (R : ℝ) (hR : 0 < R)
    (O : Space d ≃ₗᵢ[ℝ] Space d) (u f : SpaceTime d → ℝ) :
    let I := backwardInterval s t₀ R
    let B := ball x₀ R
    let Q := I ×ˢ (Ω ∩ B)
    let μu : Measure (SpaceTime d) := volume.restrict (I ×ˢ univ)
    let μf : Measure (SpaceTime d) := volume.restrict Q
    IsWeakSolution s (fun _ => K) I (Ω ∩ B) u f →
    u =ᵐ[volume.restrict (I ×ˢ (B \ Ω))] 0 →
    eLpNorm u ∞ μu < ∞ → eLpNorm f ∞ μf < ∞ →
    let A := spatialAffine x₀ R hR O
    let P := spacetimeAffine t₀ x₀ R s hR O
    let Ω₁ := A ⁻¹' Ω
    let K₁ := fun x y => ENNReal.ofReal (R ^ ((d : ℝ) + 2 * s)) * K (A x) (A y)
    let I₁ := Ioo (-1 : ℝ) 0
    let B₁ := ball (0 : Space d) 1
    let μv : Measure (SpaceTime d) := volume.restrict (I₁ ×ˢ univ)
    let μh : Measure (SpaceTime d) := volume.restrict (I₁ ×ˢ (Ω₁ ∩ B₁))
    let v := fun z => u (P z)
    let h := fun z => R ^ (2 * s) * f (P z)
    IsWeakSolution s (fun _ => K₁) I₁ (Ω₁ ∩ B₁) v h ∧
      v =ᵐ[volume.restrict (I₁ ×ˢ (B₁ \ Ω₁))] 0 ∧
      eLpNorm v ∞ μv < ∞ ∧ eLpNorm h ∞ μh < ∞ ∧
      (eLpNorm v ∞ μv).toReal ≤ (eLpNorm u ∞ μu).toReal ∧
      (eLpNorm h ∞ μh).toReal ≤ R ^ (2 * s) * (eLpNorm f ∞ μf).toReal := by
  intro I B Q μu μf hu huZero huFin hfFin A P Ω₁ K₁ I₁ B₁ μv μh v h
  have hI : timeAffine t₀ R s hR ⁻¹' I = I₁ :=
    timeAffine_preimage_backwardInterval t₀ R s hR
  have hB : A ⁻¹' B = B₁ := by
    simpa only [spatialAffine_apply, map_zero, smul_zero, add_zero, mul_one] using
      (spatialAffine_preimage_ball x₀ R hR O (0 : Space d) 1)
  have hΩB : A ⁻¹' (Ω ∩ B) = Ω₁ ∩ B₁ := by rw [preimage_inter, hB]
  have hExt : A ⁻¹' (B \ Ω) = B₁ \ Ω₁ := by rw [preimage_sdiff, hB]
  have hFull : P ⁻¹' (I ×ˢ (univ : Set (Space d))) = I₁ ×ˢ univ := by
    change (timeAffine t₀ R s hR ⁻¹' I) ×ˢ (A ⁻¹' univ) = _
    rw [hI, preimage_univ]
  have hLocal : P ⁻¹' Q = I₁ ×ˢ (Ω₁ ∩ B₁) := by
    change (timeAffine t₀ R s hR ⁻¹' I) ×ˢ (A ⁻¹' (Ω ∩ B)) = _
    rw [hI, hΩB]
  have hExtQ : P ⁻¹' (I ×ˢ (B \ Ω)) = I₁ ×ˢ (B₁ \ Ω₁) := by
    change (timeAffine t₀ R s hR ⁻¹' I) ×ˢ (A ⁻¹' (B \ Ω)) = _
    rw [hI, hExt]
  have hvEq := IsWeakSolution.rescale hd s hs (fun _ => K) I (Ω ∩ B) u f hu
    t₀ x₀ R 1 hR one_pos O
  change IsWeakSolution s (fun _ => K₁) (timeAffine t₀ R s hR ⁻¹' I)
    (A ⁻¹' (Ω ∩ B)) (fun z => (1 : ℝ)⁻¹ * u (P z))
    (fun z => (R ^ (2 * s) / 1) * f (P z)) at hvEq
  rw [hI, hΩB] at hvEq
  have hvWeak : IsWeakSolution s (fun _ => K₁) I₁ (Ω₁ ∩ B₁) v h := by
    simpa only [v, h, inv_one, one_mul, div_one] using hvEq
  have hvZero : v =ᵐ[volume.restrict (I₁ ×ˢ (B₁ \ Ω₁))] 0 := by
    have he := spacetimeAffine_ae_pull t₀ x₀ R s hR O (I ×ˢ (B \ Ω)) huZero
    rwa [show spacetimeAffine t₀ x₀ R s hR O = P from rfl, hExtQ] at he
  have huBound := Interior.ae_abs_le_eLpNorm_top_toReal μu u huFin
  have hfBound := Interior.ae_abs_le_eLpNorm_top_toReal μf f hfFin
  have hVBound : ∀ᵐ z ∂μv, |v z| ≤ (eLpNorm u ∞ μu).toReal := by
    have he := spacetimeAffine_ae_pull t₀ x₀ R s hR O (I ×ˢ univ) huBound
    rwa [show spacetimeAffine t₀ x₀ R s hR O = P from rfl, hFull] at he
  have hHBound : ∀ᵐ z ∂μh, |h z| ≤ R ^ (2 * s) * (eLpNorm f ∞ μf).toReal := by
    have he := spacetimeAffine_ae_pull t₀ x₀ R s hR O Q hfBound
    rw [show spacetimeAffine t₀ x₀ R s hR O = P from rfl, hLocal] at he
    filter_upwards [he] with z hz
    change |R ^ (2 * s) * f (P z)| ≤ _
    rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hR.le _)]
    exact mul_le_mul_of_nonneg_left hz (Real.rpow_nonneg hR.le _)
  obtain ⟨hvFin, hvBound⟩ :=
    eLpNorm_infty_bound_and_finite hvWeak.2.2.2.1 ENNReal.toReal_nonneg hVBound
  obtain ⟨hhFin, hhBound⟩ :=
    eLpNorm_infty_bound_and_finite hvWeak.2.2.2.2.1 (by positivity) hHBound
  exact ⟨hvWeak, hvZero, hvFin, hhFin, hvBound, hhBound⟩

/-- The affine image of a normalized closed-top cap keeps both the exact
physical radius and the terminal face. -/
theorem spacetimeAffine_image_closed_top_cap
    {d : ℕ} {s : ℝ} (t₀ : ℝ) (x₀ : Space d) (R : ℝ) (hR : 0 < R)
    (O : Space d ≃ₗᵢ[ℝ] Space d) (r : ℝ) (hr : 0 ≤ r) :
    spacetimeAffine t₀ x₀ R s hR O ''
      (Ioc (-(r ^ (2 * s))) 0 ×ˢ ball (0 : Space d) r) =
      Ioc (t₀ - (R * r) ^ (2 * s)) t₀ ×ˢ ball x₀ (R * r) := by
  have hprod : spacetimeAffine t₀ x₀ R s hR O ''
      (Ioc (-(r ^ (2 * s))) 0 ×ˢ ball (0 : Space d) r) =
      (timeAffine t₀ R s hR '' Ioc (-(r ^ (2 * s))) 0) ×ˢ
        (spatialAffine x₀ R hR O '' ball 0 r) := Set.prod_image_image_eq.symm
  rw [hprod, timeAffine_image_Ioc, spatialAffine_image_ball]
  simp only [timeAffine_apply, spatialAffine_apply, map_zero, smul_zero, add_zero, mul_zero,
    Real.mul_rpow hR.le hr, mul_neg, sub_eq_add_neg]

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic
