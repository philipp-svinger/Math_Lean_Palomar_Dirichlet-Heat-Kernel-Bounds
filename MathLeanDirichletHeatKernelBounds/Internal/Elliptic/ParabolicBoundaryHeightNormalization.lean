/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.ParabolicExpansionRescale
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.Cylinders
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.ParabolicChangeOfVariables
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.WeakSolutionTransport

/-! Restrict and normalize a bounded comparison around an arbitrary boundary point. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Metric Set
open scoped ENNReal

/-- A translated backward cylinder preserves the actual weak equation, exterior
data and normalized bounds. The spatial kernel uses the same translation
invariance after the new scaling. -/
theorem parabolic_bounded_translate_rescale_on_unit
    {d : ℕ} (hd : 0 < d) {s lower upper r A τ : ℝ}
    (hs : 0 < s) (hr : 0 < r) (hr₁ : r ≤ 1) (hA : 0 < A)
    (y : Space d) (D : Set (Space d))
    (K : Space d → Space d → ℝ≥0∞)
    (hK : IsEllipticKernel s lower upper (fun _ : ℝ => K))
    (hTrans : ∀ x y a, K (x + a) (y + a) = K x y)
    (u f : SpaceTime d → ℝ) :
    let J := backwardInterval s τ r
    let U := ball y r
    let I := Ioo (-1 : ℝ) 0
    let B := ball (0 : Space d) 1
    let Dr := {x : Space d | y + r • x ∈ D}
    let Kr (x z : Space d) := ENNReal.ofReal (r ^ ((d : ℝ) + 2 * s)) * K (r • x) (r • z)
    let P := spacetimeAffine τ y r s hr (LinearIsometryEquiv.refl ℝ (Space d))
    let ur (z : SpaceTime d) := A⁻¹ * u (P z)
    let fr (z : SpaceTime d) := (r ^ (2 * s) / A) * f (P z)
    IsWeakSolution s (fun _ => K) J (D ∩ U) u f →
    u =ᵐ[volume.restrict (J ×ˢ (U \ D))] 0 →
    (∀ᵐ z ∂volume.restrict (J ×ˢ univ), |u z| ≤ A) →
    (∀ᵐ z ∂volume.restrict (J ×ˢ (D ∩ U)), |f z| ≤ A) →
    IsEllipticKernel s lower upper (fun _ => Kr) ∧
      (∀ x y a, Kr (x + a) (y + a) = Kr x y) ∧
      IsWeakSolution s (fun _ => Kr) I (Dr ∩ B) ur fr ∧
      ur =ᵐ[volume.restrict (I ×ˢ (B \ Dr))] 0 ∧
      (∀ᵐ z ∂volume.restrict (I ×ˢ univ), |ur z| ≤ 1) ∧
      (∀ᵐ z ∂volume.restrict (I ×ˢ (Dr ∩ B)), |fr z| ≤ 1) := by
  intro J U I B Dr Kr P ur fr hu hZero hBound hForce
  let O := LinearIsometryEquiv.refl ℝ (Space d)
  let T := timeAffine τ r s hr
  let X := spatialAffine y r hr O
  have hX (x : Space d) : X x = y + r • x := by
    simp only [X, O, spatialAffine_apply, LinearIsometryEquiv.coe_refl, id_eq]
  have hT : T ⁻¹' J = I := timeAffine_preimage_backwardInterval τ r s hr
  have hU : X ⁻¹' U = B := by
    have hz : X 0 = y := by rw [hX, smul_zero, add_zero]
    simpa only [X, U, B, hz, mul_one] using
      (spatialAffine_preimage_ball y r hr O 0 1)
  have hDpre : X ⁻¹' D = Dr := by
    ext x
    change X x ∈ D ↔ y + r • x ∈ D
    rw [hX]
  have hpre (E : Set (Space d)) :
      P ⁻¹' (J ×ˢ E) = I ×ˢ (X ⁻¹' E) := by
    change (T ⁻¹' J) ×ˢ (X ⁻¹' E) = _
    rw [hT]
  have hKr : energyFormScaledKernel (fun _ => K) s τ y r hr O = (fun _ => Kr) := by
    funext t x z
    change ENNReal.ofReal (r ^ ((d : ℝ) + 2 * s)) * K (X x) (X z) = Kr x z
    rw [hX, hX, add_comm y (r • x), add_comm y (r • z), hTrans]
  have hWeak := IsWeakSolution.rescale hd s hs (fun _ => K) J (D ∩ U) u f hu
    τ y r A hr hA O
  change IsWeakSolution s _ (T ⁻¹' J) (X ⁻¹' (D ∩ U)) ur fr at hWeak
  rw [hKr, hT, preimage_inter, hDpre, hU] at hWeak
  have hZero' := spacetimeAffine_ae_pull τ y r s hr O (J ×ˢ (U \ D)) hZero
  have hBound' := spacetimeAffine_ae_pull τ y r s hr O (J ×ˢ univ) hBound
  have hForce' := spacetimeAffine_ae_pull τ y r s hr O (J ×ˢ (D ∩ U)) hForce
  change ∀ᵐ z ∂volume.restrict (P ⁻¹' (J ×ˢ (U \ D))), u (P z) = 0 at hZero'
  change ∀ᵐ z ∂volume.restrict (P ⁻¹' (J ×ˢ univ)), |u (P z)| ≤ A at hBound'
  change ∀ᵐ z ∂volume.restrict (P ⁻¹' (J ×ˢ (D ∩ U))), |f (P z)| ≤ A at hForce'
  rw [hpre, preimage_sdiff, hDpre, hU] at hZero'
  rw [hpre, preimage_univ] at hBound'
  rw [hpre, preimage_inter, hDpre, hU] at hForce'
  obtain ⟨hKe, hKt⟩ := centered_scaled_density_elliptic hr K hK hTrans
  refine ⟨hKe, hKt, hWeak, ?_, ?_, ?_⟩
  · filter_upwards [hZero'] with z hz
    simp only [ur, hz, mul_zero, Pi.zero_apply]
  · filter_upwards [hBound'] with z hz
    change |A⁻¹ * u (P z)| ≤ 1
    rw [abs_mul, abs_of_pos (inv_pos.mpr hA), ← div_eq_inv_mul, div_le_iff₀ hA, one_mul]
    exact hz
  · filter_upwards [hForce'] with z hz
    have hp := Real.rpow_pos_of_pos hr (2 * s)
    change |(r ^ (2 * s) / A) * f (P z)| ≤ 1
    rw [abs_mul, abs_of_pos (div_pos hp hA), div_mul_eq_mul_div, div_le_iff₀ hA, one_mul]
    calc
      r ^ (2 * s) * |f (P z)| ≤ r ^ (2 * s) * A := mul_le_mul_of_nonneg_left hz hp.le
      _ ≤ A := mul_le_of_le_one_left hA.le (Real.rpow_le_one hr.le hr₁ (by positivity))

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic
