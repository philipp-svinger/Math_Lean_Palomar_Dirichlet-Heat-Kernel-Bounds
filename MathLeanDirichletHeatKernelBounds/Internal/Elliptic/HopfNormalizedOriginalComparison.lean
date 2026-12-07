/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.HopfVariableComparison
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.HopfDefectAffine

/-! Affine transport of the actual original solution into a normalized Hopf cap. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Metric Set
open scoped ENNReal

/-- Normalize the original weak solution on a boundary cap, then compare it
with any normalized variable-kernel indicator barrier. The closed slab fit
supplies the representative on the comparison closure; the donor fit keeps
its physical time inside the original weak-solution interval. -/
theorem hopf_normalized_original_comparison
    {d : ℕ} {s lower upper : ℝ}
    (hd : 0 < d) (hs : 0 < s) (hs₁ : s < 1)
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (J : Set ℝ) (Ω : Set (Space d)) (hΩ : IsOpen Ω)
    (K : Kernel d) (hK : IsEllipticKernel s lower upper K)
    (T : ℝ) (y : Space d) (b : ℝ) (hb : 0 < b)
    (O : Space d ≃ₗᵢ[ℝ] Space d)
    (z' y' : Space d) (R τ : ℝ) (hR : 0 < R)
    (_hτ : τ ∈ Ioo (-1 : ℝ) 0)
    (u f U φ : SpaceTime d → ℝ) {c : ℝ} (hc : 0 ≤ c)
    (H : ℝ → Lp ℝ 2 (volume.restrict
      ((spatialAffine y b hb O ⁻¹' Ω) ∩ ball z' R)))
    (_hfront : z' ∈ frontier (spatialAffine y b hb O ⁻¹' Ω))
    (hu : IsWeakSolution s K J (Ω ∩ ball (0 : Space d) 1) u f)
    (hu₀ : ∀ᵐ w ∂volume.restrict (J ×ˢ (Set.univ : Set (Space d))), 0 ≤ u w)
    (hf₀ : ∀ᵐ w ∂volume.restrict
      (J ×ˢ (Ω ∩ ball (0 : Space d) 1)), 0 ≤ f w)
    (hU : IsContinuousRepresentativeOn (cylinder s (Set.univ : Set (Space d)) 1) u U)
    (hClosedCap :
      spacetimeAffine T y b s hb O ''
        (Icc (τ - R ^ (2 * s)) τ ×ˢ closedBall z' R) ⊆
          cylinder s (Set.univ : Set (Space d)) 1)
    (hDonorImage :
      spacetimeAffine T y b s hb O ''
        (backwardInterval s τ R ×ˢ ball y' R) ⊆
          J ×ˢ (Set.univ : Set (Space d)))
    (hDonor : ∀ᵐ w ∂volume.restrict
      (spacetimeAffine T y b s hb O ''
        (backwardInterval s τ R ×ˢ ball y' R)), c ≤ u w)
    (hφ : IsWeakSolution s (rescaleKernel K s T y b hb O)
      (backwardInterval s τ R)
      ((spatialAffine y b hb O ⁻¹' Ω) ∩ ball z' R) φ 0)
    (hφExt : ∀ t x,
      x ∉ (spatialAffine y b hb O ⁻¹' Ω) ∩ ball z' R →
        φ (t, x) = (ball y' R).indicator (fun _ => (1 : ℝ)) x)
    (hH : ContinuousOn H (Icc (τ - R ^ (2 * s)) τ))
    (hHa : H (τ - R ^ (2 * s)) = 0)
    (hHrep : ∀ t ∈ Icc (τ - R ^ (2 * s)) τ,
      (H t : Space d → ℝ) =ᵐ[volume.restrict
        ((spatialAffine y b hb O ⁻¹' Ω) ∩ ball z' R)] fun x => φ (t, x)) :
    let S := spatialAffine y b hb O
    let P := spacetimeAffine T y b s hb O
    let Ω' := S ⁻¹' Ω
    let I := backwardInterval s τ R
    let D := Ω' ∩ ball z' R
    let u' := fun w => u (P w)
    let f' := fun w => b ^ (2 * s) * f (P w)
    let U' := fun w => U (P w)
    let K' := rescaleKernel K s T y b hb O
    let Q₁ := cylinder s (Set.univ : Set (Space d)) 1
    IsWeakSolution s K' I D u' f' ∧
      (∀ᵐ w ∂volume.restrict (I ×ˢ (Set.univ : Set (Space d))), 0 ≤ u' w) ∧
      (∀ᵐ w ∂volume.restrict (I ×ˢ D), 0 ≤ f' w) ∧
      (fun w => c * φ w) ≤ᵐ[volume.restrict (I ×ˢ (Set.univ : Set (Space d)))] u' ∧
      IsContinuousRepresentativeOn (P ⁻¹' Q₁) u' U' ∧
      centeredCylinder s (Set.univ : Set (Space d))
        (T + b ^ (2 * s) * τ) (S z') (b * R) ⊆ Q₁ := by
  intro S P Ω' I D u' f' U' K' Q₁
  let D₀ := Ω ∩ ball (0 : Space d) 1
  let N := I ×ˢ ball y' R
  let C := Icc (τ - R ^ (2 * s)) τ ×ˢ closedBall z' R
  have hPow : 0 < R ^ (2 * s) := Real.rpow_pos_of_pos hR _
  have hPreProduct (A : Set ℝ) (B : Set (Space d)) :
      P ⁻¹' (A ×ˢ B) =
        (timeAffine T b s hb ⁻¹' A) ×ˢ (S ⁻¹' B) := by ext ⟨t, x⟩; rfl
  have hPreCap : P ⁻¹'
      centeredCylinder s (Set.univ : Set (Space d))
        (T + b ^ (2 * s) * τ) (S z') (b * R) = I ×ˢ ball z' R := by
    have h := hopfDefect_spacetimeAffine_preimage_centeredCylinder
      T y b s τ R hb hR O z' (Set.univ : Set (Space d))
    simpa [P, S, I, centeredCylinder, backwardInterval] using h
  have hPhysicalCap : centeredCylinder s (Set.univ : Set (Space d))
      (T + b ^ (2 * s) * τ) (S z') (b * R) ⊆ Q₁ := by
    intro w hw
    have hwPre : P.symm w ∈ P ⁻¹'
        centeredCylinder s (Set.univ : Set (Space d))
          (T + b ^ (2 * s) * τ) (S z') (b * R) := by
      change P (P.symm w) ∈ centeredCylinder s (Set.univ : Set (Space d))
        (T + b ^ (2 * s) * τ) (S z') (b * R)
      rw [P.apply_symm_apply]
      exact hw
    rw [hPreCap] at hwPre
    have hwClosed : P.symm w ∈ C := by
      rcases hwPre with ⟨ht, hx⟩
      change (P.symm w).1 ∈ Icc (τ - R ^ (2 * s)) τ ∧
        (P.symm w).2 ∈ closedBall z' R
      exact ⟨Ioo_subset_Icc_self ht, ball_subset_closedBall hx⟩
    have hQ : P (P.symm w) ∈ Q₁ :=
      hClosedCap ⟨P.symm w, hwClosed, rfl⟩
    rw [P.apply_symm_apply] at hQ
    exact hQ
  have hSpaceFit : S '' closedBall z' R ⊆ ball (0 : Space d) 1 := by
    rintro x ⟨x₀, hx₀, rfl⟩
    have hτslab : τ ∈ Icc (τ - R ^ (2 * s)) τ :=
      ⟨sub_le_self _ hPow.le, le_rfl⟩
    have hQ : P (τ, x₀) ∈ Q₁ :=
      hClosedCap ⟨(τ, x₀), ⟨hτslab, hx₀⟩, rfl⟩
    have hQspace : (P (τ, x₀)).2 ∈ univ ∩ ball (0 : Space d) 1 := by
      change (P (τ, x₀)).1 ∈ Ioo (-(1 ^ (2 * s))) 0 ∧
        (P (τ, x₀)).2 ∈ univ ∩ ball (0 : Space d) 1 at hQ
      exact hQ.2
    have hBall : (P (τ, x₀)).2 ∈ ball (0 : Space d) 1 := hQspace.2
    change S x₀ ∈ ball (0 : Space d) 1 at hBall
    exact hBall
  have hDsubset : D ⊆ S ⁻¹' D₀ := by
    intro x hx
    change S x ∈ Ω ∩ ball (0 : Space d) 1
    have hxBall : x ∈ closedBall z' R := ball_subset_closedBall hx.2
    exact ⟨hx.1, hSpaceFit ⟨x, hxBall, rfl⟩⟩
  have hDopen : IsOpen D := (hΩ.preimage S.continuous).inter isOpen_ball
  have hTimeI : I ⊆ timeAffine T b s hb ⁻¹' J := by
    intro t ht
    have hy' : y' ∈ ball y' R := mem_ball_self hR
    have hImage : P (t, y') ∈ J ×ˢ (Set.univ : Set (Space d)) :=
      hDonorImage ⟨(t, y'), ⟨ht, hy'⟩, rfl⟩
    change timeAffine T b s hb t ∈ J
    exact hImage.1
  have hK' : IsEllipticKernel s lower upper K' := by
    simpa only [K'] using IsEllipticKernel.rescale hK T y b hb O
  have hScaled := IsWeakSolution.rescale hd s hs K J D₀ u f hu
    T y b 1 hb one_pos O
  have hWide : IsWeakSolution s K'
      (timeAffine T b s hb ⁻¹' J) (S ⁻¹' D₀) u' f' := by
    change IsWeakSolution s (rescaleKernel K s T y b hb O)
      (timeAffine T b s hb ⁻¹' J) (S ⁻¹' D₀)
      (fun w => (1 : ℝ)⁻¹ * u (P w))
      (fun w => (b ^ (2 * s) / 1) * f (P w)) at hScaled
    simpa only [K', u', f', inv_one, one_mul, div_one] using hScaled
  have hWeakN := IsWeakSolution.restrict s K'
    (timeAffine T b s hb ⁻¹' J) I (S ⁻¹' D₀) D u' f' hWide
    isOpen_Ioo hTimeI hDopen hDsubset
  have hU0Pull := spacetimeAffine_ae_pull T y b s hb O
    (J ×ˢ (Set.univ : Set (Space d))) hu₀
  have hU0subset : I ×ˢ (Set.univ : Set (Space d)) ⊆
      P ⁻¹' (J ×ˢ (Set.univ : Set (Space d))) := by
    rw [hPreProduct J (Set.univ : Set (Space d))]
    exact prod_mono hTimeI (subset_univ _)
  have hU0OnI := ae_restrict_of_ae_restrict_of_subset hU0subset hU0Pull
  have hu₀N : ∀ᵐ w ∂volume.restrict (I ×ˢ (Set.univ : Set (Space d))), 0 ≤ u' w := by
    change ∀ᵐ w ∂volume.restrict (I ×ˢ (Set.univ : Set (Space d))),
      0 ≤ u (P w)
    exact hU0OnI
  have hF0Pull := spacetimeAffine_ae_pull T y b s hb O
    (J ×ˢ D₀) hf₀
  have hSourceSubset : I ×ˢ D ⊆ P ⁻¹' (J ×ˢ D₀) := by
    rw [hPreProduct J D₀]
    exact prod_mono hTimeI hDsubset
  have hF0OnI := ae_restrict_of_ae_restrict_of_subset hSourceSubset hF0Pull
  have hScalePos : 0 < b ^ (2 * s) := Real.rpow_pos_of_pos hb _
  have hf₀N : ∀ᵐ w ∂volume.restrict (I ×ˢ D), 0 ≤ f' w := by
    filter_upwards [hF0OnI] with w hw
    change 0 ≤ b ^ (2 * s) * f (P w)
    exact mul_nonneg hScalePos.le hw
  have hDonorPull := spacetimeAffine_ae_pull T y b s hb O
    (P '' N) hDonor
  have hPreDonor : P ⁻¹' (P '' N) = N := Set.preimage_image_eq N P.injective
  rw [hPreDonor] at hDonorPull
  have hDonorN : ∀ᵐ w ∂volume.restrict N, c ≤ u' w := by
    change ∀ᵐ w ∂volume.restrict N, c ≤ u (P w)
    exact hDonorPull
  have hMap : MapsTo P (P ⁻¹' Q₁) Q₁ := mapsTo_preimage P Q₁
  have hU' : IsContinuousRepresentativeOn (P ⁻¹' Q₁) u' U' := by
    constructor
    · change ContinuousOn (fun w => U (P w)) (P ⁻¹' Q₁)
      exact hU.1.comp P.continuous.continuousOn hMap
    · change (fun w => u (P w)) =ᵐ[volume.restrict (P ⁻¹' Q₁)]
        (fun w => U (P w))
      exact spacetimeAffine_ae_pull T y b s hb O Q₁ hU.2
  have hCapSubset : C ⊆ P ⁻¹' Q₁ := by
    intro w hw
    exact hClosedCap ⟨w, hw, rfl⟩
  have hUcmp : ContinuousOn U' C := hU'.1.mono hCapSubset
  have hIDcap : I ×ˢ D ⊆ C := by
    rintro ⟨t, x⟩ ⟨ht, hx⟩
    change t ∈ Ioo (τ - R ^ (2 * s)) τ at ht
    exact ⟨Ioo_subset_Icc_self ht, ball_subset_closedBall hx.2⟩
  have hUrepD : u' =ᵐ[volume.restrict (I ×ˢ D)] U' :=
    ae_restrict_of_ae_restrict_of_subset (hIDcap.trans hCapSubset) hU'.2
  have hHrepI : ∀ᵐ t ∂volume.restrict I,
      (H t : Space d → ℝ) =ᵐ[volume.restrict D] fun x => φ (t, x) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact hHrep t (Ioo_subset_Icc_self ht)
  have hAB : τ - R ^ (2 * s) < τ := sub_lt_self _ hPow
  have hCompare := hopf_variable_barrier_le_original
    (d := d) hd hs hs₁ (a := τ - R ^ (2 * s)) (b := τ) hAB hlower hupper
    (D := D) (B := ball y' R) (E := closedBall z' R)
    measurableSet_ball (isCompact_closedBall z' R)
    (fun x hx => ball_subset_closedBall hx.2)
    K' hK' u' f' U' φ hc hWeakN hu₀N hf₀N hDonorN
    hUcmp hUrepD hφ hφExt H hH hHa hHrepI
  refine ⟨hWeakN, ?_⟩
  refine ⟨hu₀N, ?_⟩
  refine ⟨hf₀N, ?_⟩
  refine ⟨hCompare, ?_⟩
  exact ⟨hU', hPhysicalCap⟩

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic

end
