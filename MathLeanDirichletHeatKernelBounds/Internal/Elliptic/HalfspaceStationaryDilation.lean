/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.NaturalStationaryDilation

/-! Origin dilation of the stationary weak half-space equation. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Metric Set
open scoped ENNReal

/-- A positive origin dilation takes a physical half-ball equation and its
zero local exterior values to the unit half-ball. -/
theorem natural_stationary_halfspace_dilation_data
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ}
    (hs : 0 < s) (hlower : 0 < lower) (hupper : lower ≤ upper)
    (K₀ : Space d → Space d → ℝ≥0∞)
    (hK : IsEllipticKernel s lower upper (fun _ : ℝ => K₀))
    (htrans : ∀ x y a : Space d, K₀ (x + a) (y + a) = K₀ x y)
    (ν : Space d) (R : ℝ) (hR : 0 < R)
    (u : Space d → ℝ) (hu : Continuous u)
    (huLocal : ∀ L : ℝ, 0 < L → MemLocalEnergy s (ball (0 : Space d) L) (ball 0 L) u)
    (huTail : weightedTailNorm s u < ⊤)
    (huZero : ∀ x ∈ ball (0 : Space d) R \ {x | 0 < inner ℝ x ν}, u x = 0)
    (huForm : ∀ p : HsZero d s ({x | 0 < inner ℝ x ν} ∩ ball (0 : Space d) R),
      energyForm (fun _ : ℝ => K₀) 0 u (Hs.toL2 s (p : Hs d s)) = 0) :
    let Kᵣ : Space d → Space d → ℝ≥0∞ := fun x y =>
      ENNReal.ofReal (R ^ ((d : ℝ) + 2 * s)) * K₀ (R • x) (R • y)
    let v : Space d → ℝ := fun x => u (R • x)
    IsEllipticKernel s lower upper (fun _ : ℝ => Kᵣ) ∧
      (∀ x y a : Space d, Kᵣ (x + a) (y + a) = Kᵣ x y) ∧ Continuous v ∧
      (∀ L : ℝ, 0 < L → MemLocalEnergy s (ball (0 : Space d) L) (ball 0 L) v) ∧
      weightedTailNorm s v < ⊤ ∧ (∀ x ∈ ball (0 : Space d) 1 \ {x | 0 < inner ℝ x ν}, v x = 0) ∧
      ∀ p : HsZero d s ({x | 0 < inner ℝ x ν} ∩ ball (0 : Space d) 1),
        energyForm (fun _ : ℝ => Kᵣ) 0 v (Hs.toL2 s (p : Hs d s)) = 0 := by
  intro Kᵣ v
  let O := LinearIsometryEquiv.refl ℝ (Space d)
  let S := spatialAffine (0 : Space d) R hR O
  have hS (x : Space d) : S x = R • x := by
    change (0 : Space d) + R • x = R • x
    exact zero_add _
  have hS0 : S (0 : Space d) = 0 := by rw [hS, smul_zero]
  let H : Set (Space d) := {x | 0 < inner ℝ x ν}
  have hOpen : IsOpen H := isOpen_lt continuous_const (continuous_id.inner continuous_const)
  have hH : S ⁻¹' H = H := by
    ext x
    change 0 < inner ℝ (S x) ν ↔ 0 < inner ℝ x ν
    rw [hS, real_inner_smul_left]
    exact mul_pos_iff_of_pos_left hR
  have hBall : S ⁻¹' ball (0 : Space d) R = ball (0 : Space d) 1 := by
    have h := spatialAffine_preimage_ball (0 : Space d) R hR O (0 : Space d) 1
    change S ⁻¹' ball (S (0 : Space d)) (R * 1) = ball (0 : Space d) 1 at h
    simpa only [hS0, mul_one] using h
  have hCap : S ⁻¹' (H ∩ ball (0 : Space d) R) = H ∩ ball (0 : Space d) 1 := by
    rw [preimage_inter, hH, hBall]
  have hKh := natural_stationary_dilation_data hd hs hlower hupper K₀ hK u hu huLocal huTail R hR
  obtain ⟨hKr, hv, hvLocal, hvTail, hTransport⟩ := hKh
  let Ks : Space d → Space d → ℝ≥0∞ := fun x y =>
    ENNReal.ofReal (R ^ ((d : ℝ) + 2 * s)) * K₀ (S x) (S y)
  have hKernel : Ks = Kᵣ := by funext x y; simp only [Ks, Kᵣ, hS]
  have hPull : (fun x => u (S x)) = v := by funext x; simp only [v, hS]
  have hKtrans := natural_stationary_dilation_kernel_translation_invariant s K₀ htrans R hR
  change IsEllipticKernel s lower upper (fun _ : ℝ => Ks) at hKr
  change (∀ x y a : Space d, Ks (x + a) (y + a) = Ks x y) at hKtrans
  change Continuous (fun x => u (S x)) at hv
  change (∀ L : ℝ, 0 < L → MemLocalEnergy s (ball (0 : Space d) L) (ball 0 L)
    (fun x => u (S x))) at hvLocal
  change weightedTailNorm s (fun x => u (S x)) < ⊤ at hvTail
  rw [hKernel] at hKr hKtrans
  rw [hPull] at hv hvLocal hvTail
  refine ⟨hKr, hKtrans, hv, hvLocal, hvTail, ?_, ?_⟩
  · intro x hx
    have hpre : S ⁻¹' (ball (0 : Space d) R \ H) = ball (0 : Space d) 1 \ H := by
      rw [preimage_sdiff, hBall, hH]
    have hM : S x ∈ ball (0 : Space d) R \ H := by
      change x ∈ S ⁻¹' (ball (0 : Space d) R \ H)
      rwa [hpre]
    change u (R • x) = 0
    rw [← hS]
    exact huZero _ hM
  · have hEq := hTransport (H ∩ ball (0 : Space d) R)
      (isBounded_ball.subset inter_subset_right)
      (hOpen.measurableSet.inter measurableSet_ball) huForm
    change ∀ p : HsZero d s (S ⁻¹' (H ∩ ball (0 : Space d) R)),
      energyForm (fun _ : ℝ => Ks) 0 (fun x => u (S x)) (Hs.toL2 s (p : Hs d s)) = 0 at hEq
    rw [hCap, hKernel, hPull] at hEq
    exact hEq

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic
