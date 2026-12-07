/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.ClampedKernelCharts
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.KernelScaling

/-! Clamped affine charts for the forward and reflected active windows. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

open Metric Set

/-- A fixed affine chart can use the original kernels on their respective
active windows and retain the normalized ellipticity and Hölder bounds.
The reflected window is the image of the forward window under time reversal. -/
theorem fitted_forward_and_reversed_kernels_exists
    {d : ℕ} {s σ lower upper lo hi : ℝ} (hlohi : lo ≤ hi)
    (hs : 0 < s) (hσ : 0 < σ) (hUpper : 0 ≤ upper)
    {D : Set (Space d)} {K : Kernel d}
    (hK : IsEllipticKernel s lower upper K)
    (hKH : IsHolderKernelOn s σ upper (Icc lo hi ×ˢ D) K)
    (A B t₀ : ℝ) (x₀ : Space d) (R : ℝ) (hR : 0 < R) (hR₁ : R ≤ 1)
    (O : Space d ≃ₗᵢ[ℝ] Space d) (hBall : ball x₀ (2 * R) ⊆ D) :
    (∃ L : Kernel d, (∀ t ∈ Ioo lo hi, K t = L t) ∧
      IsEllipticKernel s lower upper (rescaleKernel L s t₀ x₀ R hR O) ∧
      IsHolderKernelOn s σ upper (cylinder s univ 1) (rescaleKernel L s t₀ x₀ R hR O)) ∧
    (∃ L : Kernel d, (∀ t ∈ Ioo (A + B - hi) (A + B - lo), reverseKernel A B K t = L t) ∧
      IsEllipticKernel s lower upper (rescaleKernel L s t₀ x₀ R hR O) ∧
      IsHolderKernelOn s σ upper (cylinder s univ 1) (rescaleKernel L s t₀ x₀ R hR O)) := by
  let Kc := clampKernelTime hlohi K
  have hKc : IsEllipticKernel s lower upper Kc := clampKernelTime_elliptic hlohi hK
  obtain ⟨hCf, hCr⟩ := rescale_clampKernelTime_forward_and_reverse_holder
    hlohi hs hσ hUpper hKH t₀ A B x₀ hR hR₁ O hBall
  constructor
  · refine ⟨Kc, ?_, IsEllipticKernel.rescale hKc t₀ x₀ R hR O, hCf⟩
    intro t ht
    exact (clampKernelTime_eq_of_mem hlohi K (Ioo_subset_Icc_self ht)).symm
  · refine ⟨reverseKernel A B Kc, ?_, IsEllipticKernel.rescale (IsEllipticKernel.reverse hKc A B)
    t₀ x₀ R hR O, hCr⟩
    intro t ht
    have ht' : A + B - t ∈ Icc lo hi :=
      ⟨by linarith only [ht.2], by linarith only [ht.1]⟩
    exact (clampKernelTime_eq_of_mem hlohi K ht').symm

end MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

end
