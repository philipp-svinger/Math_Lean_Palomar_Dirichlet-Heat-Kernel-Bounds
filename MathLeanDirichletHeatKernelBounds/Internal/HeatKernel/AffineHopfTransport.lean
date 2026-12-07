/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.ClampedKernelTime
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.WeakSolutionTransport
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.KernelScaling

/-! Affine transport of the physical past, weak equation, and pointwise data. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

open Filter MeasureTheory Metric Set

theorem timeAffine_backward_start {s t₀ R τ r : ℝ} (hR : 0 < R) (hr : 0 ≤ r) :
    timeAffine t₀ R s hR (τ - r ^ (2 * s)) =
      timeAffine t₀ R s hR τ - (R * r) ^ (2 * s) := by
  rw [Real.mul_rpow hR.le hr]
  simp only [timeAffine_apply]
  ring

theorem timeAffine_preimage_Icc_image_endpoints {s t₀ R a b : ℝ} (hR : 0 < R) :
    timeAffine t₀ R s hR ⁻¹' Icc (timeAffine t₀ R s hR a) (timeAffine t₀ R s hR b) =
      Icc a b :=
  (timeAffineOrderIso t₀ R s hR).preimage_Icc (timeAffine t₀ R s hR a)
    (timeAffine t₀ R s hR b) |>.trans (by
      simp only [show (timeAffineOrderIso t₀ R s hR).symm
        (timeAffine t₀ R s hR a) = a from (timeAffineOrderIso t₀ R s hR).symm_apply_apply a,
        show (timeAffineOrderIso t₀ R s hR).symm
        (timeAffine t₀ R s hR b) = b from (timeAffineOrderIso t₀ R s hR).symm_apply_apply b])

theorem spatialAffine_preimage_cap {d : ℕ} {R r : ℝ} (hR : 0 < R)
    (x₀ z : Space d) (O : Space d ≃ₗᵢ[ℝ] Space d) (Ω : Set (Space d)) :
    let S := spatialAffine x₀ R hR O
    S ⁻¹' (Ω ∩ ball (S z) (R * r)) = S ⁻¹' Ω ∩ ball z r := by
  dsimp only
  rw [preimage_inter, spatialAffine_preimage_ball]

/-- A homogeneous physical solution transports to the normalized affine cap.
The replacement kernel must agree on the open physical time interval of the solve. -/
theorem normalize_affine_homogeneous_solution
    {d : ℕ} (hd : 0 < d) {s : ℝ} (hs : 0 < s) {K L : Kernel d}
    (I : Set ℝ) (E : Set (Space d)) (u : SpaceTime d → ℝ)
    (hu : IsWeakSolution s K I E u 0) (hKL : ∀ t ∈ I, K t = L t)
    (t₀ : ℝ) (x₀ : Space d) (R : ℝ) (hR : 0 < R)
    (O : Space d ≃ₗᵢ[ℝ] Space d) :
    IsWeakSolution s (rescaleKernel L s t₀ x₀ R hR O)
      (timeAffine t₀ R s hR ⁻¹' I) (spatialAffine x₀ R hR O ⁻¹' E)
      (u ∘ spacetimeAffine t₀ x₀ R s hR O) 0 := by
  have h := IsWeakSolution.rescale hd s hs L I E u 0
    (weak_solution_congr_kernel_on_time hKL hu) t₀ x₀ R 1 hR one_pos O
  have hKernel : rescaleKernel L s t₀ x₀ R hR O =
      energyFormScaledKernel L s t₀ x₀ R hR O := rfl
  have hZero : (fun _ : SpaceTime d => (0 : ℝ)) = (0 : SpaceTime d → ℝ) := by
    funext z
    rw [Pi.zero_apply]
  simp only [Pi.zero_apply, inv_one, one_mul, mul_zero] at h
  rw [hZero] at h
  rw [hKernel]
  exact h

/-- Spatial and temporal null sets in the physical carrier pull back to null
sets in the normalized affine chart. -/
theorem ae_spacetimeAffine_preimage {d : ℕ} {s : ℝ}
    (t₀ : ℝ) (x₀ : Space d) (R : ℝ) (hR : 0 < R)
    (O : Space d ≃ₗᵢ[ℝ] Space d) (A : Set (SpaceTime d)) (hA : MeasurableSet A)
    {p : SpaceTime d → Prop} (hp : ∀ᵐ z ∂volume.restrict A, p z) :
    ∀ᵐ z ∂volume.restrict (spacetimeAffine t₀ x₀ R s hR O ⁻¹' A),
      p (spacetimeAffine t₀ x₀ R s hR O z) := by
  let T := spacetimeAffine t₀ x₀ R s hR O
  have hQ : QuasiMeasurePreserving T (volume.restrict (T ⁻¹' A))
      (volume.restrict A) := by
    refine ⟨T.continuous.measurable.aemeasurable, ?_⟩
    rw [spacetimeAffine_map_restrict t₀ x₀ R s hR O A hA]
    exact Measure.smul_absolutelyContinuous
  exact hQ.ae hp

end MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

end
