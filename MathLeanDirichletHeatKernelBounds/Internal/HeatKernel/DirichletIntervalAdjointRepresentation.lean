/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.DirichletIntervalRepresentation
public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.DirichletReversedKernelColumns

/-! The terminal-load representation of Proposition 9.1 in elapsed time. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

open Filter MeasureTheory Set
open scoped Topology

open Classical in
/-- The column at physical endpoints `(b - τ, b)` propagates a terminal load
backward from `b`. In elapsed time `τ` the integral is the Dirichlet solution
for `reverseKernel 0 b K`, with the load as its strong `L²` trace at `τ = 0`. -/
theorem dirichlet_interval_adjoint_representation
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (Ω : Set (Space d)) (hΩ : IsOpen Ω) (hBounded : Bornology.IsBounded Ω)
    (K : Kernel d) (hK : IsEllipticKernel s lower upper K) :
    let S : Set (ℝ × ℝ) := {ab | ab.1 < ab.2}
    let P (ab : S) := dirichlet_evolution_operator hd hs hs₁ Ω hΩ hBounded
      hK hlower hupper ab.val.1 ab.val.2 ab.property.le
    let Q (ab : S) := dirichlet_adjoint_evolution_operator hd hs hs₁ Ω hΩ hBounded
      hK hlower hupper ab.val.1 ab.val.2 ab.property.le
    ∀ (k : (ab : S) → ContinuousEndpointKernel Ω (P ab) (Q ab))
      (a b : ℝ) (_hab : a < b) (f : Lp ℝ 2 (volume.restrict Ω)),
      let endpoint (τ : ℝ) (hτ : τ ∈ Ioo (0 : ℝ) (b - a)) : S :=
        ⟨(b - τ, b), sub_lt_self b hτ.1⟩
      ∃ u : SpaceTime d → ℝ,
        (∀ τ, ∀ hτ : τ ∈ Ioo (0 : ℝ) (b - a), ∀ y : Space d,
          u (τ, y) =
            if hy : y ∈ Ω then ∫ x in Ω, (k (endpoint τ hτ)).column ⟨y, hy⟩ x * f x
            else 0) ∧
        dirichlet_evolution_solution s (reverseKernel 0 b K) Ω 0 (b - a) f u ∧
        Tendsto (fun t => eLpNorm (fun y => u (b - t, y) - f y) 2 (volume.restrict Ω))
          (𝓝[<] b) (𝓝 0) := by
  intro S P Q k a b hab f endpoint
  let u (z : SpaceTime d) : ℝ :=
    if hτ : z.1 ∈ Ioo (0 : ℝ) (b - a) then
      if hy : z.2 ∈ Ω then ∫ x in Ω, (k (endpoint z.1 hτ)).column ⟨z.2, hy⟩ x * f x
      else 0
    else 0
  have hIntegral (τ : ℝ) (hτ : τ ∈ Ioo (0 : ℝ) (b - a)) (y : Space d) :
      u (τ, y) =
        if hy : y ∈ Ω then ∫ x in Ω, (k (endpoint τ hτ)).column ⟨y, hy⟩ x * f x
        else 0 :=
    dite_eq_left hτ
  have hBackward (τ : ℝ) (hτ : τ ∈ Ioo (0 : ℝ) (b - a)) :
      (fun y => u (τ, y)) =
        kernelSectionZero (fun y => (k (endpoint τ hτ)).backward y f) := by
    funext y
    rw [hIntegral τ hτ y]
    by_cases hy : y ∈ Ω
    · rw [dite_eq_left hy, kernelSectionZero_of_mem _ hy]
      exact (((k (endpoint τ hτ)).column_data ⟨y, hy⟩).2.2 f).2.symm
    · rw [dite_eq_right hy, kernelSectionZero, dite_eq_right hy]
  have hKRev : IsEllipticKernel s lower upper (reverseKernel 0 b K) :=
    IsEllipticKernel.reverse hK 0 b
  have hSolution : dirichlet_evolution_solution s (reverseKernel 0 b K) Ω 0 (b - a) f u := by
    refine dirichlet_weak_evolution_of_spatial_sections
      hd hs hs₁ hds (sub_pos.mpr hab) hlower hupper Ω hΩ hBounded
      (reverseKernel 0 b K) hKRev f u ?_ ?_ ?_
    · intro τ hτ y hy
      rw [hIntegral τ hτ y, dite_eq_right hy]
    · intro τ hτ
      rw [hBackward τ hτ]
      exact continuousOn_kernelSectionZero
        ((k (endpoint τ hτ)).continuous_backward.clm_apply continuous_const)
    · intro τ hτ
      have hElapsed : Q (endpoint τ hτ) f =
          dirichlet_evolution_operator hd hs hs₁ Ω hΩ hBounded
            hKRev hlower hupper 0 τ hτ.1.le f := by
        have h := dirichlet_adjoint_evolution_eq_elapsed hd hs hs₁
          (a := b - τ) (c := b) (b := b) (sub_lt_self b hτ.1)
          Ω hΩ hBounded hK hlower hupper f
        simpa only [endpoint, Q, sub_self, sub_sub_cancel] using h
      rw [hBackward τ hτ]
      filter_upwards [(k (endpoint τ hτ)).backward_ae f,
        ae_restrict_mem hΩ.measurableSet] with y hy hyΩ
      rw [kernelSectionZero_of_mem _ hyΩ, hy hyΩ, hElapsed]
  have hClock : Tendsto (fun t : ℝ => b - t) (𝓝[<] b) (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hId : Tendsto (fun t : ℝ => t) (𝓝[<] b) (𝓝 b) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      simpa only [sub_self] using (tendsto_const_nhds (x := b)).sub hId
    · filter_upwards [self_mem_nhdsWithin (a := b) (s := Iio b)] with t ht
      exact sub_pos.mpr ht
  exact ⟨u, hIntegral, hSolution, (hSolution.2.2.2.1 Ω (fun _ hy => hy)).comp hClock⟩

end MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

end
