/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.DirichletIntervalDuality
import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.DirichletIntervalDensityContinuity
import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.DirichletReversedKernelColumns

/-! The dual Dirichlet density from one coefficient reflected about a fixed terminal time. -/

public section

namespace MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

open Set MeasureTheory

/-- The forward density of the fixed reflected coefficient from elapsed time zero
is the transpose of the physical density from `t` to `b`. -/
theorem dirichlet_fixed_terminal_kernel_transpose
    {d : ℕ} (hd : 0 < d) {s lower upper t b : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (ht : t < b)
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (Ω : Set (Space d)) (hΩ : IsOpen Ω) (hBounded : Bornology.IsBounded Ω)
    {K : Kernel d} (hK : IsEllipticKernel s lower upper K) :
    let hRev := IsEllipticKernel.reverse hK 0 b
    let hElapsed := (sub_pos.mpr ht).le
    ∀ (k : ContinuousEndpointKernel Ω
        (dirichlet_evolution_operator hd hs hs₁ Ω hΩ hBounded hK hlower hupper t b ht.le)
        (dirichlet_adjoint_evolution_operator hd hs hs₁ Ω hΩ hBounded
          hK hlower hupper t b ht.le))
      (kRev : ContinuousEndpointKernel Ω
        (dirichlet_evolution_operator hd hs hs₁ Ω hΩ hBounded
          hRev hlower hupper 0 (b - t) hElapsed)
        (dirichlet_adjoint_evolution_operator hd hs hs₁ Ω hΩ hBounded
          hRev hlower hupper 0 (b - t) hElapsed)),
      ∀ x y : Space d, kRev.ambientDensity x y = k.ambientDensity y x := by
  intro hRev hElapsed k kRev x y
  have hOperator :
      dirichlet_evolution_operator hd hs hs₁ Ω hΩ hBounded
          hRev hlower hupper 0 (b - t) hElapsed =
        dirichlet_adjoint_evolution_operator hd hs hs₁ Ω hΩ hBounded
          hK hlower hupper t b ht.le := by
    apply ContinuousLinearMap.ext
    intro g
    simpa only [sub_self] using
      (dirichlet_adjoint_evolution_eq_elapsed hd hs hs₁ ht Ω hΩ hBounded
        hK hlower hupper (b := b) g).symm
  have hTranspose := continuous_endpoint_kernels_transpose_of_operator_eq hΩ kRev k hOperator
  classical
  by_cases hx : x ∈ Ω
  · by_cases hy : y ∈ Ω
    · rw [kRev.ambientDensity_of_mem hx hy, k.ambientDensity_of_mem hy hx]
      exact hTranspose ⟨x, hx⟩ ⟨y, hy⟩
    · rw [kRev.ambientDensity_eq_zero (Or.inr hy), k.ambientDensity_eq_zero (Or.inl hy)]
  · rw [kRev.ambientDensity_eq_zero (Or.inl hx), k.ambientDensity_eq_zero (Or.inr hx)]

open Classical in
/-- For fixed physical terminal time `b`, choose one reflected family independently
of the physical endpoint kernels. Its forward densities from elapsed time zero
give a dual family with ambient transposition, subunit row mass, and joint
continuity for all earlier times and interior spatial coordinates. -/
theorem dirichlet_fixed_terminal_dual_density_exists
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (Ω : Set (Space d)) (hΩ : IsOpen Ω) (hBounded : Bornology.IsBounded Ω)
    {K : Kernel d} (hK : IsEllipticKernel s lower upper K) (b : ℝ) :
    let S : Set (ℝ × ℝ) := {ab | ab.1 < ab.2}
    let hRev := IsEllipticKernel.reverse hK 0 b
    let P (ab : S) := dirichlet_evolution_operator hd hs hs₁ Ω hΩ hBounded
      hK hlower hupper ab.val.1 ab.val.2 ab.property.le
    let Q (ab : S) := dirichlet_adjoint_evolution_operator hd hs hs₁ Ω hΩ hBounded
      hK hlower hupper ab.val.1 ab.val.2 ab.property.le
    let PRev (ab : S) := dirichlet_evolution_operator hd hs hs₁ Ω hΩ hBounded
      hRev hlower hupper ab.val.1 ab.val.2 ab.property.le
    let QRev (ab : S) := dirichlet_adjoint_evolution_operator hd hs hs₁ Ω hΩ hBounded
      hRev hlower hupper ab.val.1 ab.val.2 ab.property.le
    ∀ k : (ab : S) → ContinuousEndpointKernel Ω (P ab) (Q ab),
      ∃ kRev : (ab : S) → ContinuousEndpointKernel Ω (PRev ab) (QRev ab),
        let pDual (t : ℝ) (x y : Space d) :=
          if ht : 0 < b - t then (kRev ⟨(0, b - t), ht⟩).ambientDensity x y else 0
        (∀ (t : ℝ) (ht : t < b) (x y : Space d),
          pDual t x y = (k ⟨(t, b), ht⟩).ambientDensity y x) ∧
        (∀ (t : ℝ), t < b → ∀ x : Space d, (∫ y in Ω, pDual t x y) ≤ 1) ∧
        ContinuousOn (fun z : ℝ × Space d × Space d => pDual z.1 z.2.1 z.2.2)
          (Iio b ×ˢ (Ω ×ˢ Ω)) := by
  intro S hRev P Q PRev QRev k
  obtain ⟨kRev, _⟩ := dirichlet_transition_kernels_on_all_intervals_exist hd hs hs₁ hds
    hlower hupper Ω hΩ hBounded (reverseKernel 0 b K) hRev
  refine ⟨kRev, ?_⟩
  intro pDual
  have hDual (t : ℝ) (ht : 0 < b - t) (x y : Space d) :
      pDual t x y = (kRev ⟨(0, b - t), ht⟩).ambientDensity x y := dite_eq_left ht
  refine ⟨?_, ?_, ?_⟩
  · intro t ht x y
    rw [hDual t (sub_pos.mpr ht)]
    exact dirichlet_fixed_terminal_kernel_transpose hd hs hs₁ ht hlower hupper
      Ω hΩ hBounded hK (k ⟨(t, b), ht⟩) (kRev ⟨(0, b - t), sub_pos.mpr ht⟩) x y
  · intro t ht x
    simpa only [hDual t (sub_pos.mpr ht)] using
      (kRev ⟨(0, b - t), sub_pos.mpr ht⟩).ambientDensity_row_mass_le_one x
  · let reflect (z : ℝ × Space d × Space d) := (b - z.1, z.2)
    have hReflect : Continuous reflect :=
      (continuous_const.sub continuous_fst).prodMk continuous_snd
    intro z hz
    have ht : 0 < b - z.1 := sub_pos.mpr hz.1
    have hTop : b - z.1 < b - z.1 + 1 := lt_add_of_pos_right _ zero_lt_one
    have hCont := dirichlet_interval_density_continuous hd hs hs₁ hds hlower hupper
      Ω hΩ hBounded (reverseKernel 0 b K) hRev kRev 0 (b - z.1 + 1) (ht.trans hTop)
    have hMem : reflect z ∈ Ioo (0 : ℝ) (b - z.1 + 1) ×ˢ (Ω ×ˢ Ω) :=
      ⟨⟨ht, hTop⟩, hz.2⟩
    have hAt := hCont.continuousAt ((isOpen_Ioo.prod (hΩ.prod hΩ)).mem_nhds hMem)
    exact (hAt.comp hReflect.continuousAt).continuousWithinAt

end MathLeanDirichletHeatKernelBounds.Internal.HeatKernel
