/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.DirichletCauchyDensityComparison

public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.DirichletInteriorLower
public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.DirichletRoughUpper
public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.DirichletTransitionKernels
public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.RoughInitialDirac
public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.RoughReversedKernelColumns

/-! The properties and estimates of Proposition 9.2 on bounded open domains. -/

@[expose] public section
noncomputable section
namespace MathLeanDirichletHeatKernelBounds.Internal.HeatKernel
open Filter MeasureTheory Metric Set
open scoped Topology

/-- Proposition 9.2. One transition family has the two Dirac traces and
satisfies the global upper and interior lower stable-profile bounds at every
positive depth. Both evolution equations hold on each strip away from the
pole time. All constants precede the domain and the measurable coefficients. -/
theorem bounded_open_dirichlet_heat_kernel_properties
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hlower : 0 < lower) (hupper : lower ≤ upper) :
    ∃ C_upper : ℝ, 0 < C_upper ∧
    ∃ c_lower : {depth : ℝ // 0 < depth} → ℝ,
      (∀ depth, 0 < c_lower depth) ∧
      ∀ (Ω : Set (Space d)) (hΩ : IsOpen Ω) (hBounded : Bornology.IsBounded Ω)
        (K : Kernel d) (hK : IsEllipticKernel s lower upper K),
      let S : Set (ℝ × ℝ) := {ab | 0 ≤ ab.1 ∧ ab.1 < ab.2 ∧ ab.2 ≤ 1}
      let P (ab : S) := dirichlet_evolution_operator hd hs hs₁ Ω hΩ hBounded hK hlower hupper
        ab.val.1 ab.val.2 ab.property.2.1.le
      let Q (ab : S) := dirichlet_adjoint_evolution_operator hd hs hs₁ Ω hΩ hBounded
        hK hlower hupper ab.val.1 ab.val.2 ab.property.2.1.le
      ∃ k : (ab : S) → ContinuousEndpointKernel Ω (P ab) (Q ab),
        (∀ (a m b : ℝ) (ha : 0 ≤ a) (ham : a < m) (hmb : m < b) (hb : b ≤ 1)
            (x y : Ω),
          let am : S := ⟨(a, m), ⟨ha, ham, hmb.le.trans hb⟩⟩
          let mb : S := ⟨(m, b), ⟨ha.trans ham.le, hmb, hb⟩⟩
          let ab : S := ⟨(a, b), ⟨ha, ham.trans hmb, hb⟩⟩
          Integrable (fun z => (k mb).row x z * (k am).column y z) (volume.restrict Ω) ∧
            (k ab).density (x, y) =
              ∫ z in Ω, (k mb).row x z * (k am).column y z) ∧
        (∀ y : Ω, ∃ w : SpaceTime d → ℝ,
          (∀ t, ∀ ht : t ∈ Ioc (0 : ℝ) 1, ∀ x : Ω,
            w (t, x.val) = (k ⟨(0, t), ⟨le_rfl, ht.1, ht.2⟩⟩).density (x, y)) ∧
          (∀ z, z ∉ Ioc (0 : ℝ) 1 ×ˢ Ω → w z = 0) ∧
          (∀ ε ∈ Ioo (0 : ℝ) 1, IsWeakSolution s K (Ioo ε 1) Ω w 0 ∧
            ContinuousOn w (Ioc ε 1 ×ˢ Ω)) ∧
          ∀ ψ : Space d → ℝ, Continuous ψ →
            Tendsto (fun t => ∫ x, w (t, x) * ψ x) (𝓝[>] (0 : ℝ)) (𝓝 (ψ y.val))) ∧
        (∀ (b : ℝ) (hb : b ∈ Ioo (0 : ℝ) 1) (x : Ω), ∃ w : SpaceTime d → ℝ,
          (∀ t, ∀ ht : t ∈ Ioc (0 : ℝ) b, ∀ y : Ω,
            w (t, y.val) = (k ⟨(b - t, b), ⟨sub_nonneg.mpr ht.2,
              sub_lt_self b ht.1, hb.2.le⟩⟩).density (x, y)) ∧
          (∀ z, z ∉ Ioc (0 : ℝ) b ×ˢ Ω → w z = 0) ∧
          (∀ ε ∈ Ioo (0 : ℝ) b,
            IsWeakSolution s (reverseKernel 0 b K) (Ioo ε b) Ω w 0 ∧
              ContinuousOn w (Ioc ε b ×ˢ Ω)) ∧
          ∀ ψ : Space d → ℝ, Continuous ψ →
            Tendsto (fun t => ∫ y, w (t, y) * ψ y) (𝓝[>] (0 : ℝ)) (𝓝 (ψ x.val))) ∧
        (∀ (a b : ℝ) (ha : 0 ≤ a) (hab : a < b) (hb : b < 1) (x y : Ω),
          (k ⟨(a, b), ⟨ha, hab, hb.le⟩⟩).density (x, y) ≤
            C_upper * wholeSpaceHeatKernelProfile s (b - a) x.val y.val) ∧
        ∀ (depth : {depth : ℝ // 0 < depth})
          (a b : ℝ) (ha : 0 ≤ a) (hab : a < b) (hb : b < 1) (x y : Ω),
          depth.val * (b - a) ^ (1 / (2 * s)) ≤
            min (boundaryDistance Ω x.val) (boundaryDistance Ω y.val) →
          c_lower depth * wholeSpaceHeatKernelProfile s (b - a) x.val y.val ≤
            (k ⟨(a, b), ⟨ha, hab, hb.le⟩⟩).density (x, y) := by
  classical
  obtain ⟨C_upper, hC_upper, hUpperUniform⟩ :=
    dirichlet_endpoint_rough_upper_all_times_exists hd hs hs₁ hlower hupper
  let lowerWitness (depth : {depth : ℝ // 0 < depth}) :=
    dirichlet_transition_interior_lower_bounded_open_exists hd hs hs₁ hds hlower hupper
      (depth := depth.val) depth.property
  let c_lower (depth : {depth : ℝ // 0 < depth}) : ℝ :=
    Classical.choose (lowerWitness depth)
  have hC_lower : ∀ depth, 0 < c_lower depth := by
    intro depth
    dsimp only [c_lower]
    exact (Classical.choose_spec (lowerWitness depth)).1
  refine ⟨C_upper, hC_upper, c_lower, hC_lower, ?_⟩
  intro Ω hΩ hBounded K hK S P Q
  obtain ⟨k, hChapman⟩ := dirichlet_transition_kernels_bounded_open_exist hd hs hs₁ hds
    hlower hupper Ω hΩ hBounded K hK
  have hChapmanEq :
      ∀ (a m b : ℝ) (ha : 0 ≤ a) (ham : a < m) (hmb : m < b) (hb : b ≤ 1)
        (x y : Ω),
        let am : S := ⟨(a, m), ⟨ha, ham, hmb.le.trans hb⟩⟩
        let mb : S := ⟨(m, b), ⟨ha.trans ham.le, hmb, hb⟩⟩
        let ab : S := ⟨(a, b), ⟨ha, ham.trans hmb, hb⟩⟩
        (k ab).density (x, y) = ∫ z in Ω, (k mb).row x z * (k am).column y z := by
    intro a m b ha ham hmb hb x y
    exact (hChapman a m b ha ham hmb hb x y).2
  have hev := bounded_open_dirichlet_evaluations_exist hd hs hs₁ hds hlower hupper Ω hΩ hBounded
  have hTraces := dirichlet_rough_transition_pointwise_initial_dirac hd hs hs₁
    hlower hupper ⟨C_upper, hC_upper, fun _ hab _ D hD hDb L hL k x y =>
        hUpperUniform hab D hD hDb L hL k x y⟩ Ω hΩ hBounded K hK hev k
  refine ⟨k, hChapman, ?_, ?_, ?_, ?_⟩
  · intro y
    obtain ⟨w, hw, hzero, hstrip⟩ := dirichlet_rough_forward_kernel_columns_with_sections_exist
      hd hs hs₁ hlower hupper Ω hΩ hBounded K hK hev k hChapmanEq 0 1 le_rfl zero_lt_one le_rfl y
    refine ⟨w, hw, hzero, fun ε hε => ⟨(hstrip ε hε).1, (hstrip ε hε).2.1⟩, ?_⟩
    intro ψ hψ
    apply (hTraces.1 y ψ hψ).congr'
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    apply integral_congr_ae
    filter_upwards with x
    rw [dite_eq_left ht]
    by_cases hx : x ∈ Ω
    · rw [ContinuousEndpointKernel.column, kernelSectionZero, dite_eq_left hx, hw t ⟨ht.1,
        ht.2.le⟩ ⟨x,hx⟩]
    · rw [ContinuousEndpointKernel.column, kernelSectionZero, dite_eq_right hx,
          hzero (t,x) (fun h => hx h.2)]
  · intro b hb x
    obtain ⟨w, hw, hzero, hstrip⟩ := dirichlet_rough_reversed_kernel_columns_with_sections_exist
      hd hs hs₁ hlower hupper Ω hΩ hBounded K hK hev k hChapmanEq b hb.1 hb.2.le x
    refine ⟨w, hw, hzero, fun ε hε => ⟨(hstrip ε hε).1, (hstrip ε hε).2.1⟩, ?_⟩
    intro ψ hψ
    apply (hTraces.2 b hb x ψ hψ).congr'
    filter_upwards [Ioo_mem_nhdsGT hb.1] with t ht
    apply integral_congr_ae
    filter_upwards with y
    rw [dite_eq_left ht]
    by_cases hy : y ∈ Ω
    · rw [ContinuousEndpointKernel.row, kernelSectionZero, dite_eq_left hy, hw t ⟨ht.1, ht.2.le⟩
        ⟨y,hy⟩]
    · rw [ContinuousEndpointKernel.row, kernelSectionZero, dite_eq_right hy,
          hzero (t,y) (fun h => hy h.2)]
  · intro a b ha hab hb x y
    exact hUpperUniform hab Ω hΩ hBounded K hK (k ⟨(a, b), ⟨ha, hab, hb.le⟩⟩) x y
  · intro depth a b ha hab hb x y hInterior
    have hLower := (Classical.choose_spec (lowerWitness depth)).2
      Ω hΩ hBounded K hK k hChapmanEq
    have hBound := hLower a b ha hab hb.le x y hInterior
    simpa only [c_lower, wholeSpaceHeatKernelProfile] using hBound

end MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

end
