/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.DirichletTransitionKernels
import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.DirichletInitialDiracTightness
import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.DirichletTransitionMassClose
import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.DirichletRoughUpper
import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.BoundaryProfileFactors
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! Pointwise measure initial traces for the canonical Dirichlet transitions. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

open Filter MeasureTheory Metric Set
open scoped Topology

/-- The actual start-zero column and the reflected row have their Dirac
initial traces against continuous spatial tests. Both sections retain their
original zero exterior. -/
theorem dirichlet_transition_pointwise_initial_dirac
    {d : ℕ} (hd : 0 < d) {s α σ lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hα : 0 < α) (hαs : α < s) (hσ : 0 < σ) (hσs : σ < s)
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (Ω Ω' : Set (Space d)) (hΩ : IsC1AlphaDomain α Ω)
    (hΩb : Bornology.IsBounded Ω) (hΩ' : IsOpen Ω') (hSub : Ω ⊆ Ω')
    (K : Kernel d) (hK : IsEllipticKernel s lower upper K)
    (hKH : IsHolderKernelOn s σ upper (Ioo (0 : ℝ) 1 ×ˢ Ω') K) :
    let S : Set (ℝ × ℝ) := {ab | 0 ≤ ab.1 ∧ ab.1 < ab.2 ∧ ab.2 ≤ 1}
    let P (ab : S) := dirichlet_evolution_operator hd hs hs₁ Ω hΩ.1 hΩb hK hlower hupper
      ab.val.1 ab.val.2 ab.property.2.1.le
    let Q (ab : S) := dirichlet_adjoint_evolution_operator hd hs hs₁ Ω hΩ.1 hΩb hK hlower hupper
      ab.val.1 ab.val.2 ab.property.2.1.le
    ∀ k : (ab : S) → ContinuousEndpointKernel Ω (P ab) (Q ab),
      (∀ (y : Ω) (ψ : Space d → ℝ), Continuous ψ →
        let u (t : ℝ) : Space d → ℝ :=
          if ht : t ∈ Ioo (0 : ℝ) 1 then (k ⟨(0, t), ⟨le_rfl, ht.1, ht.2.le⟩⟩).column y
          else 0
        Tendsto (fun t => ∫ x, u t x * ψ x) (𝓝[>] (0 : ℝ)) (𝓝 (ψ y.val))) ∧
      (∀ (b : ℝ) (hb : b ∈ Ioo (0 : ℝ) 1) (x : Ω) (ψ : Space d → ℝ), Continuous ψ →
        let u (t : ℝ) : Space d → ℝ :=
          if ht : t ∈ Ioo (0 : ℝ) b then
            (k ⟨(b - t, b), ⟨sub_nonneg.mpr ht.2.le, sub_lt_self b ht.1, hb.2.le⟩⟩).row x
          else 0
        Tendsto (fun t => ∫ y, u t y * ψ y) (𝓝[>] (0 : ℝ)) (𝓝 (ψ x.val))) := by
  classical
  intro S P Q k
  obtain ⟨C, hC, hRough⟩ := dirichlet_endpoint_rough_upper_exists hd hs hs₁ hds
    hα hαs hσ hσs hlower hupper
  have hMassClose := dirichlet_transition_section_masses_close_exists hd hs hs₁ hds
    hα hαs hσ hσs hlower hupper Ω Ω' hΩ hΩb hΩ' hSub K hK hKH
  have hDirac (T : ℝ) (hT : 0 < T) (y : Space d) (u : ℝ → Space d → ℝ)
      (hMeas : ∀ t ∈ Ioo 0 T, AEStronglyMeasurable (u t) (volume.restrict Ω))
      (hUpper : ∀ t ∈ Ioo 0 T, ∀ x ∈ Ω,
        0 ≤ u t x ∧ u t x ≤ C * wholeSpaceHeatKernelProfile s t x y)
      (hMass : ∀ t ∈ Ioo 0 T, (∫ x in Ω, u t x) ≤ 1)
      (hZero : ∀ t ∈ Ioo 0 T, ∀ x ∉ Ω, u t x = 0)
      (hClose : ∃ δ A β : ℝ, 0 < δ ∧ 0 < A ∧ 0 < β ∧
        ∀ t ∈ Ioo 0 T, t < δ → |(∫ x in Ω, u t x) - 1| ≤ A * t ^ β)
      (ψ : Space d → ℝ) (hψ : Continuous ψ) :
      Tendsto (fun t => ∫ x, u t x * ψ x) (𝓝[>] (0 : ℝ)) (𝓝 (ψ y)) := by
    obtain ⟨δ, A, β, hδ, _, hβ, hClose⟩ := hClose
    have hVanish : Tendsto (fun t : ℝ => A * t ^ β) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hId : Tendsto (fun t : ℝ => t) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      have hA : Tendsto (fun _ : ℝ => A) (𝓝[>] (0 : ℝ)) (𝓝 A) := tendsto_const_nhds
      simpa only [mul_zero] using hA.mul (hId.rpow_const_nhds_zero hβ)
    have hLimit : Tendsto (fun t => ∫ x in Ω, u t x) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
      apply Metric.tendsto_nhds.mpr
      intro ε hε
      filter_upwards [Ioo_mem_nhdsGT hT, Ioo_mem_nhdsGT hδ,
        hVanish.eventually (eventually_lt_nhds hε)] with t ht htδ htSmall
      rw [Real.dist_eq]
      exact (hClose t ht htδ.2).trans_lt htSmall
    refine (tendsto_dirichlet_test_integral_of_mass_tendsto_one hd hs hT hC.le
      Ω hΩ.1.measurableSet hΩb y u hMeas hUpper hMass hLimit ψ hψ).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hT] with t ht
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    rw [hZero t ht x hx, zero_mul]
  constructor
  · intro y ψ hψ u
    refine hDirac (1 / 2) (by norm_num) y.val u ?_ ?_ ?_ ?_ ?_ ψ hψ
    · intro t ht
      have ht' : t ∈ Ioo (0 : ℝ) 1 := ⟨ht.1, ht.2.trans (by norm_num)⟩
      rw [show u t = _ from dite_eq_left ht']
      exact ((k ⟨(0, t), ⟨le_rfl, ht'.1, ht'.2.le⟩⟩).column_data y).1.aestronglyMeasurable
    · intro t ht x hx
      have ht' : t ∈ Ioo (0 : ℝ) 1 := ⟨ht.1, ht.2.trans (by norm_num)⟩
      let k₀ := k ⟨(0, t), ⟨le_rfl, ht'.1, ht'.2.le⟩⟩
      rw [show u t x = k₀.density (⟨x, hx⟩, y) from
        (congrFun (dite_eq_left ht') x).trans (kernelSectionZero_of_mem _ hx)]
      exact ⟨k₀.nonnegative _, by
        simpa only [sub_zero] using hRough le_rfl ht'.1 ht'.2 le_rfl Ω Ω' hΩ hΩb hΩ'
          hSub K hK hKH k₀ ⟨x, hx⟩ y⟩
    · intro t ht
      have ht' : t ∈ Ioo (0 : ℝ) 1 := ⟨ht.1, ht.2.trans (by norm_num)⟩
      rw [show u t = _ from dite_eq_left ht']
      exact ((k ⟨(0, t), ⟨le_rfl, ht'.1, ht'.2.le⟩⟩).column_data y).2.1
    · intro t ht x hx
      have ht' : t ∈ Ioo (0 : ℝ) 1 := ⟨ht.1, ht.2.trans (by norm_num)⟩
      rw [show u t = _ from dite_eq_left ht']
      exact dite_eq_right hx
    · obtain ⟨δ, A, β, hδ, hA, hβ, hEstimate⟩ := hMassClose y
      refine ⟨δ, A, β, hδ, hA, hβ, ?_⟩
      intro t ht htδ
      have ht' : t ∈ Ioo (0 : ℝ) 1 := ⟨ht.1, ht.2.trans (by norm_num)⟩
      rw [show u t = _ from dite_eq_left ht']
      simpa only [sub_zero] using
        (hEstimate le_rfl ht'.1 ht'.2.le (by simpa only [sub_zero] using htδ) (k ⟨(0, t),
          ⟨le_rfl, ht'.1, ht'.2.le⟩⟩)).2
  · intro b hb x ψ hψ u
    refine hDirac b hb.1 x.val u ?_ ?_ ?_ ?_ ?_ ψ hψ
    · intro t ht
      rw [show u t = _ from dite_eq_left ht]
      let k₀ := k ⟨(b - t, b), ⟨sub_nonneg.mpr ht.2.le, sub_lt_self b ht.1, hb.2.le⟩⟩
      exact (k₀.row_data x).1.aestronglyMeasurable
    · intro t ht y hy
      let k₀ := k ⟨(b - t, b), ⟨sub_nonneg.mpr ht.2.le, sub_lt_self b ht.1, hb.2.le⟩⟩
      rw [show u t y = k₀.density (x, ⟨y, hy⟩) from
        (congrFun (dite_eq_left ht) y).trans (kernelSectionZero_of_mem _ hy)]
      refine ⟨k₀.nonnegative _, ?_⟩
      rw [wholeSpaceHeatKernelProfile_symm hs ht.1]
      simpa only [sub_sub_cancel] using hRough (sub_nonneg.mpr ht.2.le)
        (sub_lt_self b ht.1) hb.2 le_rfl Ω Ω' hΩ hΩb hΩ' hSub K hK hKH k₀ x ⟨y, hy⟩
    · intro t ht
      rw [show u t = _ from dite_eq_left ht]
      exact ((k ⟨(b - t, b), ⟨sub_nonneg.mpr ht.2.le, sub_lt_self b ht.1, hb.2.le⟩⟩).row_data x).2.1
    · intro t ht y hy
      rw [show u t = _ from dite_eq_left ht]
      exact dite_eq_right hy
    · obtain ⟨δ, A, β, hδ, hA, hβ, hEstimate⟩ := hMassClose x
      refine ⟨δ, A, β, hδ, hA, hβ, ?_⟩
      intro t ht htδ
      rw [show u t = _ from dite_eq_left ht]
      simpa only [sub_sub_cancel] using
        (hEstimate (sub_nonneg.mpr ht.2.le) (sub_lt_self b ht.1) hb.2.le
          (by simpa only [sub_sub_cancel] using htδ) (k ⟨(b - t, b),
            ⟨sub_nonneg.mpr ht.2.le, sub_lt_self b ht.1, hb.2.le⟩⟩)).1

end MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

end
