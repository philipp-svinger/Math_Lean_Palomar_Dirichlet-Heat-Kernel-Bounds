/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.BoundedOpenEvaluations
import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.DirichletEvaluationWeakSolution
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.WeakSolutionTransport

/-! Continuous representatives of the actual evolution on open time intervals. -/

@[expose] public section
noncomputable section
namespace MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

open Filter MeasureTheory Set Variational
open scoped Topology

/-- The space-time point evaluations represent the zero-exterior evolution with
its strong initial trace, on every bounded open domain and every finite interval. -/
theorem dirichlet_bounded_open_evolution_family_exists
    {d : ℕ} (hd : 0 < d) {s lower upper a b : ℝ} (hab : a < b)
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (Ω : Set (Space d)) (hΩ : IsOpen Ω) (hΩBounded : Bornology.IsBounded Ω)
    (K : Kernel d) (hK : IsEllipticKernel s lower upper K) :
    let μ := (volume : Measure (Space d)).restrict Ω
    let H := Lp ℝ 2 μ
    let Q := Ioo a b ×ˢ Ω
    ∃ U : H → SpaceTime d → ℝ,
      (∀ g, IsWeakSolution s K (Ioo a b) Ω (U g) 0 ∧ (∀ z, z ∉ Q → U g z = 0) ∧
        (∀ D : Set (Space d), D ⊆ Ω →
          Tendsto (fun t => eLpNorm (fun x => U g (t, x) - g x) 2 (volume.restrict D))
            (𝓝[>] a) (𝓝 0)) ∧
        ContinuousOn (U g) Q ∧
        ∀ (t : ℝ) (ht : t ∈ Ioo a b), (fun x => U g (t, x)) =ᵐ[μ]
          (dirichlet_evolution_operator hd hs hs₁ Ω hΩ hΩBounded hK hlower hupper
            a t ht.1.le g : Space d → ℝ)) ∧
      ∀ z ∈ Q, ∃ C : ℝ, 0 ≤ C ∧ ∀ g : H, ‖U g z‖ ≤ C * ‖g‖ := by
  classical
  intro μ H Q
  have provider := bounded_open_dirichlet_evaluations_exist hd hs hs₁ hds hlower hupper Ω hΩ
    hΩBounded
  obtain ⟨ev, he, heSec⟩ := provider a b hab K hK
  let S := Ioc a b ×ˢ Ω
  let incl (z : Q) : S := ⟨z.val, ⟨⟨z.property.1.1, z.property.1.2.le⟩, z.property.2⟩⟩
  have hIncl : Continuous incl := continuous_subtypeVal.subtype_mk _
  let U (g : H) (z : SpaceTime d) := if hz : z ∈ Q then ev (incl ⟨z,hz⟩) g else 0
  have hQ : MeasurableSet Q := measurableSet_Ioo.prod hΩ.measurableSet
  have hUC (g : H) : Continuous fun z : Q => ev (incl z) g :=
    (he.comp hIncl).clm_apply continuous_const
  have hSection (g : H) (t : ℝ) (ht : t ∈ Ioo a b) :
      (fun x => U g (t,x)) =ᵐ[μ]
        (dirichlet_evolution_operator hd hs hs₁ Ω hΩ hΩBounded hK hlower hupper a t ht.1.le g :
          Space d → ℝ) := by
    filter_upwards [heSec t ⟨ht.1, ht.2.le⟩ g, ae_restrict_mem hΩ.measurableSet] with x heq hx
    exact (dite_eq_left (show (t,x) ∈ Q from ⟨ht,hx⟩)).trans (heq hx)
  have hUZero (g : H) (z : SpaceTime d) (hz : z ∉ Q) : U g z = 0 := dite_eq_right hz
  refine ⟨U, ?_, ?_⟩
  · intro g
    have hg : MemLp (g : Space d → ℝ) 2 μ := Lp.memLp g
    obtain ⟨u, h, hu, hZero, _, _, hSections, hEvolution, _, hInit⟩ :=
      dirichlet_energy_evolution_exists hd hs hs₁ hab Ω hΩ hΩBounded hK hlower hupper g hg
    rw [Lp.toLp_coeFn g hg] at hEvolution
    have hAt (t : ℝ) (ht : t ∈ Ioo a b) :
        (fun x => u (t,x)) =ᵐ[μ] (fun x => U g (t,x)) := by
      obtain ⟨hm, heq⟩ := hSections t ⟨ht.1.le, ht.2.le⟩
      have h := hm.coeFn_toLp.symm
      rw [heq, hEvolution t ⟨ht.1.le,ht.2.le⟩] at h
      exact h.trans (hSection g t ht).symm
    have hMeas : Measurable (U g) := Measurable.dite (hUC g).measurable measurable_const hQ
    have hAll : u =ᵐ[volume.restrict (Ioo a b ×ˢ (univ : Set (Space d)))] U g := by
      apply spacetime_ae_eq_of_ae_spatial_sections hu.2.2.2.1 hMeas.aestronglyMeasurable
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      rw [Measure.restrict_univ]
      filter_upwards [ae_imp_of_ae_restrict (hAt t ht)] with x h
      by_cases hx : x ∈ Ω
      · exact h hx
      · exact (hZero t x hx).trans (hUZero g (t,x) (fun h => hx h.2)).symm
    refine ⟨IsWeakSolution.congr_ae s K _ Ω u (U g) 0 0 hu hAll EventuallyEq.rfl, hUZero g,
      ?_, ?_, hSection g⟩
    · intro D hD
      refine (hInit D hD).congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hab] with t ht
      apply eLpNorm_congr_ae
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hD (hAt t ht)] with x hx
      rw [hx]
    · apply continuousOn_iff_continuous_domRestrict.mpr
      simpa only [Set.domRestrict_def, U, dite_eq_left (Subtype.property _)] using hUC g
  · intro z hz
    refine ⟨‖ev (incl ⟨z,hz⟩)‖, norm_nonneg _, ?_⟩
    intro g
    simpa only [U, dite_eq_left hz] using (ev (incl ⟨z,hz⟩)).le_opNorm g

end MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

end
