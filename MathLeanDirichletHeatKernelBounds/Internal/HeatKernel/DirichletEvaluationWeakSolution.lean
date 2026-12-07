/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.DirichletEvolutionOperator
import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.DirichletEnergyEvolution
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.MeasureBasics
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.WeakSolutionTransport

/-! Closed continuous evaluations represent the same physical weak solution. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

open Filter MeasureTheory Set

/-- Slice equality of two a.e.-measurable functions gives equality for the
product restriction. Use measurable representatives before applying Fubini. -/
theorem spacetime_ae_eq_of_ae_spatial_sections
    {d : ℕ} {I : Set ℝ} {D : Set (Space d)} {u v : SpaceTime d → ℝ}
    (hu : AEStronglyMeasurable u (volume.restrict (I ×ˢ D)))
    (hv : AEStronglyMeasurable v (volume.restrict (I ×ˢ D)))
    (hSec : ∀ᵐ t ∂volume.restrict I,
      (fun x => u (t, x)) =ᵐ[volume.restrict D] (fun x => v (t, x))) :
    u =ᵐ[volume.restrict (I ×ˢ D)] v := by
  let u' := hu.mk u
  let v' := hv.mk v
  have hu' : u =ᵐ[volume.restrict (I ×ˢ D)] u' := hu.ae_eq_mk
  have hv' : v =ᵐ[volume.restrict (I ×ˢ D)] v' := hv.ae_eq_mk
  suffices h : u' =ᵐ[volume.restrict (I ×ˢ D)] v' from hu'.trans (h.trans hv'.symm)
  rw [spacetime_restrict_eq_prod]
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun hu.measurable_mk hv.measurable_mk)).mpr
  filter_upwards [ae_slices_of_ae_spacetime_restrict hu', ae_slices_of_ae_spacetime_restrict hv',
    hSec] with t ht ht' htEq
  filter_upwards [ht, ht', htEq] with x hx hx' hxy
  exact hx.symm.trans (hxy.trans hx')

/-- Continuous evaluations agreeing with every actual closed energy section
give a public homogeneous representative with literal exterior zero. -/
theorem dirichlet_continuous_evaluation_weak_solution_exists
    {d : ℕ} (hd : 0 < d) {s lower upper a b : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hab : a < b)
    (Ω : Set (Space d)) (hΩ : IsOpen Ω) (hBounded : Bornology.IsBounded Ω)
    {K : Kernel d} (hK : IsEllipticKernel s lower upper K)
    (hlower : 0 < lower) (hupper : lower ≤ upper) :
    let μ := (volume : Measure (Space d)).restrict Ω
    let H := Lp ℝ 2 μ
    let S := Ioc a b ×ˢ Ω
    ∀ (ev : S → H →L[ℝ] ℝ), Continuous ev →
      (∀ (t : ℝ) (ht : t ∈ Ioc a b) (g : H), ∀ᵐ x ∂μ, ∀ hx : x ∈ Ω,
        ev ⟨(t, x), ⟨ht, hx⟩⟩ g =
          dirichlet_evolution_operator hd hs hs₁ Ω hΩ hBounded hK hlower hupper
            a t ht.1.le g x) →
      ∀ (g : H), ∃ v : SpaceTime d → ℝ,
        IsWeakSolution s K (Ioo a b) Ω v 0 ∧
        (∀ z, z ∉ S → v z = 0) ∧
        ∀ z : S, v z.val = ev z g := by
  intro μ H S ev hev hevSec g
  classical
  let I := Ioo a b
  let D := (univ : Set (Space d))
  let v (z : SpaceTime d) := if hz : z ∈ S then ev ⟨z, hz⟩ g else 0
  have hv : Measurable v :=
    Measurable.dite (hev.clm_apply continuous_const).measurable measurable_const
      (measurableSet_Ioc.prod hΩ.measurableSet)
  have hg := Lp.memLp g
  obtain ⟨u, h, hu, hZero, _, _, hSec, hEvo, _, _⟩ :=
    dirichlet_energy_evolution_exists hd hs hs₁ hab Ω hΩ hBounded hK hlower hupper
      (g : Space d → ℝ) hg
  rw [Lp.toLp_coeFn g hg] at hEvo
  have hFullEq : u =ᵐ[volume.restrict (I ×ˢ D)] v := by
    apply spacetime_ae_eq_of_ae_spatial_sections hu.2.2.2.1 hv.aestronglyMeasurable
    filter_upwards [ae_restrict_mem (measurableSet_Ioo : MeasurableSet I)] with t ht
    have htC : t ∈ Ioc a b := Ioo_subset_Ioc_self ht
    have htIcc : t ∈ Icc a b := Ioo_subset_Icc_self ht
    obtain ⟨hm, heq⟩ := hSec t htIcc
    have hPhys := hm.coeFn_toLp
    rw [heq, hEvo t htIcc] at hPhys
    have hEq : (fun x => u (t, x)) =ᵐ[μ] (fun x => v (t, x)) := by
      filter_upwards [hevSec t htC g, hPhys, ae_restrict_mem hΩ.measurableSet]
        with x hx hxu hxΩ
      change u (t, x) = (if hz : (t, x) ∈ S then ev ⟨(t, x), hz⟩ g else 0)
      rw [dite_eq_left (show (t, x) ∈ S from ⟨htC, hxΩ⟩)]
      exact hxu.symm.trans (hx hxΩ).symm
    have hIn := (ae_restrict_iff' hΩ.measurableSet).mp hEq
    rw [Measure.restrict_univ]
    filter_upwards [hIn] with x hx
    by_cases hX : x ∈ Ω
    · exact hx hX
    · have hz : (t, x) ∉ S := fun hz => hX hz.2
      have hvZero : v (t, x) = 0 := dite_eq_right hz
      exact (hZero t x hX).trans hvZero.symm
  exact ⟨v, IsWeakSolution.congr_ae s K I Ω u v 0 0 hu hFullEq EventuallyEq.rfl,
    fun z hz => dite_eq_right hz, fun z => dite_eq_left z.property⟩

end MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

end
