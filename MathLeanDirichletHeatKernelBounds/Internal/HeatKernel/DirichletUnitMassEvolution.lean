/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.ContinuousEndpointKernel
public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.DirichletEvolutionOperator
import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.DirichletEnergyEvolution
import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.DirichletEvaluationWeakSolution
import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.DirichletEvolutionMaximum
import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.DirichletEvolutionPositivity
import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.DirichletPointEvaluation

/-! The canonical unit-data path with actual closed endpoint evaluations. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

open Filter MeasureTheory Set Variational

/-- Evaluating the exact endpoint operators on one gives the masses of the
actual kernel section in either direction. -/
theorem ContinuousEndpointKernel.unit_evaluations_eq_section_masses
    {d : ℕ} {Ω : Set (Space d)}
    {P Q : Lp ℝ 2 (volume.restrict Ω) →L[ℝ] Lp ℝ 2 (volume.restrict Ω)}
    (k : ContinuousEndpointKernel Ω P Q)
    (hOne : MemLp (fun _ : Space d => (1 : ℝ)) 2 (volume.restrict Ω))
    (x y : Ω) :
    let g := hOne.toLp (fun _ : Space d => (1 : ℝ))
    k.forward x g = (∫ z in Ω, k.row x z) ∧
      k.backward y g = (∫ z in Ω, k.column y z) := by
  intro g
  have hIntegral (f : Space d → ℝ) :
      (∫ z in Ω, f z * g z) = ∫ z in Ω, f z := by
    apply integral_congr_ae
    filter_upwards [hOne.coeFn_toLp] with z hz
    change g z = 1 at hz
    rw [hz, mul_one]
  exact ⟨((k.row_data x).2.2 g).2.trans (hIntegral (k.row x)),
    ((k.column_data y).2.2 g).2.trans (hIntegral (k.column y))⟩

/-- For an available continuous evaluation of the closed canonical evolution,
constant-one initial data give a bounded weak path with that same terminal
value and its actual continuous L² trace. -/
theorem dirichlet_unit_mass_path_of_closed_evaluations
    {d : ℕ} (hd : 0 < d) {s lower upper a b : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hab : a < b)
    (Ω : Set (Space d)) (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (K : Kernel d) (hK : IsEllipticKernel s lower upper K)
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (hOne : MemLp (fun _ : Space d => (1 : ℝ)) 2 (volume.restrict Ω)) :
    let μ := (volume : Measure (Space d)).restrict Ω
    let H := Lp ℝ 2 μ
    let g := hOne.toLp (fun _ : Space d => (1 : ℝ))
    let S := Ioc a b ×ˢ Ω
    let E (t : ℝ) (ht : t ∈ Ioc a b) :=
      dirichlet_evolution_operator hd hs hs₁ Ω hΩ hΩb hK hlower hupper a t ht.1.le
    ∀ U : S → (H →L[ℝ] ℝ), Continuous U →
      (∀ (t : ℝ) (ht : t ∈ Ioc a b) (f : H), ∀ᵐ x ∂μ,
        ∀ hx : x ∈ Ω, U ⟨(t, x), ⟨ht, hx⟩⟩ f = (E t ht f) x) →
      ∃ (u : SpaceTime d → ℝ) (h : ℝ → H),
        IsWeakSolution s K (Ioo a b) Ω u 0 ∧ ContinuousOn u S ∧
        (∀ z, 0 ≤ u z ∧ u z ≤ 1) ∧
        ContinuousOn h (Icc a b) ∧ h a = g ∧
        (∀ t ∈ Ioc a b, ∃ hm : MemLp (fun x => u (t, x)) 2 μ,
          hm.toLp (fun x => u (t, x)) = h t) ∧
        ∀ (t : ℝ) (ht : t ∈ Ioc a b) (x : Ω),
          u (t, x.val) = U ⟨(t, x.val), ⟨ht, x.property⟩⟩ g := by
  classical
  intro μ H g S E U hU hUE
  obtain ⟨_, h, _, _, hCont, hInitial, _, hEvolution, _, _⟩ :=
    dirichlet_energy_evolution_exists hd hs hs₁ hab Ω hΩ hΩb hK hlower hupper
      (fun _ => 1) hOne
  have hg : (g : Space d → ℝ) =ᵐ[μ] fun _ => 1 := hOne.coeFn_toLp
  have hgPos : 0 ≤ᵐ[μ] (g : Space d → ℝ) := by
    filter_upwards [hg] with x hx
    change 0 ≤ g x
    rw [hx]
    exact zero_le_one
  have hgUpper : ∀ᵐ x ∂μ, g x ≤ 1 := by
    filter_upwards [hg] with x hx
    exact hx.le
  obtain ⟨u, hWeak, hOutside, hValue⟩ :=
    dirichlet_continuous_evaluation_weak_solution_exists hd hs hs₁ hab Ω hΩ hΩb
      hK hlower hupper U hU hUE g
  have huCont : ContinuousOn u S := by
    rw [continuousOn_iff_continuous_domRestrict]
    convert hU.clm_apply (continuous_const : Continuous fun _ : S => g) using 1
    funext z
    exact hValue z
  have hEval (t : ℝ) (ht : t ∈ Ioc a b) :
      (fun x => u (t, x)) =ᵐ[μ] (E t ht g : Space d → ℝ) := by
    filter_upwards [ae_restrict_mem hΩ.measurableSet, hUE t ht g] with x hx hEval
    exact (hValue ⟨(t, x), ⟨ht, hx⟩⟩).trans (hEval hx)
  refine ⟨u, h, hWeak, huCont, ?_, hCont, hInitial, ?_, ?_⟩
  · intro z
    rcases z with ⟨t, x⟩
    by_cases hz : (t, x) ∈ S
    · have ht : t ∈ Ioc a b := hz.1
      have hx : x ∈ Ω := hz.2
      have ht' := Ioc_subset_Icc_self ht
      have hPos := dirichlet_evolution_nonnegative hd hs hs₁ hab Ω hΩ hΩb
        hK hlower hupper g hgPos t ht'
      have hUpper := dirichlet_evolution_operator_le_const hd hs hs₁ hab Ω hΩ hΩb
        hK hlower hupper g 1 zero_le_one hgUpper t ht'
      have hCont' : ContinuousOn (fun x => u (t, x)) Ω :=
        huCont.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hy => ⟨ht, hy⟩)
      have hPos' : (fun _ : Space d => (0 : ℝ)) ≤ᵐ[μ] (fun x => u (t, x)) := by
        filter_upwards [hEval t ht, hPos] with y hEq hLe
        exact hLe.trans_eq hEq.symm
      have hUpper' : (fun x => u (t, x)) ≤ᵐ[μ] (fun _ => (1 : ℝ)) := by
        filter_upwards [hEval t ht, hUpper] with y hEq hLe
        exact hEq.le.trans hLe
      exact ⟨leOn_of_ae_le_continuousOn volume hΩ continuousOn_const hCont' hPos' x hx,
        leOn_of_ae_le_continuousOn volume hΩ hCont' continuousOn_const hUpper' x hx⟩
    · rw [hOutside (t, x) hz]
      exact ⟨le_rfl, zero_le_one⟩
  · intro t ht
    have hSlice : (fun x => u (t, x)) =ᵐ[μ] (h t : Space d → ℝ) := by
      rw [hEvolution t (Ioc_subset_Icc_self ht)]
      exact hEval t ht
    let hm := Lp.memLp (h t)
    let hm' := hm.ae_eq hSlice.symm
    exact ⟨hm', (MemLp.toLp_congr hm' hm hSlice).trans (Lp.toLp_coeFn (h t) hm)⟩
  · intro t ht x
    exact hValue ⟨(t, x.val), ⟨ht, x.property⟩⟩

end MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

end
