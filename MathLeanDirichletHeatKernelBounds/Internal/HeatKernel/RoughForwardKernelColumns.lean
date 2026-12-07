/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.ContinuousEndpointKernel
public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.DirichletAdjointComposition
public import MathLeanDirichletHeatKernelBounds.Interface.Definitions
import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.DirichletEvaluationWeakSolution
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.WeakSolutionTransport

/-! Positive-time weak sections of forward columns on bounded open domains. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

open Filter MeasureTheory Set
open scoped ENNReal

/-- Continuous evaluations on each half-open time slab, with every spatial
section representing the actual Dirichlet evolution on every L² load.
The kernel is quantified independently of the slab, so the same provider
applies to the original kernel and to its time reversals. -/
abbrev has_dirichlet_evolution_evaluations
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1)
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (Ω : Set (Space d)) (hΩ : IsOpen Ω) (hBounded : Bornology.IsBounded Ω) : Prop :=
  ∀ (a b : ℝ), a < b →
    ∀ (K : Kernel d) (hK : IsEllipticKernel s lower upper K),
      ∃ ev : (Ioc a b ×ˢ Ω) → (Lp ℝ 2 (volume.restrict Ω) →L[ℝ] ℝ),
        Continuous ev ∧
          ∀ (t : ℝ) (ht : t ∈ Ioc a b) (g : Lp ℝ 2 (volume.restrict Ω)),
            ∀ᵐ x ∂volume.restrict Ω, ∀ hx : x ∈ Ω,
              ev ⟨(t, x), ⟨ht, hx⟩⟩ g =
                dirichlet_evolution_operator hd hs hs₁ Ω hΩ hBounded hK hlower hupper
                  a t ht.1.le g x

/-- With the initial point fixed, the same pointwise endpoint family gives a
continuous forward column on every positive strip. Its actual homogeneous
L² loading at a split time is the column of the earlier transition. -/
theorem dirichlet_rough_forward_kernel_columns_with_sections_exist
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1)
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (Ω : Set (Space d)) (hΩ : IsOpen Ω) (hBounded : Bornology.IsBounded Ω)
    (K : Kernel d) (hK : IsEllipticKernel s lower upper K)
    (hEvaluations : has_dirichlet_evolution_evaluations hd hs hs₁ hlower hupper Ω hΩ hBounded) :
    let S : Set (ℝ × ℝ) := {ab | 0 ≤ ab.1 ∧ ab.1 < ab.2 ∧ ab.2 ≤ 1}
    let P (ab : S) := dirichlet_evolution_operator hd hs hs₁ Ω hΩ hBounded hK hlower hupper
      ab.val.1 ab.val.2 ab.property.2.1.le
    let Q (ab : S) :=
      dirichlet_adjoint_evolution_operator hd hs hs₁ Ω hΩ hBounded hK hlower hupper
        ab.val.1 ab.val.2 ab.property.2.1.le
    ∀ (k : (ab : S) → ContinuousEndpointKernel Ω (P ab) (Q ab)),
      (∀ (a c b : ℝ) (ha : 0 ≤ a) (hac : a < c) (hcb : c < b) (hb : b ≤ 1) (x y : Ω),
        let ac : S := ⟨(a, c), ⟨ha, hac, hcb.le.trans hb⟩⟩
        let cb : S := ⟨(c, b), ⟨ha.trans hac.le, hcb, hb⟩⟩
        let ab : S := ⟨(a, b), ⟨ha, hac.trans hcb, hb⟩⟩
        (k ab).density (x, y) = ∫ z in Ω, (k cb).row x z * (k ac).column y z) →
      ∀ (a b : ℝ) (ha : 0 ≤ a) (_hab : a < b) (hb : b ≤ 1) (y : Ω),
        ∃ w : SpaceTime d → ℝ,
          (∀ t, ∀ ht : t ∈ Ioc a b, ∀ x : Ω,
            w (t, x.val) = (k ⟨(a, t), ⟨ha, ht.1, ht.2.trans hb⟩⟩).density (x, y)) ∧
          (∀ z, z ∉ Ioc a b ×ˢ Ω → w z = 0) ∧
          ∀ ε ∈ Ioo a b,
            IsWeakSolution s K (Ioo ε b) Ω w 0 ∧
              ContinuousOn w (Ioc ε b ×ˢ Ω) ∧
              ∃ g : Lp ℝ 2 (volume.restrict Ω),
                (∀ᵐ x ∂volume.restrict Ω, 0 ≤ g x) ∧
                ∀ t, ∀ ht : t ∈ Ioo ε b,
                  (fun x => w (t, x)) =ᵐ[volume.restrict Ω]
                    (dirichlet_evolution_operator hd hs hs₁ Ω hΩ hBounded hK hlower hupper
                      ε t ht.1.le g : Space d → ℝ) := by
  intro S P Q k hComp a b ha hab hb y
  classical
  let μ := (volume : Measure (Space d)).restrict Ω
  let H := Lp ℝ 2 μ
  let I := Ioc a b
  let w (z : SpaceTime d) :=
    if hz : z ∈ I ×ˢ Ω then
      (k ⟨(a, z.1), ⟨ha, hz.1.1, hz.1.2.trans hb⟩⟩).density (⟨z.2, hz.2⟩, y)
    else 0
  have hwZero (z : SpaceTime d) (hz : z ∉ I ×ˢ Ω) : w z = 0 := dite_eq_right hz
  refine ⟨w, (fun t ht x => dite_eq_left ⟨ht, x.property⟩), hwZero, ?_⟩
  intro ε hε
  let J := Ioc ε b
  let D := J ×ˢ Ω
  let aε : S := ⟨(a, ε), ⟨ha, hε.1, hε.2.le.trans hb⟩⟩
  let hg : MemLp ((k aε).column y) 2 μ := ((k aε).column_data y).1
  let g : H := hg.toLp ((k aε).column y)
  obtain ⟨ev, he, heSec⟩ := hEvaluations ε b hε.2 K hK
  obtain ⟨v, hv, hvZero, hvEval⟩ := dirichlet_continuous_evaluation_weak_solution_exists
    hd hs hs₁ hε.2 Ω hΩ hBounded hK hlower hupper ev he heSec g
  have hwv (z : SpaceTime d) (hz : z ∈ D) : w z = v z := by
    let x : Ω := ⟨z.2, hz.2⟩
    let abₜ : S := ⟨(a, z.1), ⟨ha, hε.1.trans hz.1.1, hz.1.2.trans hb⟩⟩
    let εt : S := ⟨(ε, z.1), ⟨ha.trans hε.1.le, hz.1.1, hz.1.2.trans hb⟩⟩
    have hbz : z.1 ≤ 1 := hz.1.2.trans hb
    have ht : z.1 ∈ I := ⟨hε.1.trans hz.1.1, hz.1.2⟩
    have hEval : (k εt).forward x g = ev ⟨z, hz⟩ g := by
      have hEvCont : Continuous fun x' : Ω => ev ⟨(z.1, x'.val), ⟨hz.1, x'.property⟩⟩ g :=
        (he.comp ((continuous_const.prodMk continuous_subtypeVal).subtype_mk _)).clm_apply
          continuous_const
      apply continuous_spatial_values_eq_of_ae hΩ
        ((k εt).continuous_forward.clm_apply continuous_const) hEvCont _ x
      filter_upwards [(k εt).forward_ae g, heSec z.1 hz.1 g] with x' hForward hEval hxΩ
      exact ((hForward hxΩ).trans (hEval hxΩ).symm)
    calc
      w z = (k abₜ).density (x, y) := dite_eq_left ⟨ht, hz.2⟩
      _ = ∫ x' in Ω, (k εt).row x x' * (k aε).column y x' :=
        hComp a ε z.1 ha hε.1 hz.1.1 hbz x y
      _ = ∫ x' in Ω, (k εt).row x x' * g x' := by
        apply integral_congr_ae
        filter_upwards [hg.coeFn_toLp] with x' hx'
        change g x' = (k aε).column y x' at hx'
        rw [hx']
      _ = (k εt).forward x g := (((k εt).row_data x).2.2 g).2.symm
      _ = ev ⟨z, hz⟩ g := hEval
      _ = v z := (hvEval ⟨z, hz⟩).symm
  refine ⟨?_, ?_, g, ?_, ?_⟩
  · refine IsWeakSolution.congr_ae s K (Ioo ε b) Ω v w 0 0 hv ?_ EventuallyEq.rfl
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod
      (MeasurableSet.univ : MeasurableSet (univ : Set (Space d))))] with z hz
    by_cases hZ : z.2 ∈ Ω
    · exact (hwv z ⟨Ioo_subset_Ioc_self hz.1, hZ⟩).symm
    · exact (hvZero z (fun hz' => hZ hz'.2)).trans (hwZero z (fun hz' => hZ hz'.2)).symm
  · apply continuousOn_iff_continuous_domRestrict.mpr
    exact (he.clm_apply continuous_const).congr
      (fun z => (hvEval z).symm.trans (hwv z.val z.property).symm)
  · filter_upwards [hg.coeFn_toLp] with x hx
    change g x = (k aε).column y x at hx
    rw [hx]
    by_cases hxΩ : x ∈ Ω
    · rw [ContinuousEndpointKernel.column, kernelSectionZero_of_mem _ hxΩ]
      exact (k aε).nonnegative (⟨x, hxΩ⟩, y)
    · change 0 ≤ (if h : x ∈ Ω then (k aε).density (⟨x, h⟩, y) else 0)
      rw [dite_eq_right hxΩ]
  · intro t ht
    have ht' : t ∈ Ioc ε b := Ioo_subset_Ioc_self ht
    filter_upwards [heSec t ht' g, ae_restrict_mem hΩ.measurableSet] with x hx hxΩ
    let z : D := ⟨(t, x), ⟨ht', hxΩ⟩⟩
    exact ((hwv z.val z.property).trans (hvEval z)).trans (hx hxΩ)

end MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

end
