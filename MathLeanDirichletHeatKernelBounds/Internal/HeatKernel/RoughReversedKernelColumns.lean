/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.RoughForwardKernelColumns
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.KernelScaling
import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.DirichletReversedKernelColumns
import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.DirichletEvaluationWeakSolution
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.WeakSolutionTransport
import Mathlib.Tactic.Ring

/-! Positive-time weak sections of fixed-terminal reflected columns on bounded open domains. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

open Filter MeasureTheory Set
open scoped ENNReal

/-- With the original terminal time and the observation point fixed,
the transposed transition kernel solves the actual reflected equation
on every positive elapsed-time strip, and is continuous through its top. -/
theorem dirichlet_rough_reversed_kernel_columns_with_sections_exist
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
      ∀ (b : ℝ) (_hb0 : 0 < b) (hb : b ≤ 1) (x : Ω), ∃ w : SpaceTime d → ℝ,
        (∀ t, ∀ ht : t ∈ Ioc (0 : ℝ) b, ∀ y : Ω,
          w (t, y.val) = (k ⟨(b - t, b), ⟨sub_nonneg.mpr ht.2,
            sub_lt_self b ht.1, hb⟩⟩).density (x, y)) ∧
        (∀ z, z ∉ Ioc (0 : ℝ) b ×ˢ Ω → w z = 0) ∧
        ∀ ε ∈ Ioo (0 : ℝ) b,
          IsWeakSolution s (reverseKernel 0 b K) (Ioo ε b) Ω w 0 ∧
            ContinuousOn w (Ioc ε b ×ˢ Ω) ∧
            ∃ g : Lp ℝ 2 (volume.restrict Ω),
              (∀ᵐ y ∂volume.restrict Ω, 0 ≤ g y) ∧
              ∀ t, ∀ ht : t ∈ Ioo ε b, (fun y => w (t, y)) =ᵐ[volume.restrict Ω]
                (dirichlet_evolution_operator hd hs hs₁ Ω hΩ hBounded
                  (IsEllipticKernel.reverse hK 0 b) hlower hupper ε t ht.1.le g : Space d → ℝ) := by
  intro S P Q k hComp b hb0 hb x
  classical
  let μ := (volume : Measure (Space d)).restrict Ω
  let H := Lp ℝ 2 μ
  let I := Ioc (0 : ℝ) b
  let Kᵣ := reverseKernel 0 b K
  have hKᵣ : IsEllipticKernel s lower upper Kᵣ := IsEllipticKernel.reverse hK 0 b
  let w (z : SpaceTime d) :=
    if hz : z ∈ I ×ˢ Ω then
      (k ⟨(b - z.1, b), ⟨sub_nonneg.mpr hz.1.2,
        sub_lt_self b hz.1.1, hb⟩⟩).density (x, ⟨z.2, hz.2⟩)
    else 0
  have hwZero (z : SpaceTime d) (hz : z ∉ I ×ˢ Ω) : w z = 0 := dite_eq_right hz
  refine ⟨w, (fun t ht y => dite_eq_left ⟨ht, y.property⟩), hwZero, ?_⟩
  intro ε hε
  let J := Ioc ε b
  let D := J ×ˢ Ω
  let c := b - ε
  have hcb : c < b := sub_lt_self b hε.1
  let cb : S := ⟨(c, b), ⟨sub_nonneg.mpr hε.2.le, hcb, hb⟩⟩
  let hg : MemLp ((k cb).row x) 2 μ := ((k cb).row_data x).1
  let g : H := hg.toLp ((k cb).row x)
  obtain ⟨ev, he, heSec⟩ := hEvaluations ε b hε.2 Kᵣ hKᵣ
  obtain ⟨v, hv, hvZero, hvEval⟩ := dirichlet_continuous_evaluation_weak_solution_exists
    hd hs hs₁ hε.2 Ω hΩ hBounded hKᵣ hlower hupper ev he heSec g
  have hwv (z : SpaceTime d) (hz : z ∈ D) : w z = v z := by
    let a := b - z.1
    have ha : 0 ≤ a := sub_nonneg.mpr hz.1.2
    have hac : a < c := sub_lt_sub_left hz.1.1 b
    let ac : S := ⟨(a, c), ⟨ha, hac, hcb.le.trans hb⟩⟩
    let ab : S := ⟨(a, b), ⟨ha, hac.trans hcb, hb⟩⟩
    let y : Ω := ⟨z.2, hz.2⟩
    have ht : z.1 ∈ I := ⟨hε.1.trans hz.1.1, hz.1.2⟩
    let E := dirichlet_evolution_operator hd hs hs₁ Ω hΩ hBounded hKᵣ hlower hupper
    have hShift : Q ac g = E ε z.1 hz.1.1.le g := by
      have h := dirichlet_adjoint_evolution_eq_elapsed hd hs hs₁ hac Ω hΩ hBounded
        hK hlower hupper (b := b) g
      have h₁ : b - c = ε := by dsimp [c]; ring
      have h₂ : b - a = z.1 := by dsimp [a]; ring
      simpa only [h₁, h₂] using h
    have hEval : (k ac).backward y g = ev ⟨z, hz⟩ g := by
      have hEvCont : Continuous fun y : Ω => ev ⟨(z.1, y.val), ⟨hz.1, y.property⟩⟩ g :=
        (he.comp ((continuous_const.prodMk continuous_subtypeVal).subtype_mk _)).clm_apply
          continuous_const
      apply continuous_spatial_values_eq_of_ae hΩ
        ((k ac).continuous_backward.clm_apply continuous_const) hEvCont _ y
      filter_upwards [(k ac).backward_ae g, heSec z.1 hz.1 g] with y' hy' hv' hyΩ
      exact ((hy' hyΩ).trans (congrArg (fun f : H => f y') hShift)).trans (hv' hyΩ).symm
    calc
      w z = (k ab).density (x, y) := dite_eq_left ⟨ht, hz.2⟩
      _ = ∫ y' in Ω, (k cb).row x y' * (k ac).column y y' := hComp a c b ha hac hcb hb x y
      _ = ∫ y' in Ω, (k ac).column y y' * g y' := by
        apply integral_congr_ae
        filter_upwards [hg.coeFn_toLp] with y' hy'
        change g y' = (k cb).row x y' at hy'
        rw [hy', mul_comm]
      _ = (k ac).backward y g := (((k ac).column_data y).2.2 g).2.symm
      _ = ev ⟨z, hz⟩ g := hEval
      _ = v z := (hvEval ⟨z, hz⟩).symm
  refine ⟨?_, ?_, g, ?_, ?_⟩
  · refine IsWeakSolution.congr_ae s Kᵣ (Ioo ε b) Ω v w 0 0 hv ?_ EventuallyEq.rfl
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod
      (MeasurableSet.univ : MeasurableSet (univ : Set (Space d))))] with z hz
    by_cases hZ : z.2 ∈ Ω
    · exact (hwv z ⟨Ioo_subset_Ioc_self hz.1, hZ⟩).symm
    · exact (hvZero z (fun hz' => hZ hz'.2)).trans (hwZero z (fun hz' => hZ hz'.2)).symm
  · apply continuousOn_iff_continuous_domRestrict.mpr
    exact (he.clm_apply continuous_const).congr
      (fun z => (hvEval z).symm.trans (hwv z.val z.property).symm)
  · filter_upwards [hg.coeFn_toLp] with y hy
    change g y = (k cb).row x y at hy
    rw [hy]
    by_cases hyΩ : y ∈ Ω
    · rw [ContinuousEndpointKernel.row, kernelSectionZero_of_mem _ hyΩ]
      exact (k cb).nonnegative _
    · change 0 ≤ (if h : y ∈ Ω then (k cb).density (x, ⟨y, h⟩) else 0)
      rw [dite_eq_right hyΩ]
  · intro t ht
    have ht' : t ∈ Ioc ε b := Ioo_subset_Ioc_self ht
    filter_upwards [heSec t ht' g, ae_restrict_mem hΩ.measurableSet] with y hy hyΩ
    let z : D := ⟨(t, y), ⟨ht', hyΩ⟩⟩
    exact ((hwv z.val z.property).trans (hvEval z)).trans (hy hyΩ)

end MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

end
