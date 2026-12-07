/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.DirichletTransitionKernels
import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.DirichletFittedKernelCharts
import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.DirichletClosedEvolutionFamily
import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.DirichletEvaluationWeakSolution
import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.EvolutionTimeTranslate
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.WeakSolutionTransport

/-! The kernel row with the original terminal time fixed solves the reflected equation. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

open Filter MeasureTheory Set Variational
open scoped ENNReal

/-- The adjoint on an earlier physical interval is the same energy
evolution after translating to the elapsed-time clock of a fixed end. -/
theorem dirichlet_adjoint_evolution_eq_elapsed
    {d : ℕ} (hd : 0 < d) {s lower upper a c b : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hac : a < c)
    (Ω : Set (Space d)) (hΩ : IsOpen Ω) (hBounded : Bornology.IsBounded Ω)
    {K : Kernel d} (hK : IsEllipticKernel s lower upper K)
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (g : Lp ℝ 2 (volume.restrict Ω)) :
    dirichlet_adjoint_evolution_operator hd hs hs₁ Ω hΩ hBounded hK hlower hupper
        a c hac.le g =
      dirichlet_evolution_operator hd hs hs₁ Ω hΩ hBounded (IsEllipticKernel.reverse hK 0 b)
        hlower hupper (b - c) (b - a) (sub_le_sub_left hac.le b) g := by
  let δ := b - c - a
  let T := energyTriple hd s hs hs₁ Ω hΩ
  let A := kernelEnergyForm hd hs hs₁ Ω hΩ hBounded (IsEllipticKernel.reverse hK a c) hlower hupper
  let B := kernelEnergyForm hd hs hs₁ Ω hΩ hBounded (IsEllipticKernel.reverse hK 0 b) hlower hupper
  have hF (t : ℝ) (v w : HsZero d s Ω) : B.form (t + δ) v w = A.form t v w := by
    have hKTime : reverseKernel 0 b K (t + δ) = reverseKernel a c K t := by
      unfold reverseKernel
      rw [show (0 : ℝ) + b - (t + δ) = a + c - t by dsimp [δ]; ring]
    calc
      _ = energyForm (reverseKernel 0 b K) (t + δ)
          (Hs.toL2 s (v : Hs d s)) (Hs.toL2 s (w : Hs d s)) :=
        kernelEnergyForm_apply hd hs hs₁ Ω hΩ hBounded (IsEllipticKernel.reverse hK 0 b)
          hlower hupper (t + δ) v w
      _ = energyForm (reverseKernel a c K) t
          (Hs.toL2 s (v : Hs d s)) (Hs.toL2 s (w : Hs d s)) := by
        unfold energyForm
        rw [hKTime]
      _ = _ := (kernelEnergyForm_apply hd hs hs₁ Ω hΩ hBounded
        (IsEllipticKernel.reverse hK a c) hlower hupper t v w).symm
  have hNonneg (t : ℝ) (v : HsZero d s Ω) : 0 ≤ B.form t v v := by
    have h := kernelEnergyForm_apply hd hs hs₁ Ω hΩ hBounded
      (IsEllipticKernel.reverse hK 0 b) hlower hupper t v v
    change B.form t v v = _ at h
    rw [h]
    unfold energyForm
    refine mul_nonneg (by norm_num) (integral_nonneg fun _ => integral_nonneg fun _ => ?_)
    rw [← sq]
    exact mul_nonneg (sq_nonneg _) ENNReal.toReal_nonneg
  have hEq := evolution_time_translate T A B hac δ hF hNonneg g
  have hA : a + δ = b - c := by dsimp [δ]; ring
  have hC : c + δ = b - a := by dsimp [δ]; ring
  change evolution T A a c hac.le g =
    evolution T B (b - c) (b - a) (sub_le_sub_left hac.le b) g
  simpa only [hA, hC] using hEq.symm

/-- With the original terminal time and the observation point fixed,
the transposed transition kernel solves the actual reflected equation
on every positive elapsed-time strip, and is continuous through its top. -/
theorem dirichlet_reversed_kernel_columns_with_sections_exist
    {d : ℕ} (hd : 0 < d) {s α σ lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hα : 0 < α) (hαs : α < s) (hσ : 0 < σ) (hσs : σ < s)
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (Ω Ω' : Set (Space d)) (hΩ : IsC1AlphaDomain α Ω) (hBounded : Bornology.IsBounded Ω)
    (hΩ' : IsOpen Ω') (hSub : Ω ⊆ Ω')
    (K : Kernel d) (hK : IsEllipticKernel s lower upper K)
    (hKH : IsHolderKernelOn s σ upper (Ioo (0 : ℝ) 1 ×ˢ Ω') K) :
    let S : Set (ℝ × ℝ) := {ab | 0 ≤ ab.1 ∧ ab.1 < ab.2 ∧ ab.2 ≤ 1}
    let P (ab : S) := dirichlet_evolution_operator hd hs hs₁ Ω hΩ.1 hBounded hK hlower hupper
      ab.val.1 ab.val.2 ab.property.2.1.le
    let Q (ab : S) :=
      dirichlet_adjoint_evolution_operator hd hs hs₁ Ω hΩ.1 hBounded hK hlower hupper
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
                (dirichlet_evolution_operator hd hs hs₁ Ω hΩ.1 hBounded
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
  have hFit (z : SpaceTime d) (hz : z ∈ D) :=
    dirichlet_fitted_reflected_kernel_charts_exists hs hσ (hlower.le.trans hupper)
      hε.1.le hb 0 b (by simp) (by linarith only [hb, hε.1])
      Ω Ω' hΩ' hSub K hKH z hz
  obtain ⟨ev, he, heSec⟩ := dirichlet_closed_evolution_evaluations_exist hd hε.2 hs hs₁ hds
    hα hαs hσ hσs hlower hupper Ω hΩ hBounded Kᵣ hKᵣ (fun z hz => by
      obtain ⟨t, R, hR, W, hR₁, hTime, _, hHolder, hW, hZ, hSubW⟩ := hFit z hz
      exact ⟨t, R, hR, W, hR₁, hTime, hHolder, hW, hZ, hSubW⟩)
  obtain ⟨v, hv, hvZero, hvEval⟩ := dirichlet_continuous_evaluation_weak_solution_exists
    hd hs hs₁ hε.2 Ω hΩ.1 hBounded hKᵣ hlower hupper ev he heSec g
  have hwv (z : SpaceTime d) (hz : z ∈ D) : w z = v z := by
    let a := b - z.1
    have ha : 0 ≤ a := sub_nonneg.mpr hz.1.2
    have hac : a < c := sub_lt_sub_left hz.1.1 b
    let ac : S := ⟨(a, c), ⟨ha, hac, hcb.le.trans hb⟩⟩
    let ab : S := ⟨(a, b), ⟨ha, hac.trans hcb, hb⟩⟩
    let y : Ω := ⟨z.2, hz.2⟩
    have ht : z.1 ∈ I := ⟨hε.1.trans hz.1.1, hz.1.2⟩
    let E := dirichlet_evolution_operator hd hs hs₁ Ω hΩ.1 hBounded hKᵣ hlower hupper
    have hShift : Q ac g = E ε z.1 hz.1.1.le g := by
      have h := dirichlet_adjoint_evolution_eq_elapsed hd hs hs₁ hac Ω hΩ.1 hBounded
        hK hlower hupper (b := b) g
      have h₁ : b - c = ε := by dsimp [c]; ring
      have h₂ : b - a = z.1 := by dsimp [a]; ring
      simpa only [h₁, h₂] using h
    have hEval : (k ac).backward y g = ev ⟨z, hz⟩ g := by
      have hEvCont : Continuous fun y : Ω => ev ⟨(z.1, y.val), ⟨hz.1, y.property⟩⟩ g :=
        (he.comp ((continuous_const.prodMk continuous_subtypeVal).subtype_mk _)).clm_apply
          continuous_const
      apply continuous_spatial_values_eq_of_ae hΩ.1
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
    filter_upwards [heSec t ht' g, ae_restrict_mem hΩ.1.measurableSet] with y hy hyΩ
    let z : D := ⟨(t, y), ⟨ht', hyΩ⟩⟩
    exact ((hwv z.val z.property).trans (hvEval z)).trans (hy hyΩ)

/-- The reflected column is a continuous weak solution after any
positive elapsed time. -/
theorem dirichlet_reversed_kernel_columns_exist
    {d : ℕ} (hd : 0 < d) {s α σ lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hα : 0 < α) (hαs : α < s) (hσ : 0 < σ) (hσs : σ < s)
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (Ω Ω' : Set (Space d)) (hΩ : IsC1AlphaDomain α Ω) (hBounded : Bornology.IsBounded Ω)
    (hΩ' : IsOpen Ω') (hSub : Ω ⊆ Ω')
    (K : Kernel d) (hK : IsEllipticKernel s lower upper K)
    (hKH : IsHolderKernelOn s σ upper (Ioo (0 : ℝ) 1 ×ˢ Ω') K) :
    let S : Set (ℝ × ℝ) := {ab | 0 ≤ ab.1 ∧ ab.1 < ab.2 ∧ ab.2 ≤ 1}
    let P (ab : S) := dirichlet_evolution_operator hd hs hs₁ Ω hΩ.1 hBounded hK hlower hupper
      ab.val.1 ab.val.2 ab.property.2.1.le
    let Q (ab : S) :=
      dirichlet_adjoint_evolution_operator hd hs hs₁ Ω hΩ.1 hBounded hK hlower hupper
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
            ContinuousOn w (Ioc ε b ×ˢ Ω) := by
  intro S P Q k hComp b hb0 hb x
  obtain ⟨w, hW, hZero, hStrip⟩ := dirichlet_reversed_kernel_columns_with_sections_exist
    hd hs hs₁ hds hα hαs hσ hσs hlower hupper Ω Ω' hΩ hBounded hΩ' hSub
    K hK hKH k hComp b hb0 hb x
  exact ⟨w, hW, hZero, fun ε hε => ⟨(hStrip ε hε).1, (hStrip ε hε).2.1⟩⟩

end MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

end
