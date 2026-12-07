/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.DirichletEvolutionOperator
import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.DirichletSharpLocalSmoothing
import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.DirichletEnergyEvolution
import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.DirichletPointEvaluation
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.MeasureBasics

/-! The structural L²-to-pointwise bound, valid also at the terminal time. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

open Filter MeasureTheory Metric Set
open Variational
open scoped ENNReal Topology

/-- The exact continuous evaluations of a homogeneous Dirichlet evolution
have the scale-sharp operator norm at every positive elapsed time. -/
theorem dirichlet_closed_point_evaluation_sharp_bound_exists
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hlower : 0 < lower) (hupper : lower ≤ upper) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (a b : ℝ), a < b →
      ∀ (Ω : Set (Space d)) (hΩ : IsOpen Ω) (hBounded : Bornology.IsBounded Ω),
      ∀ (K : Kernel d) (hK : IsEllipticKernel s lower upper K),
        let μ := (volume : Measure (Space d)).restrict Ω
        let H := Lp ℝ 2 μ
        let S := Ioc a b ×ˢ Ω
        ∀ (ev : S → H →L[ℝ] ℝ), Continuous ev →
          (∀ (t : ℝ) (ht : t ∈ Ioc a b) (g : H), ∀ᵐ x ∂μ, ∀ hx : x ∈ Ω,
            ev ⟨(t, x), ⟨ht, hx⟩⟩ g =
              dirichlet_evolution_operator hd hs hs₁ Ω hΩ hBounded hK hlower hupper
                a t ht.1.le g x) →
          ∀ z : S, ‖ev z‖ ≤ C * (z.val.1 - a) ^ (-(d : ℝ) / (4 * s)) := by
  obtain ⟨C₀, hC₀, hSharp⟩ := dirichlet_sharp_local_smoothing_exists hd hs hs₁ hds hlower hupper
  let e : ℝ := -(d : ℝ) / (4 * s)
  refine ⟨C₀ * (1 / 2 : ℝ) ^ e, mul_pos hC₀ (by positivity), ?_⟩
  intro a b hab Ω hΩ hBounded K hK μ H S ev hev hevSec z
  have hGap : 0 < z.val.1 - a := sub_pos.mpr z.property.1.1
  let R := ((z.val.1 - a) / 2) ^ (1 / (2 * s))
  have hR : 0 < R := Real.rpow_pos_of_pos (half_pos hGap) _
  have hPower : R ^ (2 * s) = (z.val.1 - a) / 2 := by
    dsimp [R]
    rw [← Real.rpow_mul (half_pos hGap).le, one_div,
      inv_mul_cancel₀ (show 2 * s ≠ 0 by positivity), Real.rpow_one]
  have hScale : R ^ (-(d : ℝ) / 2) =
      (1 / 2 : ℝ) ^ e * (z.val.1 - a) ^ e := by
    dsimp [R]
    rw [← Real.rpow_mul (half_pos hGap).le]
    have hExp : 1 / (2 * s) * (-(d : ℝ) / 2) = e := by
      dsimp [e]
      field_simp
      norm_num
    rw [hExp, div_eq_inv_mul, ← one_div (2 : ℝ), Real.mul_rpow (by norm_num) hGap.le]
  have hT : backwardInterval s z.val.1 R ⊆ Ioo a b := by
    intro τ hτ
    change z.val.1 - R ^ (2 * s) < τ ∧ τ < z.val.1 at hτ
    rw [hPower] at hτ
    exact ⟨by linarith only [hGap, hτ.1], hτ.2.trans_le z.property.1.2⟩
  have hBoundNonneg : 0 ≤ C₀ * (1 / 2 : ℝ) ^ e * (z.val.1 - a) ^ e := by positivity
  apply ContinuousLinearMap.opNorm_le_bound _ hBoundNonneg
  intro g
  have hg := Lp.memLp g
  obtain ⟨u, h, hu, hZero, _, _, hSec, hEvo, hNorm, _⟩ :=
    dirichlet_energy_evolution_exists hd hs hs₁ hab Ω hΩ hBounded hK hlower hupper
      (g : Space d → ℝ) hg
  rw [Lp.toLp_coeFn g hg] at hEvo hNorm
  have hMass (t : ℝ) (ht : t ∈ Ioo a b) :
      MemLp (fun x => u (t, x)) 2 μ ∧ (eLpNorm (fun x => u (t, x)) 2 μ).toReal ≤ ‖g‖ := by
    obtain ⟨hm, heq⟩ := hSec t (Ioo_subset_Icc_self ht)
    refine ⟨hm, ?_⟩
    rw [← Lp.norm_toLp _ hm, heq]
    exact hNorm t (Ioo_subset_Icc_self ht)
  let Q := Ioo a b ×ˢ Ω
  classical
  let v (w : SpaceTime d) := if hw : w ∈ S then ev ⟨w, hw⟩ g else 0
  have hv : ContinuousOn v S := by
    rw [continuousOn_iff_continuous_domRestrict]
    have h := hev.clm_apply (continuous_const (y := g))
    convert h using 1
    funext w
    exact dite_eq_left w.property
  have hvMeas : Measurable v := by
    exact Measurable.dite ((hev.clm_apply continuous_const).measurable) measurable_const
      (measurableSet_Ioc.prod hΩ.measurableSet)
  have hQSub : Q ⊆ (Ioo a b ×ˢ (univ : Set (Space d))) :=
    Set.prod_mono Subset.rfl (subset_univ Ω)
  let uModel := hu.2.2.2.1.mk u
  have hModelMeas : Measurable uModel := hu.2.2.2.1.measurable_mk
  have hModelAE : u =ᵐ[volume.restrict Q] uModel :=
    ae_restrict_of_ae_restrict_of_subset hQSub hu.2.2.2.1.ae_eq_mk
  have hRep : v =ᵐ[volume.restrict Q] u := by
    suffices hEq : v =ᵐ[volume.restrict Q] uModel from hEq.trans hModelAE.symm
    rw [show Q = Ioo a b ×ˢ Ω from rfl, spacetime_restrict_eq_prod]
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun hvMeas hModelMeas)).mpr
    filter_upwards [ae_slices_of_ae_spacetime_restrict hModelAE,
      ae_restrict_mem measurableSet_Ioo] with t htModel ht
    have htClosed : t ∈ Ioc a b := Ioo_subset_Ioc_self ht
    have htIcc : t ∈ Icc a b := Ioo_subset_Icc_self ht
    obtain ⟨hm, heq⟩ := hSec t htIcc
    have hSection := hm.coeFn_toLp
    rw [heq, hEvo t htIcc] at hSection
    filter_upwards [hevSec t htClosed g, hSection, htModel,
      ae_restrict_mem hΩ.measurableSet] with x hx hxu hxm hxΩ
    change (if hw : (t, x) ∈ S then ev ⟨(t, x), hw⟩ g else 0) = uModel (t, x)
    rw [dite_eq_left (show (t, x) ∈ S from ⟨htClosed, hxΩ⟩)]
    exact (hx hxΩ).trans (hxu.trans hxm)
  let P := centeredCylinder s Ω z.val.1 z.val.2 (R / 2)
  have hInterval : backwardInterval s z.val.1 (R / 2) ⊆ backwardInterval s z.val.1 R := by
    intro τ hτ
    have hLe := Real.rpow_le_rpow (half_pos hR).le (half_le_self hR.le)
      (show 0 ≤ 2 * s by positivity)
    exact ⟨(sub_le_sub_left hLe z.val.1).trans_lt hτ.1, hτ.2⟩
  have hPsub : P ⊆ Q := Set.prod_mono (hInterval.trans hT) inter_subset_left
  have hPS : P ⊆ S := hPsub.trans (Set.prod_mono Ioo_subset_Ioc_self Subset.rfl)
  have hPopen : IsOpen P := isOpen_Ioo.prod (hΩ.inter isOpen_ball)
  have hBound := hSharp Ω hΩ hBounded K hK a b z.val.1 z.val.2 R hR
    hT u ‖g‖ (norm_nonneg _) hu (fun w hw => hZero w.1 w.2 hw) hMass
  let A : ℝ := C₀ * R ^ (-(d : ℝ) / 2) * ‖g‖
  have hBoundP : ∀ᵐ w ∂volume.restrict P, |v w| ≤ A := by
    have hPcap : P ⊆ centeredCylinder s (Set.univ : Set (Space d)) z.val.1 z.val.2 (R/2) :=
      Set.prod_mono Subset.rfl (Set.inter_subset_right.trans fun _ hw => ⟨mem_univ _, hw⟩)
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hPsub hRep,
      ae_restrict_of_ae_restrict_of_subset hPcap hBound] with w hvu hw
    rw [hvu]
    exact hw
  have hLe : ∀ w ∈ P, |v w| ≤ A :=
    leOn_of_ae_le_continuousOn volume hPopen (hv.mono hPS).abs continuousOn_const hBoundP
  have hzP : z.val ∈ closure P := by
    change z.val ∈ closure (Ioo _ _ ×ˢ (Ω ∩ ball z.val.2 (R/2)))
    rw [closure_prod_eq, closure_Ioo (sub_lt_self _
      (Real.rpow_pos_of_pos (half_pos hR) _)).ne]
    exact ⟨⟨sub_le_self _ (Real.rpow_nonneg (half_pos hR).le _), le_rfl⟩,
      subset_closure ⟨z.property.2, mem_ball_self (half_pos hR)⟩⟩
  have hzLe := ContinuousWithinAt.closure_le hzP ((hv z.val z.property).abs.mono hPS)
    continuousWithinAt_const hLe
  rw [Real.norm_eq_abs, ← show v z.val = ev z g from dite_eq_left z.property]
  change |v z.val| ≤ _
  simpa only [A, hScale, mul_assoc] using hzLe

/-- The structural constant for the canonical continuous point evaluations. -/
noncomputable def dirichletPointEvaluationConstant
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hlower : 0 < lower) (hupper : lower ≤ upper) : ℝ :=
  (dirichlet_closed_point_evaluation_sharp_bound_exists hd hs hs₁ hds hlower hupper).choose

theorem dirichletPointEvaluationConstant_pos
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hlower : 0 < lower) (hupper : lower ≤ upper) :
    0 < dirichletPointEvaluationConstant hd hs hs₁ hds hlower hupper :=
  (dirichlet_closed_point_evaluation_sharp_bound_exists hd hs hs₁ hds hlower hupper).choose_spec.1

/-- The sharp bound with its structural constant fixed before all other data. -/
theorem dirichlet_closed_point_evaluation_sharp_bound
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (a b : ℝ) (hab : a < b)
    (Ω : Set (Space d)) (hΩ : IsOpen Ω) (hBounded : Bornology.IsBounded Ω)
    (K : Kernel d) (hK : IsEllipticKernel s lower upper K) :
    let μ := (volume : Measure (Space d)).restrict Ω
    let H := Lp ℝ 2 μ
    let S := Ioc a b ×ˢ Ω
    ∀ (ev : S → H →L[ℝ] ℝ), Continuous ev →
      (∀ (t : ℝ) (ht : t ∈ Ioc a b) (g : H), ∀ᵐ x ∂μ, ∀ hx : x ∈ Ω,
        ev ⟨(t, x), ⟨ht, hx⟩⟩ g = dirichlet_evolution_operator hd hs hs₁ Ω hΩ hBounded
          hK hlower hupper a t ht.1.le g x) →
      ∀ z : S, ‖ev z‖ ≤ dirichletPointEvaluationConstant hd hs hs₁ hds hlower hupper *
        (z.val.1 - a) ^ (-(d : ℝ) / (4 * s)) :=
  (dirichlet_closed_point_evaluation_sharp_bound_exists hd hs hs₁ hds hlower hupper).choose_spec.2
    a b hab Ω hΩ hBounded K hK

end MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

end
