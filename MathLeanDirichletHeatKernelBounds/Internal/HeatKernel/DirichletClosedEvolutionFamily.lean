/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.DirichletEvolutionOperator
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.KernelScaling
import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.DirichletClosedTopRegularity
import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.DirichletNormalizedEnergyData
import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.DirichletEnergyEvolution
import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.ContinuousEvolutionSections
import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.DirichletPointEvaluation
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.ParabolicDepthRepresentative
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.RelativeRepresentativeGluing

/-! Operator-norm continuity of the Dirichlet evaluations through the terminal time. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

open Filter MeasureTheory Metric Set
open Variational
open scoped ENNReal Topology

/-- Fitted charts with normalized Hölder kernels give an operator-norm
continuous point evaluation of the original Dirichlet evolution through
the closed terminal face. The evaluation agrees with the same canonical
domain L² section at every time. -/
theorem dirichlet_closed_evolution_evaluations_exist
    {d : ℕ} (hd : 0 < d) {s α σ lower upper a b : ℝ} (hab : a < b)
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hα : 0 < α) (hαs : α < s) (hσ : 0 < σ) (hσs : σ < s)
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (Ω : Set (Space d)) (hΩ : IsC1AlphaDomain α Ω) (hBounded : Bornology.IsBounded Ω)
    (K : Kernel d) (hK : IsEllipticKernel s lower upper K) :
    let J := Ioc a b
    let S := J ×ˢ Ω
    let O := LinearIsometryEquiv.refl ℝ (Space d)
    let μ := (volume : Measure (Space d)).restrict Ω
    let H := Lp ℝ 2 μ
    let E (t : ℝ) (ht : t ∈ J) :=
      dirichlet_evolution_operator hd hs hs₁ Ω hΩ.1 hBounded hK hlower hupper a t ht.1.le
    (∀ z : SpaceTime d, z ∈ S →
      ∃ (t₀ R : ℝ) (hR : 0 < R) (W : Set (SpaceTime d)),
        R ≤ 1 ∧ backwardInterval s t₀ R ⊆ Ioo a b ∧
        IsHolderKernelOn s σ upper (cylinder s univ 1) (rescaleKernel K s t₀ z.2 R hR O) ∧
        IsOpen W ∧ z ∈ W ∧ W ∩ S ⊆
          Ioc (t₀ - (R * (1 / 2)) ^ (2 * s)) t₀ ×ˢ (Ω ∩ ball z.2 (R * (1 / 2)))) →
    ∃ ev : S → (H →L[ℝ] ℝ), Continuous ev ∧
      ∀ (t : ℝ) (ht : t ∈ J) (g : H), ∀ᵐ x ∂μ,
        ∀ hx : x ∈ Ω, ev ⟨(t, x), ⟨ht, hx⟩⟩ g = E t ht g x := by
  intro J S O μ H E hFit
  classical
  let I := Ioo a b
  let Gap (z w : SpaceTime d) := |z.1 - w.1| ^ (s / (2 * s)) + ‖z.2 - w.2‖ ^ s
  have hFit' (i : S) := hFit i i.property
  choose t₀ R hR W hR₁ hTime hKH hW hIn hSub using hFit'
  let P (i : S) := centeredCylinder s Ω (t₀ i) i.val.2 (R i * (1 / 2))
  let Pclosed (i : S) :=
    Ioc (t₀ i - (R i * (1 / 2)) ^ (2 * s)) (t₀ i) ×ˢ
      (Ω ∩ ball i.val.2 (R i * (1 / 2)))
  have hPC (i : S) : Pclosed i ⊆ closure (P i) := by
    have hRadius : 0 < (R i * (1 / 2)) ^ (2 * s) :=
      Real.rpow_pos_of_pos (mul_pos (hR i) (by norm_num)) _
    change Pclosed i ⊆ closure (Ioo (t₀ i - (R i * (1 / 2)) ^ (2 * s)) (t₀ i) ×ˢ _)
    rw [closure_prod_eq, closure_Ioo (sub_lt_self _ hRadius).ne]
    exact Set.prod_mono Ioc_subset_Icc_self subset_closure
  have hPμ (i : S) : volume.restrict (P i) = volume.restrict (Pclosed i) :=
    spacetime_volume_restrict_Ioo_eq_Ioc _ _ _
  have hSubClose (i : S) : W i ∩ S ⊆ closure (P i) := (hSub i).trans (hPC i)
  have hChart (i : S) :=
    dirichlet_closed_top_holder_exists hs hs₁ hds hα hαs hσ hσs hlower hupper Ω hΩ
      (t₀ i) i.val.2 (R i) (hR i) (hR₁ i) O
  choose C hC hHolder using hChart
  let B (i : S) := (R i) ^ (-(d : ℝ) / 2) + (R i / 2) ^ (-(d : ℝ)) *
    Real.sqrt ((volume : Measure (Space d)) Ω).toReal
  let D (i : S) := (R i) ^ (-s) * (C i * B i)
  have hD (i : S) : 0 < D i := by
    have hr := hR i
    have hc := hC i
    dsimp only [D, B]
    positivity
  have hSmeas : MeasurableSet S := measurableSet_Ioc.prod hΩ.1.measurableSet
  have hSDense : S ⊆ closure (interior S) := closedTop_prod_subset_closure_interior a b Ω hΩ.1
  have hCov : S ⊆ ⋃ i : S, W i := fun z hz => mem_iUnion.mpr ⟨⟨z, hz⟩, hIn ⟨z, hz⟩⟩
  have hFamily (g : H) : ∃ U : SpaceTime d → ℝ, ContinuousOn U S ∧
      (∀ (t : ℝ) (ht : t ∈ J), (fun x => U (t, x)) =ᵐ[μ] (E t ht g : Space d → ℝ)) ∧
      (∀ i : S, ∀ w ∈ W i ∩ S, ‖U w‖ ≤ D i * ‖g‖) ∧
      ∀ i : S, ∀ z ∈ W i ∩ S, ∀ w ∈ W i ∩ S,
        ‖U z - U w‖ ≤ D i * ‖g‖ * Gap z w := by
    have hg : MemLp (g : Space d → ℝ) 2 μ := Lp.memLp g
    obtain ⟨u, h, hu, hZero, hCont, _, hSection, hEvolution, hNorm, _⟩ :=
      dirichlet_energy_evolution_exists hd hs hs₁ hab Ω hΩ.1 hBounded hK hlower hupper g hg
    have hG : hg.toLp g = g := Lp.toLp_coeFn g hg
    rw [hG] at hEvolution hNorm
    have hSec (t : ℝ) (ht : t ∈ Icc a b) :
        (h t : Space d → ℝ) =ᵐ[μ] fun x => u (t, x) := by
      obtain ⟨hm, heq⟩ := hSection t ht
      exact heq ▸ hm.coeFn_toLp
    have hMass (t : ℝ) (ht : t ∈ I) :
        MemLp (fun x => u (t, x)) 2 μ ∧ (eLpNorm (fun x => u (t, x)) 2 μ).toReal ≤ ‖g‖ := by
      obtain ⟨hm, heq⟩ := hSection t (Ioo_subset_Icc_self ht)
      refine ⟨hm, ?_⟩
      rw [← Lp.norm_toLp _ hm, heq]
      exact hNorm t (Ioo_subset_Icc_self ht)
    have hLocal (i : S) : ∃ v, IsContinuousRepresentativeOn (W i ∩ S) u v ∧
        parabolicHolderNorm s s (W i ∩ S) v ≤ ENNReal.ofReal (D i * ‖g‖) := by
      let I₁ := backwardInterval s (t₀ i) (R i)
      let G := Ω ∩ ball i.val.2 (R i)
      have hLocalWeak : IsWeakSolution s K I₁ G u 0 :=
        IsWeakSolution.restrict s K I I₁ Ω G u 0 hu isOpen_Ioo (hTime i)
          (hΩ.1.inter isOpen_ball) inter_subset_left
      have hLocalZero : u =ᵐ[
          volume.restrict (I₁ ×ˢ (ball i.val.2 (R i) \ Ω))] 0 := by
        filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod
          (measurableSet_ball.diff hΩ.1.measurableSet))] with z hz
        exact hZero z.1 z.2 hz.2.2
      have hBudget := dirichlet_normalized_energy_data_le hd hs Ω hΩ.1 hBounded
        a b (t₀ i) (R i) i.val.2 (hR i) O (hTime i) K u hu
        (fun z hz => hZero z.1 z.2 hz) ‖g‖ (norm_nonneg _) hMass
      obtain ⟨v, hv, hvClos, hvNorm⟩ := hHolder i K hK (hKH i) u (B i * ‖g‖)
        hLocalWeak hLocalZero hBudget
      have hV : u =ᵐ[volume.restrict (Pclosed i)] v := by
        rw [← hPμ i]
        exact hv.2
      refine ⟨v, ⟨hvClos.mono (hSubClose i),
        ae_restrict_of_ae_restrict_of_subset (hSub i) hV⟩, ?_⟩
      refine (parabolicHolderNorm_restrict s s (hSubClose i) v).trans ?_
      simpa only [D, mul_assoc] using hvNorm
    choose v hV hVNorm using hLocal
    obtain ⟨U, hU, hAgree⟩ := continuousRepresentative_glue_relative_openCover
      hSmeas hSDense W hW hCov u v hV
    have hUi : U =ᵐ[volume.restrict (I ×ˢ Ω)] u :=
      ae_restrict_of_ae_restrict_of_subset (Set.prod_mono Ioo_subset_Ioc_self Subset.rfl) hU.2.symm
    have hAligned := continuous_evolution_sections_eq_on hab Ω hΩ.1 J Ioo_subset_Ioc_self
      Ioc_subset_Icc_self h (hCont.mono Ioc_subset_Icc_self) u U hU.1 hUi
      (fun t ht => hSec t (Ioc_subset_Icc_self ht))
    have hNormFin (i : S) : parabolicHolderNorm s s (W i ∩ S) (v i) ≠ ∞ :=
      ne_of_lt ((hVNorm i).trans_lt ENNReal.ofReal_lt_top)
    have hNormReal (i : S) :
        (parabolicHolderNorm s s (W i ∩ S) (v i)).toReal ≤ D i * ‖g‖ :=
      (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hVNorm i)).trans_eq
        (ENNReal.toReal_ofReal (mul_nonneg (hD i).le (norm_nonneg _)))
    refine ⟨U, hU.1, ?_, ?_, ?_⟩
    · intro t ht
      have hEq := (hAligned t ht).1.trans (hSec t (Ioc_subset_Icc_self ht)).symm
      rw [hEvolution t (Ioc_subset_Icc_self ht)] at hEq
      exact hEq
    · intro i w hw
      rw [hAgree i hw, Real.norm_eq_abs]
      exact ((parabolicHolder_pointwise_of_finite s s (W i ∩ S) (v i) (hNormFin i)).1 w hw).trans
        (hNormReal i)
    · intro i z hz w hw
      rw [hAgree i hz, hAgree i hw, Real.norm_eq_abs]
      exact (parabolicHolder_difference_of_finite s s hs hs (W i ∩ S) (v i)
        (hNormFin i) hz hw).trans (mul_le_mul_of_nonneg_right (hNormReal i)
          (add_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (norm_nonneg _) _)))
  choose U hCont hSections hBound hDiff using hFamily
  have hPoint (z : SpaceTime d) (hz : z ∈ S) : ∃ C : ℝ, 0 ≤ C ∧ ∀ g : H, ‖U g z‖ ≤ C * ‖g‖ :=
    ⟨D ⟨z, hz⟩, (hD ⟨z, hz⟩).le, fun g => hBound g ⟨z, hz⟩ z ⟨hIn ⟨z, hz⟩, hz⟩⟩
  obtain ⟨ev, hEval⟩ := continuous_sections_point_evaluation_exists Ω hΩ.1 J
    (fun t ht => (E t ht).toLinearMap) U hCont (fun t ht g => hSections g t ht) hPoint
  refine ⟨ev, ?_, ?_⟩
  · refine continuous_iff_continuousAt.mpr ?_
    intro z
    have hNearby : ∀ᶠ w : S in 𝓝 z, w.val ∈ W z :=
      ((continuous_subtypeVal : Continuous (fun w : S => w.val)).tendsto z).eventually
        ((hW z).mem_nhds (hIn z))
    have hLe : ∀ᶠ w : S in 𝓝 z, ‖ev w - ev z‖ ≤ D z * Gap w z := by
      filter_upwards [hNearby] with w hw
      have hGap : 0 ≤ Gap w z := by dsimp only [Gap]; positivity
      apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (hD z).le hGap)
      intro g
      rw [_root_.sub_apply, hEval, hEval]
      have h := hDiff g z w ⟨hw, w.property⟩ z ⟨hIn z, z.property⟩
      simpa only [mul_assoc, mul_comm ‖g‖ (Gap w z)] using h
    have hGapCont : Continuous fun w : S => Gap w z := by
      have htime : Continuous fun w : S => w.val.1 - z.val.1 :=
        (continuous_fst.comp continuous_subtypeVal).sub continuous_const
      have hspace : Continuous fun w : S => w.val.2 - z.val.2 :=
        (continuous_snd.comp continuous_subtypeVal).sub continuous_const
      exact ((Real.continuous_rpow_const (div_nonneg hs.le (by positivity))).comp
        (continuous_abs.comp htime)).add
        ((Real.continuous_rpow_const hs.le).comp hspace.norm)
    have hGapZero : Gap z z = 0 := by
      have hExp : 0 < s / (2 * s) := div_pos hs (mul_pos (by norm_num) hs)
      simp only [Gap, sub_self, abs_zero, norm_zero, Real.zero_rpow hs.ne',
        Real.zero_rpow hExp.ne', zero_add]
    have hLimit : Tendsto (fun w : S => D z * Gap w z) (𝓝 z) (𝓝 0) := by
      have h : Continuous (fun w : S => D z * Gap w z) := continuous_const.mul hGapCont
      simpa only [hGapZero, mul_zero] using h.tendsto z
    exact tendsto_iff_norm_sub_tendsto_zero.mpr
      (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) hLe hLimit)
  · intro t ht g
    filter_upwards [hSections g t ht] with x hx hxΩ
    exact (hEval ⟨(t, x), ⟨ht, hxΩ⟩⟩ g).trans hx

end MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

end
