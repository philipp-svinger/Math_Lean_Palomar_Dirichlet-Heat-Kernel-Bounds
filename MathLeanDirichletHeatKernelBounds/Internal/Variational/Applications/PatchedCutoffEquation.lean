/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications.IndicatorCutoffEquation
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications.PatchedExteriorDifference
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.ComparisonKernelTesting
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.CutoffCommutatorIdentity
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.MixedL2Embedding

/-! The actual sharp-indicator equation for the literal patched kernel.

The kernel change is identified only on the PDE domain. Spatial Fubini is
justified by the original and comparison public-test pairings; no global
fractional energy of the sharp indicator is assumed.
-/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications

open MeasureTheory MeasureTheory.Measure Set
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ENNReal

variable {d : ℕ}

/- The regional terms cancel, while symmetry in the full form has already
   combined the two cross terms and their factors one half. -/
private theorem patchedCutoff_spatial_difference
    {s lambda Lambda : ℝ} {K K' : Kernel d}
    (hK : IsEllipticKernel s lambda Lambda K)
    (hK' : IsEllipticKernel s lambda Lambda K')
    (t : ℝ) (E U : Set (Space d))
    (hE : MeasurableSet E) (hU : MeasurableSet U) (hEU : E ⊆ U)
    (u v : Space d → ℝ)
    (hu : ∀ y ∉ U, u y = 0)
    (hv : v =ᵐ[volume.restrict Eᶜ] 0)
    (hagree : ∀ x ∈ U, ∀ y ∈ U, K' t x y = K t x y)
    (hint : Integrable (energyIntegrand K t u v) volume)
    (hint' : Integrable (energyIntegrand K' t u v) volume) :
    IntegrableOn
        (fun x => u x * v x *
          (∫ y in Uᶜ, (K' t x y).toReal - (K t x y).toReal)) E volume ∧
    energyForm K' t u v - energyForm K t u v =
      ∫ x in E, u x * v x *
        (∫ y in Uᶜ, (K' t x y).toReal - (K t x y).toReal) := by
  have hform := energyForm_eq_regional_add_cross hK t E U hU hEU u v hv hint
  have hform' := energyForm_eq_regional_add_cross hK' t E U hU hEU u v hv hint'
  have hnear : localInteractionPair K' t U U u v =
      localInteractionPair K t U U u v := by
    rw [localInteractionPair_regional, localInteractionPair_regional]
    congr 1
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (hU.prod hU)] with z hz
    simp only [energyIntegrand, hagree z.1 hz.1 z.2 hz.2]
  have hvU : v =ᵐ[volume.restrict Uᶜ] 0 :=
    hv.filter_mono (ae_mono
      (Measure.restrict_mono (compl_subset_compl.mpr hEU) le_rfl))
  let P : Space d × Space d → ℝ := fun z => u z.1 * v z.1 *
    ((K' t z.1 z.2).toReal - (K t z.1 z.2).toReal)
  have hcross : (fun z => energyIntegrand K' t u v z -
      energyIntegrand K t u v z) =ᵐ[volume.restrict (E ×ˢ Uᶜ)] P := by
    have hvpair := ae_pair_of_ae_restrict
      (Filter.EventuallyEq.rfl : u =ᵐ[volume.restrict E] u) hvU
    filter_upwards [ae_restrict_mem (hE.prod hU.compl), hvpair] with z hz hvz
    have huy := hu z.2 hz.2
    have hvy : v z.2 = 0 := hvz.2
    simp only [energyIntegrand, P, huy, hvy, sub_zero]
    ring
  have hP : Integrable P (volume.restrict (E ×ˢ Uᶜ)) :=
    (hint'.integrableOn.sub hint.integrableOn).congr hcross
  have hPprod : Integrable P ((volume.restrict E).prod (volume.restrict Uᶜ)) := by
    rwa [← space_pair_restrict_eq_prod]
  have hsection (x : Space d) : (∫ y in Uᶜ, P (x, y)) =
      u x * v x * (∫ y in Uᶜ, (K' t x y).toReal - (K t x y).toReal) := by
    exact integral_const_mul (μ := volume.restrict Uᶜ) (u x * v x)
      (fun y => (K' t x y).toReal - (K t x y).toReal)
  have hsource : IntegrableOn (fun x => u x * v x *
      (∫ y in Uᶜ, (K' t x y).toReal - (K t x y).toReal)) E volume :=
    hPprod.integral_prod_left.congr (Filter.Eventually.of_forall hsection)
  have hcrossIntegral :
      (∫ z in E ×ˢ Uᶜ, energyIntegrand K' t u v z) -
        (∫ z in E ×ˢ Uᶜ, energyIntegrand K t u v z) =
          ∫ x in E, u x * v x *
            (∫ y in Uᶜ, (K' t x y).toReal - (K t x y).toReal) := by
    calc
      _ = ∫ z in E ×ˢ Uᶜ,
          energyIntegrand K' t u v z - energyIntegrand K t u v z :=
        (integral_sub hint'.integrableOn hint.integrableOn).symm
      _ = ∫ z in E ×ˢ Uᶜ, P z := integral_congr_ae hcross
      _ = ∫ x in E, ∫ y in Uᶜ, P (x, y) := by
        rw [space_pair_restrict_eq_prod]
        exact integral_prod P hPprod
      _ = _ := integral_congr_ae (Filter.Eventually.of_forall hsection)
  refine ⟨hsource, ?_⟩
  rw [hnear] at hform'
  linarith only [hform, hform', hcrossIntegral]

/- The coefficient is the literal signed real-kernel integral, including off
   the PDE domain. Its global measurability does not assert integrability of
   its sections off the separated inner ball. -/
private theorem patchedCutoff_coefficient_measurable
    {s lambda Lambda : ℝ} {K : Kernel d}
    (hK : IsEllipticKernel s lambda Lambda K)
    (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda) :
    Measurable (fun z : SpaceTime d =>
      ∫ y in (Metric.ball (0 : Space d) (7 / 9 : ℝ))ᶜ,
        (patchedKernel K s lambda Lambda hlambda hLambda z.1 z.2 y).toReal -
          (K z.1 z.2 y).toReal) := by
  let K' := patchedKernel K s lambda Lambda hlambda hLambda
  let g : SpaceTime d × Space d → ℝ := fun q =>
    (K' q.1.1 q.1.2 q.2).toReal - (K q.1.1 q.1.2 q.2).toReal
  have hcoord : Measurable (fun q : SpaceTime d × Space d =>
      ((q.1.1, (q.1.2, q.2)) : ℝ × Space d × Space d)) :=
    measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd)
  have hpatch := (ENNReal.measurable_toReal.comp
    (patchedKernel_measurable hlambda hLambda hK)).comp hcoord
  have hkernel := (ENNReal.measurable_toReal.comp hK.1).comp hcoord
  have hg : Measurable g := hpatch.sub hkernel
  exact (hg.stronglyMeasurable.integral_prod_right'
    (ν := (volume : Measure (Space d)).restrict
      (Metric.ball (0 : Space d) (7 / 9 : ℝ))ᶜ)).measurable

/-- The literal sharp indicator satisfies the actual public equation for the
patched kernel on `Ω ∩ B(0,6/9)`. Both additional sources are physical exterior
integrals. The original half-radius tail may have any time exponent `p ≥ 2`,
including infinity. No Hölder, dimension-gap or global sharp-energy premise
is used. -/
theorem IsWeakSolution.patchedCutoff_indicator_equation
    {s lambda Lambda : ℝ} {K : Kernel d}
    (hd : 0 < d) (hs0 : 0 < s) (hs1 : s < 1)
    (hK : IsEllipticKernel s lambda Lambda K)
    (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda)
    (p : ℝ≥0∞) (hp : (2 : ℝ≥0∞) ≤ p)
    (I : Set ℝ) (hIfin : (volume : Measure ℝ) I < ∞)
    (Ω : Set (Space d)) (hΩ : IsOpen Ω)
    (u f : SpaceTime d → ℝ)
    (hsol : IsWeakSolution s K I
      (Ω ∩ Metric.ball 0 (1 : ℝ)) u f)
    (htail : tailTimeNorm p I s (1 / 2 : ℝ) 0 u < ∞) :
    let U := Metric.ball (0 : Space d) (7 / 9 : ℝ)
    let E := Ω ∩ Metric.ball (0 : Space d) (6 / 9 : ℝ)
    let Kpatch := patchedKernel K s lambda Lambda hlambda hLambda
    let uCut : SpaceTime d → ℝ := fun z => U.indicator (fun x => u (z.1, x)) z.2
    let F1 : SpaceTime d → ℝ := fun z =>
      exteriorCutoffSource K U (fun _ : Space d => (0 : ℝ)) u z.1 z.2
    let F2 : SpaceTime d → ℝ := fun z => u z *
      (∫ y in Uᶜ, (Kpatch z.1 z.2 y).toReal - (K z.1 z.2 y).toReal)
    IsWeakSolution s Kpatch I E uCut (fun z => f z + F1 z + F2 z) := by
  let U : Set (Space d) := Metric.ball 0 (7 / 9 : ℝ)
  let E : Set (Space d) := Ω ∩ Metric.ball 0 (6 / 9 : ℝ)
  let Kpatch := patchedKernel K s lambda Lambda hlambda hLambda
  let uCut : SpaceTime d → ℝ := fun z => U.indicator (fun x => u (z.1, x)) z.2
  let F1 : SpaceTime d → ℝ := fun z =>
    exteriorCutoffSource K U (fun _ : Space d => (0 : ℝ)) u z.1 z.2
  let J : SpaceTime d → ℝ := fun z =>
    ∫ y in Uᶜ, (Kpatch z.1 z.2 y).toReal - (K z.1 z.2 y).toReal
  let F2 : SpaceTime d → ℝ := fun z => u z * J z
  let C : ℝ := 2 * Lambda *
    (((d : ℝ) * (volume : Measure (Space d)).real
      (Metric.ball (0 : Space d) 1) / (2 * s)) * (9 : ℝ) ^ (2 * s))
  change IsWeakSolution s Kpatch I E uCut (fun z => f z + F1 z + F2 z)
  have hU : MeasurableSet U := Metric.isOpen_ball.measurableSet
  have hEopen : IsOpen E := hΩ.inter Metric.isOpen_ball
  have hE : MeasurableSet E := hEopen.measurableSet
  have hEU : E ⊆ U := by
    intro x hx
    exact Metric.ball_subset_ball (by norm_num : (6 / 9 : ℝ) ≤ 7 / 9) hx.2
  have hEfin : (volume : Measure (Space d)) E < ∞ :=
    (measure_mono inter_subset_right).trans_lt measure_ball_lt_top
  have hKpatch : IsEllipticKernel s lambda Lambda Kpatch :=
    patchedKernel_isElliptic hs0 hlambda hLambda hK
  have hsharp : IsWeakSolution s K I E uCut (fun z => f z + F1 z) :=
    IsWeakSolution.exteriorCutoff_indicator_equation hd hs0 hs1 hK
      hlambda hLambda p hp I hIfin Ω hΩ u f hsol htail
  have huCut_eq (z : SpaceTime d) (hz : z.2 ∈ E) : uCut z = u z := by
    exact Set.indicator_of_mem (hEU hz) _
  have huCut_zero (t : ℝ) (y : Space d) (hy : y ∉ U) : uCut (t, y) = 0 := by
    exact Set.indicator_of_notMem hy _
  have hagree (t : ℝ) (x : Space d) (hx : x ∈ U)
      (y : Space d) (hy : y ∈ U) : Kpatch t x y = K t x y :=
    patchedKernel_eq_original_of_mem_closedBall K s lambda Lambda hlambda hLambda t
      (Metric.ball_subset_closedBall hx) (Metric.ball_subset_closedBall hy)
  have hJ : Measurable J := patchedCutoff_coefficient_measurable hK hlambda hLambda
  have hJbound (z : SpaceTime d) (hz : z.2 ∈ E) : |J z| ≤ C :=
    (patchedExteriorDifference_integrable_bound hd hs0 hK hlambda hLambda z.1 hz.2).2.2
  have huMeas : AEStronglyMeasurable u
      ((volume : Measure (SpaceTime d)).restrict (I ×ˢ E)) :=
    hsol.2.2.2.1.mono_measure (Measure.restrict_mono
      (Set.prod_mono_right (subset_univ E)) le_rfl)
  have hF2meas : AEStronglyMeasurable F2
      ((volume : Measure (SpaceTime d)).restrict (I ×ˢ E)) :=
    huMeas.mul hJ.aestronglyMeasurable.restrict
  have hucMeas : AEStronglyMeasurable uCut
      ((volume : Measure (SpaceTime d)).restrict (I ×ˢ E)) :=
    hsharp.2.2.2.1.mono_measure (Measure.restrict_mono
      (Set.prod_mono_right (subset_univ E)) le_rfl)
  have hucL2 : MemLp uCut 2
      ((volume : Measure (SpaceTime d)).restrict (I ×ˢ E)) :=
    memLp_two_of_finite_mixedLpNorm 2 2 le_rfl le_rfl I hIfin E hEfin
      uCut hucMeas hsharp.2.2.2.2.2.2.1
  have hF2L2 : MemLp F2 2
      ((volume : Measure (SpaceTime d)).restrict (I ×ˢ E)) := by
    apply (hucL2.norm.const_mul C).mono' hF2meas
    filter_upwards [ae_restrict_mem (hsol.1.measurableSet.prod hE)] with z hz
    change ‖u z * J z‖ ≤ C * ‖uCut z‖
    rw [huCut_eq z hz.2, norm_mul, Real.norm_eq_abs (J z)]
    calc
      ‖u z‖ * |J z| ≤ ‖u z‖ * C :=
        mul_le_mul_of_nonneg_left (hJbound z hz.2) (norm_nonneg _)
      _ = C * ‖u z‖ := mul_comm _ _
  refine ⟨hsharp.1, hsharp.2.1, hsharp.2.2.1, hsharp.2.2.2.1,
    hsharp.2.2.2.2.1.add hF2meas, hsharp.2.2.2.2.2.1,
    hsharp.2.2.2.2.2.2.1, hsharp.2.2.2.2.2.2.2.1,
    hsharp.2.2.2.2.2.2.2.2.1, ?_⟩
  intro φ φt htest
  obtain ⟨hut, hf, hpair, heq⟩ := hsharp.2.2.2.2.2.2.2.2.2 φ φt htest
  have hpairPatch := publicWeak_comparisonKernel_test_integrable
    hK hlambda hLambda hKpatch hlambda hLambda I E E hEopen Subset.rfl
      uCut (fun z => f z + F1 z) hsharp φ φt htest
  have hF2test : Integrable (fun z => F2 z * φ z)
      ((volume : Measure (SpaceTime d)).restrict (I ×ˢ E)) :=
    hF2L2.integrable_mul (htest.1.1.mono_measure
      (Measure.restrict_mono (Set.prod_mono_right (subset_univ E)) le_rfl))
  have hsourceTest : Integrable (fun z => (f z + F1 z + F2 z) * φ z)
      ((volume : Measure (SpaceTime d)).restrict (I ×ˢ E)) := by
    apply (hf.add hF2test).congr
    exact Filter.Eventually.of_forall fun z => (add_mul _ _ _).symm
  refine ⟨hut, hsourceTest, hpairPatch, ?_⟩
  have hpairSections : ∀ᵐ t ∂(volume : Measure ℝ).restrict I,
      Integrable (energyIntegrand K t (fun x => uCut (t, x))
        (fun x => φ (t, x))) volume := by
    have hp := hpair
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ] at hp
    exact hp.prod_right_ae
  have hpatchSections : ∀ᵐ t ∂(volume : Measure ℝ).restrict I,
      Integrable (energyIntegrand Kpatch t (fun x => uCut (t, x))
        (fun x => φ (t, x))) volume := by
    have hp := hpairPatch
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ] at hp
    exact hp.prod_right_ae
  have htestSections := ae_slices_of_ae_spacetime_restrict htest.2.1
  have hformDifference :
      (fun t => energyForm Kpatch t (fun x => uCut (t, x)) (fun x => φ (t, x)) -
        energyForm K t (fun x => uCut (t, x)) (fun x => φ (t, x))) =ᵐ[
          (volume : Measure ℝ).restrict I]
      (fun t => ∫ x in E, F2 (t, x) * φ (t, x)) := by
    filter_upwards [hpairSections, hpatchSections, htestSections] with t ht ht' hv
    have hsp := patchedCutoff_spatial_difference hK hKpatch t E U hE hU hEU
      (fun x => uCut (t, x)) (fun x => φ (t, x)) (huCut_zero t) hv
      (hagree t) ht ht'
    refine hsp.2.trans ?_
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem hE] with x hx
    change uCut (t, x) * φ (t, x) * J (t, x) = (u (t, x) * J (t, x)) * φ (t, x)
    rw [huCut_eq (t, x) hx]
    ring
  have hformInt := (energyForm_integrable_of_fullPair hpair).1
  have hpatchInt := (energyForm_integrable_of_fullPair hpairPatch).1
  have htimeDifference :
      (∫ t in I, energyForm Kpatch t (fun x => uCut (t, x)) (fun x => φ (t, x))) -
        (∫ t in I, energyForm K t (fun x => uCut (t, x)) (fun x => φ (t, x))) =
          ∫ t in I, ∫ x in E, F2 (t, x) * φ (t, x) := by
    rw [← integral_sub hpatchInt hformInt]
    exact integral_congr_ae hformDifference
  have hsourceIntegral :
      (∫ t in I, ∫ x in E, (f (t, x) + F1 (t, x) + F2 (t, x)) * φ (t, x)) =
        (∫ t in I, ∫ x in E, (f (t, x) + F1 (t, x)) * φ (t, x)) +
          ∫ t in I, ∫ x in E, F2 (t, x) * φ (t, x) := by
    rw [← integral_spacetime_restrict_eq_iterated_of_integrable I E _ hsourceTest,
      ← integral_spacetime_restrict_eq_iterated_of_integrable I E _ hf,
      ← integral_spacetime_restrict_eq_iterated_of_integrable I E _ hF2test]
    calc
      _ = ∫ z, ((f z + F1 z) * φ z + F2 z * φ z)
          ∂(volume : Measure (SpaceTime d)).restrict (I ×ˢ E) :=
        integral_congr_ae (Filter.Eventually.of_forall fun z => add_mul _ _ _)
      _ = _ := integral_add hf hF2test
  rw [hsourceIntegral]
  linarith only [heq, htimeDifference]

end MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications
