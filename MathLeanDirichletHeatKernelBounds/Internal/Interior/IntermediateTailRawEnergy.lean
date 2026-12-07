/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Interior.PhysicalWeakTailL2
public import MathLeanDirichletHeatKernelBounds.Internal.Interior.NestedPositiveCoerciveBalance
import MathLeanDirichletHeatKernelBounds.Internal.Interior.UnitPositiveCutoffData
import MathLeanDirichletHeatKernelBounds.Internal.Interior.PositiveWeightedEndpoint
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.WeakSolutionTransport
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Estimates.NestedTimeCutoff
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! An actual two-radius k=0 positive-energy leaf.
It keeps the original unsquared tail in the far density and derives tail
L² from the original extended p-tail hypothesis. It makes no radius-iteration
or local-boundedness claim. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open MeasureTheory Set Filter
open MathLeanDirichletHeatKernelBounds.Internal
open MathLeanDirichletHeatKernelBounds.Internal.Variational
open scoped Topology ENNReal NNReal Interval InnerProductSpace

private theorem intermediateRaw_potential {d : ℕ} {D : Set (Space d)}
    (h : Lp ℝ 2 (volume.restrict D)) :
    ‖positivePartL2 h‖ ^ 2 / 2 = positivePartPotential h := by
  rw [positivePartPotential]
  ring

private theorem intermediateRaw_weighted_potential {d : ℕ} {D : Set (Space d)}
    (c : ℝ) (h : Lp ℝ 2 (volume.restrict D)) :
    c * ‖positivePartL2 h‖ ^ 2 / 2 = c * positivePartPotential h := by
  rw [mul_div_assoc, intermediateRaw_potential]

private theorem intermediateRaw_source_integral {d : ℕ} {a e : ℝ}
    (hae : a ≤ e) (D : Set (Space d)) (g : SpaceTime d → ℝ) (chi : ℝ → ℝ)
    (hg : Integrable (fun z => chi z.1 * g z)
      (volume.restrict (Ioo a e ×ˢ D))) :
    (∫ z in Ioo a e ×ˢ D, chi z.1 * g z) =
      ∫ t in a..e, chi t * (∫ x in D, g (t, x)) := by
  have hgprod : Integrable (fun z : SpaceTime d => chi z.1 * g z)
      ((volume.restrict (Ioo a e)).prod (volume.restrict D)) := by
    rw [← spacetime_restrict_eq_prod]
    exact hg
  rw [intervalIntegral.integral_of_le hae, integral_Ioc_eq_integral_Ioo]
  calc
    _ = ∫ t in Ioo a e, ∫ x in D, chi t * g (t, x) := by
      rw [spacetime_restrict_eq_prod]
      exact integral_prod _ hgprod
    _ = ∫ t in Ioo a e, chi t * (∫ x in D, g (t, x)) := by
      apply integral_congr_ae
      filter_upwards [] with t
      exact integral_const_mul (chi t) (fun x => g (t, x))

private theorem intermediateRaw_localize
    {d : ℕ} (hd : 0 < d) {s rho sigma : ℝ} (hs0 : 0 < s)
    (hhalf : 1 / 2 ≤ rho) (hrs : rho < sigma) (hsigma : sigma ≤ 1)
    (K : Kernel d) (u : SpaceTime d → ℝ)
    (hu : IsWeakSolution s K (Ioo (-1) 0)
      (Metric.ball (0 : Space d) (16 / 7)) u (fun _ => 0))
    (pTail : ℝ≥0∞) (hpTail : 2 ≤ pTail)
    (htail : tailTimeNorm pTail (Ioo (-1) 0) s (8 / 7) (0 : Space d) u < ⊤) :
    let a := -sigma ^ (2 * s)
    let I := Ioo a 0
    let D := (univ : Set (Space d)) ∩ Metric.ball (0 : Space d) 1
    let fzero : SpaceTime d → ℝ := fun _ => 0
    a < 0 ∧ I ⊆ Ioo (-1) 0 ∧ IsWeakSolution s K I D u fzero ∧
      (u =ᵐ[volume.restrict
        (I ×ˢ (Metric.ball (0 : Space d) 1 \ (univ : Set (Space d))))] fzero) ∧
      MemLp (fun t => (tail s (1 / 2) (0 : Space d) u t).toReal) 2 (volume.restrict I) ∧
      mixedLpNorm ⊤ ⊤ I D fzero < ⊤ := by
  intro a I D fzero
  have hBsubset : Metric.ball (0 : Space d) 1 ⊆
      Metric.ball (0 : Space d) (16 / 7) :=
    Metric.ball_subset_ball (by norm_num : (1 : ℝ) ≤ 16 / 7)
  have huB := IsWeakSolution.restrict_space s K (Ioo (-1) 0)
    (Metric.ball (0 : Space d) (16 / 7)) (Metric.ball (0 : Space d) 1)
    u fzero hu Metric.isOpen_ball hBsubset
  have huB' : IsWeakSolution s K (Ioo (-1) 0)
      ((Set.univ : Set (Space d)) ∩ Metric.ball (0 : Space d) 1) u fzero := by
    simpa only [Set.univ_inter] using huB
  have hsigma0 : 0 < sigma :=
    lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2)
      (hhalf.trans hrs.le)
  have hsigmapow : 0 < sigma ^ (2 * s) :=
    Real.rpow_pos_of_pos hsigma0 _
  have hsigmapow1 : sigma ^ (2 * s) ≤ 1 := by
    simpa only [Real.one_rpow] using
      Real.rpow_le_rpow hsigma0.le hsigma (by positivity : 0 ≤ 2 * s)
  have hab : a < 0 := by dsimp [a]; linarith only [hsigmapow]
  have hI : I ⊆ Ioo (-1) 0 := fun t ht =>
    ⟨lt_of_le_of_lt (neg_le_neg hsigmapow1) ht.1, ht.2⟩
  have huI := IsWeakSolution.restrict_time s K (Ioo (-1) 0) I
    ((Set.univ : Set (Space d)) ∩ Metric.ball (0 : Space d) 1)
    u fzero huB' isOpen_Ioo hI
  have hzeroI : u =ᵐ[volume.restrict
      (I ×ˢ (Metric.ball (0 : Space d) 1 \ (Set.univ : Set (Space d))))] fzero := by
    simp [Filter.EventuallyEq, fzero]
  have htailParent : tailTimeNorm pTail (Ioo (-1) 0) s
      ((16 / 7 : ℝ) / 2) (0 : Space d) u < ⊤ := by
    simpa only [show (16 / 7 : ℝ) / 2 = 8 / 7 by norm_num] using htail
  obtain ⟨_, htailTwo⟩ :=
    publicWeak_physical_ordinaryTail_memLp_two hd hs0 (-1) 0
      (0 : Space d) (16 / 7) (by norm_num) K u fzero hu pTail hpTail
      htailParent (0 : Space d) (1 / 2) (by norm_num)
  have htailI : MemLp
      (fun t => (tail s (1 / 2) (0 : Space d) u t).toReal) 2
      (volume.restrict I) :=
    htailTwo.mono_measure (Measure.restrict_mono hI le_rfl)
  have hfN : mixedLpNorm ⊤ ⊤ I
      ((Set.univ : Set (Space d)) ∩ Metric.ball (0 : Space d) 1) fzero < ⊤ := by
    simp [mixedLpNorm, fzero]
  exact ⟨hab, hI, huI, hzeroI, htailI, hfN⟩

private theorem intermediateRaw_inner_norm
    {d : ℕ} {s rho sigma : ℝ} (hs0 : 0 < s) (hhalf : 1 / 2 ≤ rho) (hrs : rho < sigma)
    (eta : Space d → ℝ) (zeta : ℝ → ℝ) (u : SpaceTime d → ℝ)
    (hsmooth : ContDiff ℝ (↑(⊤ : ℕ∞)) eta)
    (hzeta : ContDiff ℝ (↑(⊤ : ℕ∞)) zeta)
    (hone : ∀ x ∈ Metric.closedBall (0 : Space d) rho, eta x = 1)
    (hzone : ∀ t, 0 - rho ^ (2 * s) ≤ t → zeta t = 1)
    (hraw : ∀ᵐ z ∂volume.restrict (Ioo (-1 : ℝ) 0 ×ˢ (univ : Set (Space d))),
      levelPositivePart 0 (u z) = u z) :
    let I := Ioo (-sigma ^ (2 * s)) 0
    let Iinner := Ioo (-rho ^ (2 * s)) 0
    let v : SpaceTime d → ℝ := fun z => eta z.2 * levelPositivePart 0 (u z)
    let cut : SpaceTime d → ℝ := fun z => zeta z.1 * v z
    I ⊆ Ioo (-1) 0 →
    AEStronglyMeasurable u (volume.restrict (I ×ˢ univ)) →
    mixedLpNorm ∞ 2 Iinner (Metric.ball (0 : Space d) rho) u ≤
      mixedLpNorm ∞ 2 I univ cut := by
  intro I Iinner v cut hI hum
  have hrhoPos : 0 < rho :=
    lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) hhalf
  have hpowMono : rho ^ (2 * s) ≤ sigma ^ (2 * s) :=
    Real.rpow_le_rpow hrhoPos.le hrs.le (by positivity)
  have hIinnerI : Iinner ⊆ I := by
    intro t ht
    exact ⟨(neg_le_neg hpowMono).trans_lt ht.1, ht.2⟩
  have hrawInner : cut =ᵐ[volume.restrict
      (Iinner ×ˢ Metric.ball (0 : Space d) rho)] u := by
    have hrawInner := ae_restrict_of_ae_restrict_of_subset
      (Set.prod_mono (hIinnerI.trans hI) (subset_univ (Metric.ball (0 : Space d) rho))) hraw
    filter_upwards [hrawInner, ae_restrict_mem
      (MeasurableSet.prod measurableSet_Ioo Metric.isOpen_ball.measurableSet)]
      with z hz hzmem
    rcases z with ⟨t, x⟩
    rcases hzmem with ⟨ht, hx⟩
    have htimeOne : zeta t = 1 := hzone t (by simpa only [zero_sub] using le_of_lt ht.1)
    have hspaceOne : eta x = 1 := hone x (Metric.ball_subset_closedBall hx)
    simpa [cut, v, htimeOne, hspaceOne] using hz
  let U : SpaceTime d → ℝ := hum.mk u
  have hU : Measurable U := hum.measurable_mk
  have huModel : u =ᵐ[volume.restrict
      (I ×ˢ (Set.univ : Set (Space d)))] U := hum.ae_eq_mk
  let cutModel : SpaceTime d → ℝ := fun z =>
    zeta z.1 * (eta z.2 * levelPositivePart 0 (U z))
  have hcutModelMeas : Measurable cutModel :=
    (hzeta.continuous.measurable.comp measurable_fst).mul
      ((hsmooth.continuous.measurable.comp measurable_snd).mul
        ((levelPositivePart_lipschitz 0).continuous.measurable.comp hU))
  have hcutModel : cut =ᵐ[volume.restrict
      (I ×ˢ (Set.univ : Set (Space d)))] cutModel := by
    filter_upwards [huModel] with z hz
    change zeta z.1 *
        (eta z.2 * levelPositivePart 0 (u z)) =
      zeta z.1 * (eta z.2 * levelPositivePart 0 (U z))
    rw [hz]
  have hcutModelInner : cut =ᵐ[volume.restrict
      (Iinner ×ˢ Metric.ball (0 : Space d) rho)] cutModel :=
    ae_restrict_of_ae_restrict_of_subset
      (Set.prod_mono hIinnerI (subset_univ _)) hcutModel
  have hinnerNorm : mixedLpNorm ∞ 2 Iinner
      (Metric.ball (0 : Space d) rho) u ≤
      mixedLpNorm ∞ 2 I univ cut := by
    calc
      _ = mixedLpNorm ∞ 2 Iinner (Metric.ball (0 : Space d) rho) cut :=
        mixedLpNorm_congr_ae ∞ 2 Iinner
          (Metric.ball (0 : Space d) rho) hrawInner.symm
      _ = mixedLpNorm ∞ 2 Iinner (Metric.ball (0 : Space d) rho) cutModel :=
        mixedLpNorm_congr_ae ∞ 2 Iinner
          (Metric.ball (0 : Space d) rho) hcutModelInner
      _ ≤ mixedLpNorm ∞ 2 Iinner univ cutModel :=
        mixedLpNorm_mono_space_two ∞ Iinner (subset_univ _)
          cutModel hcutModelMeas
      _ ≤ mixedLpNorm ∞ 2 I univ cutModel :=
        mixedLpNorm_mono_time ∞ 2 hIinnerI univ cutModel
      _ = mixedLpNorm ∞ 2 I univ cut :=
        (mixedLpNorm_congr_ae ∞ 2 I univ hcutModel).symm
  exact hinnerNorm

private theorem intermediateRaw_endpoint
    {d : ℕ} {a lambda Ac Bc : ℝ} {E : Set (Space d)}
    (hab : a ≤ 0) (hlambda : 0 < lambda) (hAc : 0 ≤ Ac) (hBc : 0 ≤ Bc)
    (zeta : ℝ → ℝ) (hzeta : ContDiff ℝ (↑(⊤ : ℕ∞)) zeta)
    (hzrange : ∀ t, zeta t ∈ Icc (0 : ℝ) 1) (hza : zeta a = 0)
    (hlevel : ℝ → Lp ℝ 2 (volume.restrict E)) (hcont : ContinuousOn hlevel (Icc a 0))
    (energy mass far : ℝ → ℝ) (source : SpaceTime d → ℝ)
    (henergyInt : IntegrableOn energy (Ioo a 0) volume)
    (hmassInt : IntegrableOn mass (Ioo a 0) volume)
    (hfarInt : IntegrableOn far (Ioo a 0) volume)
    (hsource : Integrable source (volume.restrict (Ioo a 0 ×ˢ E)))
    (hfzero : ∀ z, source z = 0)
    (hE0 : ∀ t ∈ Icc a 0, 0 ≤ energy t) (hM0 : ∀ t ∈ Icc a 0, 0 ≤ mass t)
    (hT0 : ∀ t ∈ Icc a 0, 0 ≤ far t) :
    let chi := fun t => zeta t ^ 2
    let X := traceWeightedSup a 0 zeta (fun t => positivePartL2 (hlevel t))
    let D :=
      (∫ t in a..0, |deriv chi t| * positivePartPotential (hlevel t)) +
      Ac * (∫ t in a..0, chi t * mass t) + Bc * (∫ t in a..0, chi t * far t)
    (∀ e ∈ Icc a 0, Integrable (fun z => chi z.1 * source z)
      (volume.restrict (Ioo a e ×ˢ E))) →
    (∀ e ∈ Icc a 0,
      chi e * positivePartPotential (hlevel e) - chi a * positivePartPotential (hlevel a) +
          (lambda / 2) * (∫ t in a..e, chi t * energy t) ≤
        (∫ t in a..e, deriv chi t * positivePartPotential (hlevel t)) +
          Ac * (∫ t in a..e, chi t * mass t) + Bc * (∫ t in a..e, chi t * far t) +
          (∫ z in Ioo a e ×ˢ E, chi z.1 * source z)) →
    0 ≤ D ∧ X ≤ D ∧ (lambda / 2) * (∫ t in a..0, chi t * energy t) ≤ D ∧
      IntervalIntegrable (fun t => chi t * energy t) volume a 0 := by
  intro chi X D hweighted hcoercive
  let hplus := fun t => positivePartL2 (hlevel t)
  let F : ℝ → ℝ := fun t => ∫ x in E, source (t, x)
  have hbalance : ∀ e ∈ Icc a 0,
      zeta e ^ 2 * ‖hplus e‖ ^ 2 / 2 -
          zeta a ^ 2 * ‖hplus a‖ ^ 2 / 2 +
          (lambda / 2) * (∫ t in a..e, chi t * energy t) ≤
        (∫ t in a..e, deriv chi t * (‖hplus t‖ ^ 2 / 2)) +
          Ac * (∫ t in a..e, chi t * mass t) +
          Bc * (∫ t in a..e, chi t * far t) +
          (∫ t in a..e, chi t * F t) := by
    intro e he
    have hc' := hcoercive e he
    have hfub := intermediateRaw_source_integral he.1 E source chi (hweighted e he)
    rw [hfub] at hc'
    simpa only [chi, hplus, intermediateRaw_weighted_potential,
      intermediateRaw_potential] using hc'
  have hplusCont : ContinuousOn hplus (Icc a 0) :=
    positivePartL2_continuous.comp_continuousOn hcont
  have hFint : IntegrableOn F (Ioo a 0) volume := by
    have hprod : Integrable source
        ((volume.restrict (Ioo a 0)).prod (volume.restrict E)) := by
      rw [← spacetime_restrict_eq_prod]
      exact hsource
    exact hprod.integral_prod_left
  have hF0 : ∀ t ∈ Icc a 0, 0 ≤ F t := by
    intro t _
    simp [F, hfzero]
  have endpoint := positiveWeightedEndpoint_sup_energy_le a 0 hab
    hplus hplusCont zeta (hzeta.of_le (by simp)) hzrange hza
    (lambda / 2) Ac Bc (by positivity) hAc hBc
    energy mass far F henergyInt hmassInt hfarInt hFint
    hE0 hM0 hT0 hbalance
  have hEndpoint : 0 ≤ D ∧ X ≤ D ∧
      (lambda / 2) * (∫ t in a..0, chi t * energy t) ≤ D ∧
      IntervalIntegrable (fun t => chi t * energy t) volume a 0 := by
    simpa [D, X, hplus, F, hfzero,
      intermediateRaw_potential] using endpoint
  exact hEndpoint

/-- Actual two-radius raw positive energy at level zero. The common spatial
cutoff, rising time cutoff, represented positive trace, and weighted balance
are all produced from the original weak solution. `D` is the actual cutoff-
weighted energy budget; its far density contains the original unsquared tail.
No tail-height, real-tail L², balance, or desired norm estimate is an input. -/
theorem publicWeak_twoRadius_raw_positive_energy_exists
    {d : ℕ} (hd : 0 < d) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hds : 2 * s < (d : ℝ)) :
    ∃ Cchi : ℝ, 0 < Cchi ∧
      ∃ Cnear : ℝ, 0 < Cnear ∧
        Cnear = (Cchi ^ 2 + 1) *
          ((d : ℝ) * (volume : Measure (Space d)).real
            (Metric.ball (0 : Space d) 1) * ((2 - 2 * s)⁻¹ + (2 * s)⁻¹)) ∧
        ∃ Ctime : ℝ, 0 < Ctime ∧
          ∀ (rho sigma : ℝ), 1 / 2 ≤ rho → rho < sigma → sigma ≤ 1 →
            ∃ eta : Space d → ℝ,
              ContDiff ℝ (↑(⊤ : ℕ∞)) eta ∧
              (∀ x, eta x ∈ Icc (0 : ℝ) 1) ∧
              (∀ x ∈ Metric.closedBall (0 : Space d) rho, eta x = 1) ∧
              HasCompactSupport eta ∧
              tsupport eta ⊆ Metric.ball (0 : Space d) ((rho + sigma) / 2) ∧
              LipschitzWith (Real.toNNReal (Cchi / (sigma - rho))) eta ∧
              ∃ zeta : ℝ → ℝ,
                ContDiff ℝ (↑(⊤ : ℕ∞)) zeta ∧
                (∀ t, zeta t ∈ Icc (0 : ℝ) 1) ∧
                (∀ t, t ≤ -sigma ^ (2 * s) → zeta t = 0) ∧
                (∀ t, -rho ^ (2 * s) ≤ t → zeta t = 1) ∧
                (∀ t, |deriv zeta t| ≤ Ctime / (sigma - rho) ^ 2) ∧
                ∀ (lambda Lambda : ℝ) (K : Kernel d),
                  IsEllipticKernel s lambda Lambda K →
                  0 < lambda → lambda ≤ Lambda →
                  ∀ (u : SpaceTime d → ℝ),
                    IsWeakSolution s K (Ioo (-1) 0)
                      (Metric.ball (0 : Space d) (16 / 7)) u (fun _ => 0) →
                    (∀ᵐ z ∂volume.restrict (Ioo (-1 : ℝ) 0 ×ˢ (univ : Set (Space d))), 0 ≤ u z) →
                    ∀ (pTail : ℝ≥0∞), 2 ≤ pTail →
                      tailTimeNorm pTail (Ioo (-1) 0) s (8 / 7)
                        (0 : Space d) u < ⊤ →
                      let a : ℝ := -sigma ^ (2 * s)
                      let I : Set ℝ := Ioo a 0
                      let Iinner : Set ℝ := Ioo (-rho ^ (2 * s)) 0
                      let E : Set (Space d) :=
                        (univ : Set (Space d)) ∩ Metric.ball (0 : Space d) ((rho + 3 * sigma) / 4)
                      (∀ᵐ z ∂volume.restrict (Ioo (-1 : ℝ) 0 ×ˢ (univ : Set (Space d))),
                        levelPositivePart 0 (u z) = u z) ∧
                      ∃ hlevel : ℝ → Lp ℝ 2 (volume.restrict E),
                        ContinuousOn hlevel (Icc a 0) ∧
                        (∀ᵐ t ∂volume.restrict I,
                          (positivePartL2 (hlevel t) : Space d → ℝ) =ᵐ[
                            volume.restrict E]
                            (fun x => eta x *
                              levelPositivePart 0 (u (t, x)))) ∧
                        let chi : ℝ → ℝ := fun t => zeta t ^ 2
                        let mass : ℝ → ℝ := fun t =>
                          ∫ x in Metric.ball (0 : Space d) sigma,
                            levelPositivePart 0 (u (t, x)) ^ 2
                        let far : ℝ → ℝ := fun t =>
                          (∫ x in Metric.ball (0 : Space d) sigma,
                            |levelPositivePart 0 (u (t, x))|) *
                            ((1 / 2 : ℝ) ^ (-2 * s) *
                              (tail s (1 / 2) (0 : Space d) u t).toReal)
                        let D :=
                          (∫ t in a..0,
                            |deriv chi t| * positivePartPotential (hlevel t)) +
                          (Cnear * Lambda * (sigma - rho) ^ (-2 * s)) *
                            (∫ t in a..0, chi t * mass t) +
                          (Lambda * (2 * sigma / (sigma - rho)) ^
                            ((d : ℝ) + 2 * s)) *
                            (∫ t in a..0, chi t * far t)
                        0 ≤ D ∧
                          (mixedLpNorm ∞ 2 Iinner
                            (Metric.ball (0 : Space d) rho) u) ^ 2 ≤
                            ENNReal.ofReal (2 * D) := by
  have spatial :=
    publicWeak_nestedCutoff_positiveLevel_coercive_weighted_balance_exists
      hd hs0 hs1 hds (⊤ : ℝ≥0∞) ⊤ (by simp) (by simp) (by
        simpa only [invExponent_top, mul_zero, zero_add] using
          (show (0 : ℝ) < 2 * s by linarith only [hs0]))
  refine spatial.elim ?_
  intro Cchi hCchi
  refine hCchi.2.elim ?_
  intro Cnear hCnear
  have temporal := exists_nested_parabolic_time_cutoff s hs0 hs1
  refine temporal.elim ?_
  intro Ctime htemporal
  have htime := htemporal.2
  refine ⟨Cchi, hCchi.1, Cnear, hCnear.1, hCnear.2.1,
    Ctime, htemporal.1, ?_⟩
  intro rho sigma hhalf hrs hsigma
  have geometry := hCnear.2.2 (0 : Space d) 1 rho sigma
    (by norm_num) hhalf hrs hsigma
  refine geometry.elim ?_
  intro eta heta
  rcases heta with
    ⟨hsmooth, hrange, hone, hcompact, _hsupport, hsupport', hlip, hpaths⟩
  have timeGeometry := htime 1 (by norm_num) rho sigma hhalf hrs hsigma 0
  refine timeGeometry.elim ?_
  intro zeta htimeData
  have hzeta := htimeData.1
  have hzrange := htimeData.2.1
  have hzzero := htimeData.2.2.1
  have hzone := htimeData.2.2.2.1
  have hzderiv := htimeData.2.2.2.2
  have hzderiv' : ∀ t, |deriv zeta t| ≤ Ctime / (sigma - rho) ^ 2 := by
    intro t
    simpa only [Real.one_rpow, mul_one] using hzderiv t
  refine ⟨eta, hsmooth, hrange, hone, hcompact, hsupport', hlip,
    zeta, hzeta, hzrange, ?_, ?_, hzderiv', ?_⟩
  · intro t ht
    exact hzzero t (by simpa only [zero_sub] using ht)
  · intro t ht
    exact hzone t (by simpa only [zero_sub] using ht)
  intro lambda Lambda K hK hlambda hLambda u hu hnonneg pTail hpTail htail a I Iinner E
  let fzero : SpaceTime d → ℝ := fun _ => 0
  obtain ⟨hab, hI, huI, hzeroI, htailI, hfN⟩ :=
    intermediateRaw_localize hd hs0 hhalf hrs hsigma K u hu pTail hpTail htail
  have actual := hpaths a 0 hab (Set.univ : Set (Space d)) isOpen_univ
    lambda Lambda K hK hlambda hLambda u fzero huI hzeroI htailI hfN
  have hraw : ∀ᵐ z ∂volume.restrict (Ioo (-1 : ℝ) 0 ×ˢ (univ : Set (Space d))),
      levelPositivePart 0 (u z) = u z := by
    filter_upwards [hnonneg] with z hz
    simp only [levelPositivePart, sub_zero, max_eq_left hz]
  refine actual.elim ?_
  intro h hdata
  have levels := hdata.2.2 (0 : ℝ) (le_rfl)
  refine levels.elim ?_
  intro cE afterC
  refine afterC.elim ?_
  intro hlevel afterH
  refine afterH.elim ?_
  intro P pdata
  rcases pdata with ⟨_hcE, _hlevelEq, hcont, _hshift, hpositive, hPrep,
    hPdomain, _hpair, _hform, hsource, _henergyFinite, henergyInt,
    hmassInt, hfarInt, _hAC, hweighted, hcoercive⟩
  let : NormedAddCommGroup (HsZero d s E) := inferInstance
  let : InnerProductSpace ℝ (HsZero d s E) := inferInstance
  let v : SpaceTime d → ℝ := fun z =>
    eta z.2 * levelPositivePart 0 (u z)
  let cut : SpaceTime d → ℝ := fun z => zeta z.1 * v z
  let chi : ℝ → ℝ := fun t => zeta t ^ 2
  let energy : ℝ → ℝ := fun t =>
    (fractionalEnergy s univ univ (fun x => v (t, x))).toReal
  let mass : ℝ → ℝ := fun t =>
    ∫ x in Metric.ball (0 : Space d) sigma,
      levelPositivePart 0 (u (t, x)) ^ 2
  let far : ℝ → ℝ := fun t =>
    (∫ x in Metric.ball (0 : Space d) sigma,
      |levelPositivePart 0 (u (t, x))|) *
      ((1 / 2 : ℝ) ^ (-2 * s) *
        (tail s (1 / 2) (0 : Space d) u t).toReal)
  let source : SpaceTime d → ℝ := fun z =>
    fzero z * (eta z.2 ^ 2 * levelPositivePart 0 (u z))
  let Ac : ℝ := Cnear * Lambda * (sigma - rho) ^ (-2 * s)
  let Bc : ℝ := Lambda * (2 * sigma / (sigma - rho)) ^
    ((d : ℝ) + 2 * s)
  let hplus := fun t => positivePartL2 (hlevel t)
  let X := traceWeightedSup a 0 zeta hplus
  let D :=
    (∫ t in a..0, |deriv chi t| * positivePartPotential (hlevel t)) +
    Ac * (∫ t in a..0, chi t * mass t) +
    Bc * (∫ t in a..0, chi t * far t)
  have hLambda0 : 0 ≤ Lambda := hlambda.le.trans hLambda
  have hAc : 0 ≤ Ac := mul_nonneg
    (mul_nonneg hCnear.1.le hLambda0)
    (Real.rpow_nonneg (sub_pos.mpr hrs).le _)
  have hBc : 0 ≤ Bc := by
    have hsigma0 : 0 < sigma := by linarith only [hhalf, hrs]
    exact mul_nonneg hLambda0 (Real.rpow_nonneg (by positivity) _)
  have hchi : ContDiff ℝ 1 chi := (hzeta.of_le (by simp)).pow 2
  have hza : zeta a = 0 := hzzero a (by dsimp [a]; simp only [zero_sub, le_rfl])
  have hEndpoint := intermediateRaw_endpoint hab.le hlambda hAc hBc zeta hzeta hzrange hza
    hlevel hcont energy mass far source henergyInt hmassInt hfarInt hsource
    (fun z => by simp [source, fzero])
    (fun _ _ => ENNReal.toReal_nonneg)
    (fun _ _ => integral_nonneg (fun _ => sq_nonneg _))
    (fun _ _ => mul_nonneg (integral_nonneg (fun _ => abs_nonneg _))
      (mul_nonneg (Real.rpow_nonneg (by norm_num) _) ENNReal.toReal_nonneg))
    (fun e he => (hweighted a e (left_mem_Icc.mpr hab.le) he he.1 chi hchi).2.2.1)
    (fun e he => (hcoercive a e (left_mem_Icc.mpr hab.le) he he.1 chi hchi
      (fun t _ => sq_nonneg (zeta t))).2.2.2)
  have hsingle := positiveTrace_timecut_mixedNorm_sq_le
    (MeasurableSet.univ.inter Metric.isOpen_ball.measurableSet) hab.le P v hPrep hlevel hcont
    hPdomain zeta hzeta.continuous hzrange
  have hfullBound :
      (mixedLpNorm ∞ 2 I univ cut) ^ 2 ≤ ENNReal.ofReal (2 * D) := by
    calc
      (mixedLpNorm ∞ 2 I univ cut) ^ 2 ≤ ENNReal.ofReal (2 * X) := hsingle
      _ ≤ ENNReal.ofReal (2 * D) :=
        ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_left hEndpoint.2.1 (by norm_num))
  have hinnerNorm := intermediateRaw_inner_norm hs0 hhalf hrs eta zeta u
    hsmooth hzeta hone hzone hraw hI huI.2.2.2.1
  have hinnerSq := pow_le_pow_left₀ (show (0 : ℝ≥0∞) ≤ mixedLpNorm ∞ 2 Iinner (Metric.ball
    (0 : Space d) rho) u from bot_le) hinnerNorm 2
  refine ⟨hraw, hlevel, hcont, hpositive, ?_⟩
  simpa [chi, mass, far, D, Ac, Bc] using
    (And.intro hEndpoint.1 (hinnerSq.trans hfullBound))

end MathLeanDirichletHeatKernelBounds.Internal.Interior
