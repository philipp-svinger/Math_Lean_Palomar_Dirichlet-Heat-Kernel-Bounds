/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Interior.OriginalTailPrimitiveShift
public import MathLeanDirichletHeatKernelBounds.Internal.Interior.NestedPositiveCoerciveBalance
public import MathLeanDirichletHeatKernelBounds.Internal.Interior.SplitPositiveTailEnergy
import MathLeanDirichletHeatKernelBounds.Internal.Interior.TailCancellationSupport
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.PublicRegionalData
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.LocalEnergyTailSections
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A closed-interval energy balance at modified levels, with cancellation of the exterior tail. A
single continuous localized trace serves all nonnegative levels. See `Kassmann2024-v2-main.tex`,
lines 736–794. -/

@[expose] public section
noncomputable section
namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open MeasureTheory Set Filter
open MathLeanDirichletHeatKernelBounds.Internal
open MathLeanDirichletHeatKernelBounds.Internal.Variational
open scoped ENNReal NNReal Topology Interval

private theorem cancellation_univ_ball {d : ℕ} (r : ℝ) :
    (univ : Set (Space d)) ∩ Metric.ball 0 r = Metric.ball 0 r :=
  univ_inter _

private theorem cancellation_level (a h k : ℝ) :
    levelPositivePart (h + k) a = levelPositivePart k (a - h) := by
  unfold levelPositivePart
  congr 1
  ring

private theorem cancellation_shift_form {d : ℕ} (K : Kernel d) (t : ℝ)
    (u g : Space d → ℝ) (h : ℝ) :
    energyForm K t (fun x => u x - h) g = energyForm K t u g := by
  unfold energyForm
  have heq (x y : Space d) :
      ((u x - h) - (u y - h)) * (g x - g y) * (K t x y).toReal =
        (u x - u y) * (g x - g y) * (K t x y).toReal := by ring
  simp_rw [heq]

/-- Actual exterior-tail cancellation for modified positive levels. All
constants and cutoffs precede the kernel and solution; one common trace
precedes k. This bounded leaf is the closed unweighted version (chi=1).
No original raw endpoint value is used. -/
theorem publicWeak_original_shiftedTail_cancelled_balance_exists
    {d : ℕ} (hd : 0 < d) {s lambda Lambda : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hds : 2 * s < (d : ℝ))
    (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda) :
    ∃ Cchi : ℝ, 0 < Cchi ∧ ∃ Cstatic : ℝ, 0 < Cstatic ∧
    ∀ rho sigma : ℝ, 1 / 2 ≤ rho → rho < sigma → sigma ≤ 3 / 4 →
    let theta := (rho + 3 * sigma) / 4
    let E := (univ : Set (Space d)) ∩ Metric.ball (0 : Space d) theta
    ∃ eta : Space d → ℝ,
      ContDiff ℝ (↑(⊤ : ℕ∞)) eta ∧
      (∀ x, eta x ∈ Icc (0 : ℝ) 1) ∧
      (∀ x ∈ Metric.closedBall 0 rho, eta x = 1) ∧
      HasCompactSupport eta ∧
      tsupport eta ⊆ Metric.ball 0 ((rho + theta) / 2) ∧
      tsupport eta ⊆ Metric.ball 0 ((rho + sigma) / 2) ∧
      LipschitzWith (Real.toNNReal (Cchi / (sigma - rho))) eta ∧
    ∀ (K : Kernel d), IsEllipticKernel s lambda Lambda K →
    ∀ (u : SpaceTime d → ℝ),
      IsWeakSolution s K (Ioo (-1) 0) (Metric.ball 0 (16 / 7)) u (fun _ => 0) →
      (∀ᵐ z ∂volume.restrict (Ioo (-1) 0 ×ˢ (univ : Set (Space d))), 0 ≤ u z) →
    ∀ pTail : ℝ≥0∞, 2 ≤ pTail →
      tailTimeNorm pTail (Ioo (-1) 0) s (8 / 7) 0 u < ∞ →
    let I := Ioo (-1 : ℝ) 0
    let T : ℝ → ℝ := fun t => (tail s 1 0 u t).toReal
    let H : ℝ → ℝ := fun t => Cstatic * ∫ τ in (-1 : ℝ)..t, T τ
    let v : SpaceTime d → ℝ := fun z => u z - H z.1
    ContinuousOn H (Icc (-1) 0) ∧
    (∀ t ∈ Icc (-1) 0, 0 ≤ H t) ∧
    (∀ᵐ t ∂volume.restrict I, tail s 1 0 u t < ∞) ∧
    MemLp T 2 (volume.restrict I) ∧
    ∃ h : ℝ → Lp ℝ 2 (volume.restrict E),
      ContinuousOn h (Icc (-1) 0) ∧
      (∀ᵐ t ∂volume.restrict I, (h t : Space d → ℝ) =ᵐ[volume.restrict E]
        (fun x => eta x * v (t, x))) ∧
    ∀ k : ℝ, 0 ≤ k →
    ∃ (cE : Lp ℝ 2 (volume.restrict E))
      (hlevel : ℝ → Lp ℝ 2 (volume.restrict E)),
      (cE : Space d → ℝ) =ᵐ[volume.restrict E] (fun x => k * eta x) ∧
      hlevel = (fun t => h t - cE) ∧
      ContinuousOn hlevel (Icc (-1) 0) ∧
      (∀ᵐ t ∂volume.restrict I,
        (positivePartL2 (hlevel t) : Space d → ℝ) =ᵐ[volume.restrict E]
          (fun x => eta x * levelPositivePart k (v (t, x)))) ∧
      (∀ t ∈ Icc (-1) 0, 0 ≤ H t + k) ∧
      (∀ t x, levelPositivePart (H t + k) (u (t, x)) =
        levelPositivePart k (v (t, x))) ∧
      (∀ᵐ t ∂volume.restrict I,
        MemHs s (fun x => eta x * levelPositivePart k (v (t, x))) ∧
        MemHs s (fun x => eta x ^ 2 * levelPositivePart k (v (t, x))) ∧
        Integrable (energyIntegrand K t (fun x => u (t, x))
          (fun x => eta x ^ 2 * levelPositivePart k (v (t, x)))) volume ∧
        fractionalEnergy s univ univ
          (fun x => eta x * levelPositivePart k (v (t, x))) < ∞ ∧
        (lambda / 2) * (fractionalEnergy s univ univ
          (fun x => eta x * levelPositivePart k (v (t, x)))).toReal ≤
          energyForm K t (fun x => u (t, x))
            (fun x => eta x ^ 2 * levelPositivePart k (v (t, x))) +
          Cstatic * (sigma - rho) ^ (-2 * s) *
            (∫ x in Metric.ball 0 sigma, levelPositivePart k (v (t, x)) ^ 2) +
          Cstatic * (sigma - rho) ^ (-((d : ℝ) + 2 * s)) *
            ((∫ x in Metric.ball 0 sigma, levelPositivePart k (v (t, x))) *
              (∫ x in Metric.ball 0 1, u (t, x))) +
          Cstatic * T t * (∫ x in Metric.ball 0 sigma,
            eta x ^ 2 * levelPositivePart k (v (t, x)))) ∧
      Integrable (fun t => energyForm K t (fun x => u (t, x))
        (fun x => eta x ^ 2 * levelPositivePart k (v (t, x)))) (volume.restrict I) ∧
      Integrable (fun t => (fractionalEnergy s univ univ
        (fun x => eta x * levelPositivePart k (v (t, x)))).toReal) (volume.restrict I) ∧
      Integrable (fun t => ∫ x in Metric.ball 0 sigma,
        levelPositivePart k (v (t, x)) ^ 2) (volume.restrict I) ∧
      Integrable (fun t => (∫ x in Metric.ball 0 sigma, levelPositivePart k (v (t, x))) *
        (∫ x in Metric.ball 0 1, u (t, x))) (volume.restrict I) ∧
      Integrable (fun t => Cstatic * T t * (∫ x in Metric.ball 0 sigma,
        eta x ^ 2 * levelPositivePart k (v (t, x)))) (volume.restrict I) ∧
      Integrable (fun z => (-Cstatic * T z.1) *
        (eta z.2 ^ 2 * levelPositivePart k (v z))) (volume.restrict (I ×ˢ E)) ∧
      AbsolutelyContinuousOnInterval (fun t => positivePartPotential (hlevel t)) (-1) 0 ∧
      ∀ c e : ℝ, c ∈ Icc (-1) 0 → e ∈ Icc (-1) 0 → c ≤ e →
        IntervalIntegrable (fun t => energyForm K t (fun x => u (t, x))
          (fun x => eta x ^ 2 * levelPositivePart k (v (t, x)))) volume c e ∧
        IntervalIntegrable (fun t => (fractionalEnergy s univ univ
          (fun x => eta x * levelPositivePart k (v (t, x)))).toReal) volume c e ∧
        IntervalIntegrable (fun t => ∫ x in Metric.ball 0 sigma,
          levelPositivePart k (v (t, x)) ^ 2) volume c e ∧
        IntervalIntegrable (fun t => (∫ x in Metric.ball 0 sigma,
          levelPositivePart k (v (t, x))) * (∫ x in Metric.ball 0 1, u (t, x))) volume c e ∧
        IntervalIntegrable (fun t => Cstatic * T t * (∫ x in Metric.ball 0 sigma,
          eta x ^ 2 * levelPositivePart k (v (t, x)))) volume c e ∧
        positivePartPotential (hlevel e) - positivePartPotential (hlevel c) +
          (∫ t in c..e, energyForm K t (fun x => u (t, x))
            (fun x => eta x ^ 2 * levelPositivePart k (v (t, x)))) =
          -(∫ t in c..e, Cstatic * T t * (∫ x in Metric.ball 0 sigma,
            eta x ^ 2 * levelPositivePart k (v (t, x)))) ∧
        positivePartPotential (hlevel e) - positivePartPotential (hlevel c) +
          (lambda / 2) * (∫ t in c..e, (fractionalEnergy s univ univ
            (fun x => eta x * levelPositivePart k (v (t, x)))).toReal) ≤
          Cstatic * (sigma - rho) ^ (-2 * s) *
            (∫ t in c..e, ∫ x in Metric.ball 0 sigma, levelPositivePart k (v (t, x)) ^ 2) +
          Cstatic * (sigma - rho) ^ (-((d : ℝ) + 2 * s)) *
            (∫ t in c..e, (∫ x in Metric.ball 0 sigma, levelPositivePart k (v (t, x))) *
              (∫ x in Metric.ball 0 1, u (t, x))) := by
  have hgap : 2 * s * invExponent 2 + (d : ℝ) * invExponent ∞ < 2 * s := by
    simp only [invExponent_two, invExponent_top, mul_zero, add_zero]
    linarith only [hs0]
  obtain ⟨Cchi, hCchi, Cnear, hCnear, hCnearEq, hfamily⟩ :=
    publicWeak_nestedCutoff_positiveLevel_coercive_weighted_balance_exists
      hd hs0 hs1 hds 2 ∞ (by norm_num) (by simp) hgap
  obtain ⟨Cstatic, hCstatic, hstatic⟩ :=
    givenCutoff_split_positive_tail_energy_lower_bound hd hs0 hs1
      hlambda hLambda Cchi hCchi.le
  refine ⟨Cchi, hCchi, Cstatic, hCstatic, ?_⟩
  intro rho sigma hrho hrs hsigma theta E
  have hsigma0 : 0 < sigma := by linarith only [hrho, hrs]
  have hsigma1 : sigma ≤ 1 := hsigma.trans (by norm_num)
  have hrhohalf : sigma / 2 ≤ rho := by linarith only [hrho, hsigma]
  obtain ⟨eta, hsmooth, hrange, hone, hcompact, hsupp, hsupp', hlip, hpaths⟩ :=
    hfamily (0 : Space d) 1 rho sigma (by norm_num) hrho hrs hsigma1
  refine ⟨eta, hsmooth, hrange, hone, hcompact, hsupp, hsupp', hlip, ?_⟩
  intro K hK u hu hu0 pTail hpTail htail I T H v
  obtain ⟨hTfin, hT2, hHcont, hHinitial, hHbounds, hv, hv1, hf,
      hvTailFin, hvTail2⟩ :=
    publicWeak_original_tailPrimitive_shift_data hd hs0 hs1 Cstatic hCstatic.le
      K u hu hu0 pTail hpTail htail
  have hH0 (t : ℝ) (ht : t ∈ Icc (-1 : ℝ) 0) : 0 ≤ H t := (hHbounds t ht).1
  refine ⟨hHcont, hH0, hTfin, hT2, ?_⟩
  have hweak : IsWeakSolution s K I
      ((univ : Set (Space d)) ∩ Metric.ball 0 1) v (fun z => -Cstatic * T z.1) := by
    simpa only [cancellation_univ_ball] using hv1
  have hzero : v =ᵐ[volume.restrict
      (I ×ˢ (Metric.ball (0 : Space d) 1 \ univ))] 0 := by simp [Filter.EventuallyEq]
  have paths := hpaths (-1) 0 (by norm_num) univ isOpen_univ
    lambda Lambda K hK hlambda hLambda v (fun z => -Cstatic * T z.1)
    hweak hzero hvTail2 (by simpa only [cancellation_univ_ball] using hf)
  -- Keep the producer carrier intact: no dependent HsZero/Lp transport.
  obtain ⟨h, hhcont, hhrep, hlevels⟩ := paths
  refine ⟨h, hhcont, hhrep, ?_⟩
  -- Original natural data, not the shifted coarse estimate, supply the model.
  have hum : AEStronglyMeasurable u (volume.restrict (I ×ˢ univ)) := hu.2.2.2.1
  let U : SpaceTime d → ℝ := fun z => max (hum.mk u z) 0
  have hUm : Measurable U := hum.measurable_mk.max measurable_const
  have hU0 (z : SpaceTime d) : 0 ≤ U z := le_max_right _ _
  have hrep : u =ᵐ[volume.restrict (I ×ˢ univ)] U := by
    filter_upwards [hum.ae_eq_mk, hu0] with z hz hz0
    dsimp only [U]
    rw [← hz, max_eq_left hz0]
  have hslices : ∀ᵐ t ∂volume.restrict I,
      (fun x => u (t, x)) =ᵐ[volume] (fun x => U (t, x)) := by
    simpa only [Measure.restrict_univ, EventuallyEq] using
      ae_slices_of_ae_spacetime_restrict hrep
  obtain ⟨huL2, horiginalSections, hsmallFin⟩ :=
    cancellation_original_sections hd hs0 hsigma0 K u hu pTail hpTail htail
  let μ : Measure ℝ := volume.restrict I
  let B : Set (Space d) := Metric.ball 0 1
  let N : Set (Space d) := Metric.ball 0 sigma
  have hmassU := (cancellation_parent_masses u huL2).1
  intro k hk
  obtain ⟨cE, hlevel, P, hcE, hlevelEq, hlevelCont, hlevelRep, hpositive,
      hPrep, hPdomain, hpair, hform, hsource, henergyFin, henergyInt,
      hmassInt, hcoarseTailInt, hAC, hbalance, hcoarse⟩ := hlevels k hk
  let w : SpaceTime d → ℝ := fun z => levelPositivePart k (v z)
  let g : SpaceTime d → ℝ := fun z => eta z.2 ^ 2 * w z
  let F : ℝ → ℝ := fun t => energyForm K t (fun x => u (t, x)) (fun x => g (t, x))
  let D : ℝ → ℝ := fun t => (fractionalEnergy s univ univ
    (fun x => eta x * w (t, x))).toReal
  let M : ℝ → ℝ := fun t => ∫ x in N, w (t, x) ^ 2
  let A : ℝ → ℝ := fun t => (∫ x in N, w (t, x)) * (∫ x in B, u (t, x))
  have hlevelAlgebra (t : ℝ) (x : Space d) :
      levelPositivePart (H t + k) (u (t, x)) = w (t, x) :=
    cancellation_level _ _ _
  have hlevel0 (t : ℝ) (ht : t ∈ Icc (-1 : ℝ) 0) : 0 ≤ H t + k :=
    add_nonneg (hH0 t ht) hk
  have hformEq (t : ℝ) : energyForm K t (fun x => v (t, x))
      (fun x => eta x ^ 2 * levelPositivePart k (v (t, x))) = F t :=
    cancellation_shift_form K t _ _ (H t)
  have hF : Integrable F μ := by simpa only [hformEq] using hform
  obtain ⟨hgSupport, hZ⟩ :=
    cancellation_source_mass hrs eta T w hsupp hsource
  have hA := cancellation_level_product_mass hsigma1 u v H hlevel0 hlevelAlgebra
    (fun t => ∫ x in B, (fun a : ℝ => a) (u (t, x))) huL2 hv1.2.2.2.1 hmassU
  have hrefined := cancellation_refined_sections
    (s := s) (lambda := lambda) (Cstatic := Cstatic) (rho := rho) (sigma := sigma)
    K u U v eta H (fun a : ℝ => a)
    hlevelAlgebra hlevel0 hslices horiginalSections hsmallFin henergyFin
    (fun t hloc hweighted htailmodel hk => by
      obtain ⟨hwHs, hgHs, hrawPair, _, hbound⟩ :=
        hstatic K hK t 0 1 rho sigma (by norm_num) hsigma0 hrhohalf hrs
          (by simpa only [mul_one] using hsigma) U
          (hUm.comp (measurable_const.prodMk measurable_id)) (fun x => hU0 (t, x))
          hloc hweighted htailmodel (H t + k) hk eta hsmooth hrange hone hsupp' hlip
      exact ⟨hwHs, hgHs, hrawPair, by simpa only [Real.one_rpow, mul_one] using hbound⟩)
  refine ⟨cE, hlevel, hcE, hlevelEq, hlevelCont, hpositive, hlevel0, hlevelAlgebra,
    hrefined,
    hF, henergyInt, hmassInt, hA, hZ, hsource, hAC, ?_⟩
  apply cancellation_closed_intervals E N g T F D M A
    (fun t => positivePartPotential (hlevel t)) hF henergyInt hmassInt hA hZ hsource hgSupport
    (hrefined.mono fun _ ht => ht.2.2.2.2)
  intro c e hc he hce
  obtain ⟨_, _, _, hclosed⟩ := hbalance c e hc he hce (fun _ => 1) contDiff_const
  simpa only [one_mul, deriv_const, zero_mul, intervalIntegral.integral_zero,
    zero_add, hformEq] using hclosed

end MathLeanDirichletHeatKernelBounds.Internal.Interior
