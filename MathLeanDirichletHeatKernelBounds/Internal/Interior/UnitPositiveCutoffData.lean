/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Interior.NestedPositiveCoerciveBalance
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.TraceWeightedEnergy
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Estimates.NestedTimeCutoff
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.WeakSolutionTransport
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.Tails
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! Unit-cylinder positive-level cutoff data and the single-time-factor trace bound.
The actual public solution supplies the cutoff energy classes. Quantitative
forcing/tail absorption and the Caccioppoli estimate are separate steps. -/

@[expose] public section
noncomputable section
namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open MeasureTheory Set Filter
open MathLeanDirichletHeatKernelBounds.Internal
open MathLeanDirichletHeatKernelBounds.Internal.Variational
open scoped Topology ENNReal NNReal Interval InnerProductSpace

/-- A height bound on the actual ordinary tail gives every finite-interval
Lp class, using only the actual spacetime a.e. measurable representative. -/
theorem ordinaryTail_height_memLp {d : ℕ} (s R : ℝ) (x₀ : Space d)
    (a b : ℝ) (u : SpaceTime d → ℝ)
    (hum : AEStronglyMeasurable u (volume.restrict (Ioo a b ×ˢ univ)))
    (k : ℝ) (hk : 0 ≤ k)
    (hheight : ∀ᵐ t ∂volume.restrict (Ioo a b), tail s R x₀ u t ≤ ENNReal.ofReal k)
    (p : ℝ≥0∞) :
    MemLp (fun t => (tail s R x₀ u t).toReal) p (volume.restrict (Ioo a b)) := by
  let um : SpaceTime d → ℝ := hum.mk u
  have humm : Measurable um := hum.measurable_mk
  have hslices := ae_slices_of_ae_spacetime_restrict hum.ae_eq_mk
  have htailMeas : AEStronglyMeasurable (fun t => (tail s R x₀ u t).toReal)
      (volume.restrict (Ioo a b)) := by
    apply ((measurable_tail_time s R x₀ humm).ennreal_toReal.aestronglyMeasurable.restrict).congr
    filter_upwards [hslices] with t ht
    have htu : (fun x => u (t, x)) =ᵐ[volume] (fun x => um (t, x)) := by
      simpa only [Measure.restrict_univ, EventuallyEq] using ht
    exact congrArg ENNReal.toReal (tail_congr_ae s R x₀ t htu).symm
  let : IsFiniteMeasure (volume.restrict (Ioo a b)) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  apply MemLp.of_bound htailMeas k
  filter_upwards [hheight] with t ht
  rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top ht
  simpa only [ENNReal.toReal_ofReal hk] using hreal

/-- A single time factor, rather than its square, is bounded by the compact
supremum of the actual positive trace. This is an energy-path estimate, with
no PDE or endpoint energy bound among its inputs. -/
theorem positiveTrace_timecut_mixedNorm_sq_le
    {d : ℕ} {s a b : ℝ} {D : Set (Space d)}
    (hD : MeasurableSet D) (hab : a ≤ b) :
    letI : NormedAddCommGroup (HsZero d s D) := inferInstance
    letI : InnerProductSpace ℝ (HsZero d s D) := inferInstance
    ∀ (P : ParabolicEnergy d s D (Ioo a b)) (v : SpaceTime d → ℝ)
      (_hP : ParabolicEnergy.Represents P v)
      (hlevel : ℝ → Lp ℝ 2 (volume.restrict D))
      (_hcont : ContinuousOn hlevel (Icc a b))
      (_htrace : ∀ᵐ t ∂volume.restrict (Ioo a b),
        HsZero.toL2Domain s D (P.val.1 t) = positivePartL2 (hlevel t))
      (zeta : ℝ → ℝ) (_hzeta : Continuous zeta)
      (_hrange : ∀ t, zeta t ∈ Icc (0 : ℝ) 1),
      (mixedLpNorm ∞ 2 (Ioo a b) univ (fun z => zeta z.1 * v z)) ^ 2 ≤
        ENNReal.ofReal (2 * traceWeightedSup a b zeta
          (fun t => positivePartL2 (hlevel t))) := by
  let : NormedAddCommGroup (HsZero d s D) := inferInstance
  let : InnerProductSpace ℝ (HsZero d s D) := inferInstance
  intro P v hP hlevel hcont htrace zeta hzeta hrange
  let hplus := fun t => positivePartL2 (hlevel t)
  have hplusCont : ContinuousOn hplus (Icc a b) :=
    positivePartL2_continuous.comp_continuousOn hcont
  have hspec := traceWeightedSup_spec hab zeta hzeta hplus hplusCont
  have hnormTrace : ∀ᵐ t ∂volume.restrict (Ioo a b), ‖hplus t‖ = ‖P.val.2 t‖ := by
    filter_upwards [htrace, P.property] with t ht hPt
    have hincl : parabolicEnergyInclusion d s D (P.val.1 t) =
        Hs.toL2 s (P.val.1 t : Hs d s) := rfl
    calc
      ‖hplus t‖ = ‖HsZero.toL2Domain s D (P.val.1 t)‖ := congrArg norm ht.symm
      _ = ‖Hs.toL2 s (P.val.1 t : Hs d s)‖ :=
        (HsZero.norm_toL2_eq_norm_toL2Domain s D hD (P.val.1 t)).symm
      _ = ‖parabolicEnergyInclusion d s D (P.val.1 t)‖ := congrArg norm hincl.symm
      _ = ‖P.val.2 t‖ := congrArg norm hPt
  have hzabs : ∀ t, |zeta t| ≤ 1 := fun t => by
    rw [abs_of_nonneg (hrange t).1]
    exact (hrange t).2
  have hbound : ∀ᵐ t ∂volume.restrict (Ioo a b),
      ‖zeta t • hplus t‖ ≤ Real.sqrt (2 * traceWeightedSup a b zeta hplus) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have hb := hspec.2.1 t (Ioo_subset_Icc_self ht)
    apply Real.le_sqrt_of_sq_le
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    linarith only [hb]
  have hn := EnergyIntersection.weighted_mixedLpNorm_le_of_trace_norm_bound
    (parabolicEnergyInclusion d s D) P v hP hplus hnormTrace
    zeta hzeta.measurable hzabs
    (Real.sqrt (2 * traceWeightedSup a b zeta hplus)) hbound
  calc
    (mixedLpNorm ∞ 2 (Ioo a b) univ (fun z => zeta z.1 * v z)) ^ 2 ≤
        (ENNReal.ofReal (Real.sqrt (2 * traceWeightedSup a b zeta hplus))) ^ 2 :=
      pow_le_pow_left₀ zero_le hn 2
    _ = ENNReal.ofReal (2 * traceWeightedSup a b zeta hplus) := by
      rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg _),
        Real.sq_sqrt (mul_nonneg (by norm_num) hspec.1)]

/-- The natural data portion of unit positive-level testing. Both cutoffs are
chosen before the solution and height. Tail L², source finiteness and the
actual time-cut global energy class are derived, not assumed. This theorem
contains no quantitative Caccioppoli estimate. -/
theorem publicWeak_unit_positiveLevel_cutoff_data_exists
    {d : ℕ} (hd : 0 < d) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hds : 2 * s < (d : ℝ)) (q r : ℝ≥0∞) (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hgap : 2 * s * invExponent q + (d : ℝ) * invExponent r < 2 * s) :
    ∃ Cchi : ℝ, 0 < Cchi ∧ ∃ Ctime : ℝ, 0 < Ctime ∧
      ∀ rho sigma : ℝ, 1 / 2 ≤ rho → rho < sigma → sigma ≤ 1 →
      ∃ (eta : Space d → ℝ) (zeta : ℝ → ℝ),
        ContDiff ℝ (↑(⊤ : ℕ∞)) eta ∧
        (∀ x, eta x ∈ Icc (0 : ℝ) 1) ∧
        (∀ x ∈ Metric.closedBall (0 : Space d) rho, eta x = 1) ∧
        HasCompactSupport eta ∧
        tsupport eta ⊆ Metric.ball (0 : Space d) ((rho + sigma) / 2) ∧
        LipschitzWith (Real.toNNReal (Cchi / (sigma - rho))) eta ∧
        ContDiff ℝ (↑(⊤ : ℕ∞)) zeta ∧ (∀ t, zeta t ∈ Icc (0 : ℝ) 1) ∧
        (∀ t, t ≤ -sigma ^ (2 * s) → zeta t = 0) ∧
        (∀ t, -rho ^ (2 * s) ≤ t → zeta t = 1) ∧
        (∀ t, |deriv zeta t| ≤ Ctime / (sigma - rho) ^ 2) ∧
      ∀ (Ω : Set (Space d)), IsOpen Ω → ∀ (lambda Lambda : ℝ) (K : Kernel d),
        IsEllipticKernel s lambda Lambda K → 0 < lambda → lambda ≤ Lambda →
      ∀ (u f : SpaceTime d → ℝ),
        IsWeakSolution s K (Ioo (-1) 0) (Ω ∩ Metric.ball (0 : Space d) 1) u f →
        u =ᵐ[volume.restrict (Ioo (-1) 0 ×ˢ (Metric.ball (0 : Space d) 1 \ Ω))] 0 →
      ∀ k : ℝ, 0 < k →
        mixedLpNorm q r (Ioo (-1) 0) (Ω ∩ Metric.ball (0 : Space d) 1) f ≤ ENNReal.ofReal k →
        (∀ᵐ t ∂volume.restrict (Ioo (-1) 0),
          tail s (1 / 2) (0 : Space d) u t ≤ ENNReal.ofReal k) →
      let I := Ioo (-sigma ^ (2 * s)) 0
      let E := Ω ∩ Metric.ball (0 : Space d) ((rho + 3 * sigma) / 4)
      letI : NormedAddCommGroup (HsZero d s E) := inferInstance
      letI : InnerProductSpace ℝ (HsZero d s E) := inferInstance
      ∃ (hlevel : ℝ → Lp ℝ 2 (volume.restrict E))
        (P W : ParabolicEnergy d s E I),
        ContinuousOn hlevel (Icc (-sigma ^ (2 * s)) 0) ∧
        (∀ᵐ t ∂volume.restrict I,
          (hlevel t : Space d → ℝ) =ᵐ[volume.restrict E]
            (fun x => eta x * (u (t, x) - k))) ∧
        ParabolicEnergy.Represents P (fun z => eta z.2 * levelPositivePart k (u z)) ∧
        (∀ᵐ t ∂volume.restrict I,
          HsZero.toL2Domain s E (P.val.1 t) = positivePartL2 (hlevel t)) ∧
        ParabolicEnergy.Represents W
          (fun z => zeta z.1 * (eta z.2 * levelPositivePart k (u z))) ∧
        mixedLpNorm ∞ 2 I univ
          (fun z => zeta z.1 * (eta z.2 * levelPositivePart k (u z))) < ∞ ∧
        (∫⁻ t in I, fractionalEnergy s univ univ
          (fun x => zeta t * (eta x * levelPositivePart k (u (t, x))))) < ∞ ∧
        MemLp (fun t => (tail s (1 / 2) (0 : Space d) u t).toReal) 2
          (volume.restrict I) ∧
        mixedLpNorm q r I (Ω ∩ Metric.ball (0 : Space d) 1) f < ∞ ∧
        (mixedLpNorm ∞ 2 I univ
          (fun z => zeta z.1 * (eta z.2 * levelPositivePart k (u z)))) ^ 2 ≤
          ENNReal.ofReal (2 * traceWeightedSup (-sigma ^ (2 * s)) 0 zeta
            (fun t => positivePartL2 (hlevel t))) := by
  have spatial := publicWeak_nestedCutoff_positiveLevel_coercive_weighted_balance_exists
    hd hs0 hs1 hds q r hq hr hgap
  refine spatial.elim ?_
  intro Cchi hCchi
  refine hCchi.2.elim ?_
  intro Cnear hCnear
  have temporal := exists_nested_parabolic_time_cutoff s hs0 hs1
  refine temporal.elim ?_
  intro Ctime htemporal
  have hCtime := htemporal.1
  have htime := htemporal.2
  refine ⟨Cchi, hCchi.1, Ctime, hCtime, ?_⟩
  intro rho sigma hhalf hrs hsigma
  have hgeometry := hCnear.2.2 (0 : Space d) 1 rho sigma (by norm_num) hhalf hrs hsigma
  refine hgeometry.elim ?_
  intro eta heta
  rcases heta with ⟨hsmooth, hrange, hone, hcompact, _hsupport, hsupport', hlip, hpaths⟩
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
  refine ⟨eta, zeta, hsmooth, hrange, hone, hcompact, hsupport', hlip,
    hzeta, hzrange, ?_, ?_, hzderiv', ?_⟩
  · intro t ht
    exact hzzero t (by simpa only [zero_sub] using ht)
  · intro t ht
    exact hzone t (by simpa only [zero_sub] using ht)
  intro Ω hΩ lambda Lambda K hK hlambda hLambda u f hu hzero k hk hfheight htailheight I E
  let : NormedAddCommGroup (HsZero d s E) := inferInstance
  let : InnerProductSpace ℝ (HsZero d s E) := inferInstance
  have hsigma0 : 0 < sigma := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) (hhalf.trans hrs.le)
  have hsigmapow : 0 < sigma ^ (2 * s) := Real.rpow_pos_of_pos hsigma0 _
  have hsigmapow1 : sigma ^ (2 * s) ≤ 1 := by
    simpa only [Real.one_rpow] using
      Real.rpow_le_rpow hsigma0.le hsigma (by positivity : 0 ≤ 2 * s)
  have hab : -sigma ^ (2 * s) < 0 := by linarith only [hsigmapow]
  have hI : I ⊆ Ioo (-1) 0 := fun t ht =>
    ⟨lt_of_le_of_lt (neg_le_neg hsigmapow1) ht.1, ht.2⟩
  have huI := IsWeakSolution.restrict_time s K (Ioo (-1) 0) I
    (Ω ∩ Metric.ball (0 : Space d) 1) u f hu isOpen_Ioo hI
  have hzeroI : u =ᵐ[volume.restrict (I ×ˢ (Metric.ball (0 : Space d) 1 \ Ω))] 0 :=
    ae_restrict_of_ae_restrict_of_subset (Set.prod_mono hI Subset.rfl) hzero
  have hfN : mixedLpNorm q r I (Ω ∩ Metric.ball (0 : Space d) 1) f < ∞ :=
    ((mixedLpNorm_mono_time q r hI _ f).trans hfheight).trans_lt ENNReal.ofReal_lt_top
  have htail1 := ordinaryTail_height_memLp s (1 / 2) (0 : Space d) (-1) 0 u
    hu.2.2.2.1 k hk.le htailheight 2
  have htailI : MemLp (fun t => (tail s (1 / 2) (0 : Space d) u t).toReal) 2
      (volume.restrict I) :=
    htail1.mono_measure (Measure.restrict_mono hI le_rfl)
  have actual := hpaths (-sigma ^ (2 * s)) 0 hab Ω hΩ lambda Lambda K hK
    hlambda hLambda u f huI hzeroI htailI hfN
  refine actual.elim ?_
  intro h hdata
  have levels := hdata.2.2 k hk.le
  refine levels.elim ?_
  intro cE afterC
  refine afterC.elim ?_
  intro hlevel afterH
  refine afterH.elim ?_
  intro P pdata
  have hcont := pdata.2.2.1
  have hshift := pdata.2.2.2.1
  have hPrep := pdata.2.2.2.2.2.1
  have hPdomain := pdata.2.2.2.2.2.2.1
  let v : SpaceTime d → ℝ := fun z => eta z.2 * levelPositivePart k (u z)
  have hzabs : ∀ t, |zeta t| ≤ 1 := fun t => by
    rw [abs_of_nonneg (hzrange t).1]
    exact (hzrange t).2
  let W : ParabolicEnergy d s E I :=
    EnergyIntersection.timeScalar P zeta hzeta.continuous.measurable hzabs
  have hWrep : ParabolicEnergy.Represents W (fun z => zeta z.1 * v z) :=
    parabolicEnergy_represents_timeScalar P v hPrep zeta hzeta.continuous.measurable hzabs
  have hAfin : mixedLpNorm ∞ 2 I univ (fun z => zeta z.1 * v z) < ∞ := by
    rw [EnergyIntersection.mixedNorm_eq (parabolicEnergyInclusion d s E) W hWrep]
    exact eNorm_lt_top
  have hEfin := parabolicEnergy_fractionalEnergy_lintegral_lt_top W
    (fun z => zeta z.1 * v z) hWrep
  have hsingle := positiveTrace_timecut_mixedNorm_sq_le
    (hΩ.inter Metric.isOpen_ball).measurableSet hab.le P v hPrep hlevel hcont hPdomain
    zeta hzeta.continuous hzrange
  exact ⟨hlevel, P, W, hcont, hshift, hPrep, hPdomain, hWrep,
    hAfin, hEfin, htailI, hfN, hsingle⟩

end MathLeanDirichletHeatKernelBounds.Internal.Interior
