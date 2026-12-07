/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Interior.OriginalRetainedTailEnergy
import MathLeanDirichletHeatKernelBounds.Internal.Interior.CenteredTimeCutoff
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.WeightedPowerTimeBounds
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.MixedL2Embedding
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Time integration of the retained tail at the half power, corresponding to
Kassmann2024-v2-main.tex:797--896. No tail-infimum or Harnack closure claim.
The numerical constants precede all geometry, kernels, solutions and epsilon.
-/

public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open MeasureTheory Set Filter
open MathLeanDirichletHeatKernelBounds.Internal
open MathLeanDirichletHeatKernelBounds.Internal.Variational
open scoped ENNReal NNReal Topology Interval

private theorem integrated_half_power_integrable
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {v : X → ℝ} (hv : MemLp v 2 μ) (hv0 : ∀ᵐ x ∂μ, 0 ≤ v x)
    {ε : ℝ} (hε : 0 < ε) :
    Integrable (fun x => (v x + ε) ^ (1 / 2 : ℝ)) μ := by
  let m : X → ℝ := hv.aestronglyMeasurable.mk v
  let V : X → ℝ := fun x => max (m x) 0 + ε
  have hm : Measurable m := hv.aestronglyMeasurable.measurable_mk
  have hV : Measurable V := (hm.max measurable_const).add measurable_const
  have hVpos (x : X) : 0 < V x :=
    add_pos_of_nonneg_of_pos (le_max_right _ _) hε
  have hrep : (fun x => v x + ε) =ᵐ[μ] V := by
    filter_upwards [hv.aestronglyMeasurable.ae_eq_mk, hv0] with x hx hx0
    dsimp only [V, m]
    rw [← hx, max_eq_left hx0]
  have hVlp : MemLp V 2 μ :=
    (memLp_congr_ae hrep).1 (hv.add (memLp_const ε))
  have hVsq : Integrable (fun x => V x ^ 2) μ := by
    simpa only [Real.norm_eq_abs, sq_abs] using
      hVlp.integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)
  have hpowmeas : Measurable (fun x => V x ^ (1 / 2 : ℝ)) := by
    have heq : (fun x => V x ^ (1 / 2 : ℝ)) =
        fun x => Real.exp ((1 / 2 : ℝ) * Real.log (V x)) := by
      funext x
      simpa only [mul_comm] using Real.rpow_def_of_pos (hVpos x) (1 / 2 : ℝ)
    rw [heq]
    exact Real.measurable_exp.comp (measurable_const.mul (Real.measurable_log.comp hV))
  have hmodel : Integrable (fun x => V x ^ (1 / 2 : ℝ)) μ := by
    apply Integrable.mono' ((integrable_const (1 : ℝ)).add hVsq)
      hpowmeas.aestronglyMeasurable
    filter_upwards [] with x
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (hVpos x).le _)]
    by_cases hx : V x ≤ 1
    · exact (Real.rpow_le_one (hVpos x).le hx (by norm_num)).trans
        (le_add_of_nonneg_right (sq_nonneg _))
    · have hp : V x ^ (1 / 2 : ℝ) ≤ V x ^ (2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (le_of_not_ge hx) (by norm_num)
      rw [Real.rpow_two] at hp
      exact hp.trans (le_add_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1))
  apply hmodel.congr
  filter_upwards [hrep] with x hx
  exact congrArg (fun q : ℝ => q ^ (1 / 2 : ℝ)) hx.symm

private theorem integrated_retained_tail_time
    {a b alpha C Ctime : ℝ} {H E M D chi : ℝ → ℝ}
    (hab : a < b) (halpha : 0 < alpha) (hC : 0 ≤ C)
    (hEint : Integrable E (volume.restrict (Ioo a b)))
    (hMouter : Integrable M (volume.restrict (Ioo a b)))
    (hM0 : ∀ᵐ t ∂volume.restrict (Ioo a b), 0 ≤ M t)
    (hH0 : ∀ t ∈ Icc a b, 0 ≤ H t)
    (hHM : ∀ᵐ t ∂volume.restrict (Ioo a b), H t ≤ M t)
    (hclosed : ∀ r t, r ∈ Icc a b → t ∈ Icc a b → r ≤ t →
      H t - H r + (1 / 2 : ℝ) * (∫ τ in r..t, E τ) = 0)
    (hDsm : AEStronglyMeasurable D (volume.restrict (Ioo a b)))
    (hD0 : ∀ᵐ t ∂volume.restrict (Ioo a b), 0 ≤ D t)
    (hspatial : ∀ᵐ t ∂volume.restrict (Ioo a b), alpha * D t ≤ -E t + C * M t)
    (hcoarse : ∀ᵐ t ∂volume.restrict (Ioo a b), E t ≤ C * M t)
    (hchi : ContDiff ℝ 1 chi) (hchiRange : ∀ t, chi t ∈ Icc (0 : ℝ) 1)
    (hchiOne : ∀ t ∈ Icc ((a + b) / 2 - (b - a) / 4) ((a + b) / 2 + (b - a) / 4), chi t = 1)
    (hchiZero : ∀ t ∉ Ioo ((a + b) / 2 - (b - a) / 2) ((a + b) / 2 + (b - a) / 2), chi t = 0)
    (hchiDeriv : ∀ t, |deriv chi t| ≤ Ctime / ((b - a) / 2 - (b - a) / 4)) :
    Integrable D (volume.restrict (Ioo a b)) ∧
      (∫ t in Ioo (a + (b - a) / 4) (a + 3 * (b - a) / 4), D t) ≤
        ((8 * Ctime / (b - a) + C) / alpha) * (∫ t in Ioo a b, M t) := by
  let I := Ioo a b
  let μ : Measure ℝ := volume.restrict I
  -- Integrability is DERIVED from the actual retained estimate, rather than
  -- requested as a supplied time-balance or quantitative-bound premise.
  have hDint : Integrable D μ := by
    apply Integrable.mono' ((hEint.abs.add (hMouter.const_mul C)).div_const alpha) hDsm
    filter_upwards [hspatial, hD0] with t ht hDt
    rw [Real.norm_eq_abs, abs_of_nonneg hDt]
    apply (le_div_iff₀ halpha).2
    have he : -E t ≤ |E t| := neg_le_abs _
    change D t * alpha ≤ |E t| + C * M t
    calc
      D t * alpha = alpha * D t := mul_comm _ _
      _ ≤ -E t + C * M t := ht
      _ ≤ |E t| + C * M t := add_le_add he le_rfl
  have hchiA : chi a = 0 := hchiZero a (by intro ht; linarith only [ht.1])
  have hchiB : chi b = 0 := hchiZero b (by intro ht; linarith only [ht.2])
  have hEInt : IntervalIntegrable E volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).mpr hEint
  have hMInt : IntervalIntegrable M volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).mpr hMouter
  have hbalance : ∀ rt tt, a ≤ rt → rt ≤ tt → tt ≤ b →
      H tt - H rt + (1 / 2 : ℝ) * (∫ t in rt..tt, E t) = 0 := by
    intro rt tt har hrt htb
    exact hclosed rt tt ⟨har, hrt.trans htb⟩ ⟨har.trans hrt, htb⟩ hrt
  have hweighted := (weighted_power_time_bounds H E M D chi hab
    (by norm_num : (1 / 2 : ℝ) ≠ 0) halpha hC hC hEInt hMInt hM0 hH0 hHM
    hbalance hDsm hD0 hspatial hcoarse hchi
    (fun t _ => (hchiRange t).1) hchiA hchiB).2
  have hchiInt : IntervalIntegrable (fun t => chi t * D t) volume a b :=
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).mpr hDint).continuousOn_mul
      hchi.continuous.continuousOn
  have hchiDint : Integrable (fun t => chi t * D t) μ :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).mp hchiInt
  have hderInt : Integrable (fun t => |deriv chi t| * M t) μ :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).mp
      (hMInt.continuousOn_mul hchi.continuous_deriv_one.continuousOn.abs)
  have hchiMint : Integrable (fun t => chi t * M t) μ :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).mp
      (hMInt.continuousOn_mul hchi.continuous.continuousOn)
  have hderBound : (∫ t, |deriv chi t| * M t ∂μ) ≤
      (4 * Ctime / (b - a)) * (∫ t, M t ∂μ) := by
    rw [← integral_const_mul]
    apply integral_mono_ae hderInt (hMouter.const_mul _)
    filter_upwards [hM0] with t ht
    apply mul_le_mul_of_nonneg_right _ ht
    have heq : Ctime / ((b - a) / 2 - (b - a) / 4) = 4 * Ctime / (b - a) := by
      rw [show (b - a) / 2 - (b - a) / 4 = (b - a) / 4 by ring,
        div_div_eq_mul_div]
      ring
    simpa only [heq] using hchiDeriv t
  have hchiMBound : (∫ t, chi t * M t ∂μ) ≤ ∫ t, M t ∂μ := by
    apply integral_mono_ae hchiMint hMouter
    filter_upwards [hM0] with t ht
    exact (mul_le_mul_of_nonneg_right (hchiRange t).2 ht).trans_eq (one_mul _)
  have hweightedSet : alpha * (∫ t, chi t * D t ∂μ) ≤
      2 * (∫ t, |deriv chi t| * M t ∂μ) + C * (∫ t, chi t * M t ∂μ) := by
    simpa only [show 1 / |(1 / 2 : ℝ)| = 2 by norm_num,
      intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo] using hweighted
  let J : Set ℝ := Ioo (a + (b - a) / 4) (a + 3 * (b - a) / 4)
  have hJI : J ⊆ I := by
    intro t ht
    constructor <;> dsimp only [J] at ht <;> linarith only [ht.1, ht.2, hab]
  have hJbound : (∫ t in J, D t) ≤ ∫ t, chi t * D t ∂μ := by
    have heq : (∫ t in J, D t) = ∫ t in J, chi t * D t := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      have hc : chi t = 1 := hchiOne t (by
        constructor <;> dsimp only [J] at ht <;> linarith only [ht.1, ht.2])
      rw [hc, one_mul]
    rw [heq]
    apply integral_mono_measure (Measure.restrict_mono hJI le_rfl) _ hchiDint
    filter_upwards [hD0] with t ht
    exact mul_nonneg (hchiRange t).1 ht
  refine ⟨hDint, ?_⟩
  change (∫ t in J, D t) ≤
    ((8 * Ctime / (b - a) + C) / alpha) * (∫ t, M t ∂μ)
  have hnum : (∫ t in J, D t) * alpha ≤
      (8 * Ctime / (b - a) + C) * (∫ t, M t ∂μ) := by
    calc
      (∫ t in J, D t) * alpha ≤ alpha * (∫ t, chi t * D t ∂μ) := by
        simpa only [mul_comm] using mul_le_mul_of_nonneg_left hJbound halpha.le
      _ ≤ 2 * (∫ t, |deriv chi t| * M t ∂μ) + C * (∫ t, chi t * M t ∂μ) := hweightedSet
      _ ≤ 2 * ((4 * Ctime / (b - a)) * (∫ t, M t ∂μ)) + C * (∫ t, M t ∂μ) :=
        add_le_add (mul_le_mul_of_nonneg_left hderBound (by norm_num))
          (mul_le_mul_of_nonneg_left hchiMBound hC)
      _ = (8 * Ctime / (b - a) + C) * (∫ t, M t ∂μ) := by ring
  rw [div_mul_eq_mul_div]
  exact (le_div_iff₀ halpha).2 hnum

/-- Actual unweighted retained-tail control on the proper middle half of the
original time interval. The coefficient is deliberately left in its explicit
geometric form; it is `(Cdata + 8*Ctime*R^(2*s)/(b-a))/ctail` for positive R.
All integrals here are raw original-solution integrals. -/
theorem publicWeak_original_integrated_retained_tail
    {d : ℕ} (hd : 0 < d) {s lambda Lambda : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1)
    (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda) :
    ∃ Cdata : ℝ, 0 < Cdata ∧ ∃ ctail : ℝ, 0 < ctail ∧
      ∃ Ctime : ℝ, 0 < Ctime ∧
      ∀ (x₀ : Space d) (rparent : ℝ), 0 < rparent →
      ∀ R : ℝ, 0 < R → R ≤ rparent / 4 →
      ∀ a b : ℝ, a < b → ∀ K : Kernel d,
      IsEllipticKernel s lambda Lambda K → ∀ u : SpaceTime d → ℝ,
      IsWeakSolution s K (Ioo a b) (Metric.ball x₀ (16 * rparent / 7)) u 0 →
      ∀ pTail : ℝ≥0∞, 2 ≤ pTail →
      tailTimeNorm pTail (Ioo a b) s (8 * rparent / 7) x₀ u < ∞ →
      (∀ᵐ z ∂volume.restrict (Ioo a b ×ˢ (univ : Set (Space d))), 0 ≤ u z) →
      ∀ ε : ℝ, 0 < ε →
      Integrable (fun t => (tail s R x₀ u t).toReal *
        (∫ x in Metric.ball x₀ (R / 2), (u (t, x) + ε) ^ (-1 / 2 : ℝ)))
        (volume.restrict (Ioo a b)) ∧
      (∫ t in Ioo (a + (b - a) / 4) (a + 3 * (b - a) / 4),
        (tail s R x₀ u t).toReal *
          (∫ x in Metric.ball x₀ (R / 2), (u (t, x) + ε) ^ (-1 / 2 : ℝ))) ≤
        ((8 * Ctime / (b - a) + Cdata * R ^ (-2 * s)) /
          (ctail * R ^ (-2 * s))) *
          (∫ t in Ioo a b, ∫ x in Metric.ball x₀ (2 * R),
            (u (t, x) + ε) ^ (1 / 2 : ℝ)) := by
  obtain ⟨Cchi, hCchi, Cdata, hCdata, ctail, hctail, hfamily⟩ :=
    publicWeak_original_retained_tail_energy hd hs0 hs1 hlambda hLambda
  obtain ⟨Ctime, hCtime, hplateau⟩ := exists_centered_time_cutoff
  refine ⟨Cdata, hCdata, ctail, hctail, Ctime, hCtime, ?_⟩
  intro x₀ rparent hrparent R hR hRparent a b hab K hK u hu pTail hpTail hTail hu0
  obtain ⟨eta, hsmooth, hrange, _hone, _hcompact, hsupp, _hlip, hPDE⟩ :=
    hfamily x₀ rparent hrparent R hR (by linarith only [hRparent, hrparent])
  obtain ⟨h, _hcont, htrace, _hh0, hdata⟩ :=
    hPDE a b hab K hK u hu pTail hpTail hTail hu0
  -- h is selected once, before epsilon; no second trace is constructed.
  intro ε hε
  obtain ⟨hMint, hEint, _hnegative, _hfinite, hTint, hAsm, _hAint,
      _hInvSlices, hretained, hHint, hH0, _hHac, hclosed⟩ := hdata ε hε
  dsimp only at hMint hEint hTint hAsm hretained hHint hH0 hclosed
  let I : Set ℝ := Ioo a b
  let μ : Measure ℝ := volume.restrict I
  let S : Set (Space d) := Metric.ball x₀ (2 * R)
  let B : Set (Space d) := Metric.ball x₀ (2 * rparent)
  let P : Set (Space d) := Metric.ball x₀ (16 * rparent / 7)
  let ν : Measure (Space d) := volume.restrict S
  let M : ℝ → ℝ := fun t => ∫ x in S, (u (t, x) + ε) ^ (1 / 2 : ℝ)
  let E : ℝ → ℝ := fun t => energyForm K t (fun x => u (t, x))
    (fun x => eta x ^ 2 * (u (t, x) + ε) ^ (-1 / 2 : ℝ))
  let D : ℝ → ℝ := fun t => (tail s R x₀ u t).toReal *
    (∫ x in Metric.ball x₀ (R / 2), (u (t, x) + ε) ^ (-1 / 2 : ℝ))
  let H : ℝ → ℝ := fun t => ∫ x in B,
    eta x ^ 2 * (((h t : Space d → ℝ) x + ε) ^ (1 / 2 : ℝ))
  let alpha : ℝ := ctail * R ^ (-2 * s)
  let C : ℝ := Cdata * R ^ (-2 * s)
  have halpha : 0 < alpha := mul_pos hctail (Real.rpow_pos_of_pos hR _)
  have hC : 0 ≤ C := (mul_pos hCdata (Real.rpow_pos_of_pos hR _)).le
  have hSP : S ⊆ P := by
    intro x hx
    have hx' : dist x x₀ < 2 * R := hx
    change dist x x₀ < 16 * rparent / 7
    linarith only [hx', hRparent, hrparent]
  have hSB : S ⊆ B := by
    intro x hx
    have hx' : dist x x₀ < 2 * R := hx
    change dist x x₀ < 2 * rparent
    linarith only [hx', hRparent, hrparent]
  have hsuppS : Function.support eta ⊆ S := by
    intro x hx
    have hx' : dist x x₀ < 3 * R / 4 := hsupp (subset_tsupport eta hx)
    change dist x x₀ < 2 * R
    linarith only [hx', hR]
  have hetaZero (x : Space d) (hx : x ∉ S) : eta x = 0 := by
    by_contra hne
    exact hx (hsuppS hne)
  have hHlocal (t : ℝ) : H t = ∫ x,
      eta x ^ 2 * (((h t : Space d → ℝ) x + ε) ^ (1 / 2 : ℝ)) ∂ν := by
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
      (show MeasurableSet B from Metric.isOpen_ball.measurableSet) hSB
    intro x hx
    rw [hetaZero x hx.2]
    simp only [zero_pow (by decide : 2 ≠ 0), zero_mul]
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have hum : AEStronglyMeasurable u
      (volume.restrict (I ×ˢ (univ : Set (Space d)))) := hu.2.2.2.1
  have humP : AEStronglyMeasurable u (volume.restrict (I ×ˢ P)) :=
    hum.mono_measure (Measure.restrict_mono (prod_mono_right (subset_univ P)) le_rfl)
  have huL2P : MemLp u 2 (volume.restrict (I ×ˢ P)) :=
    memLp_two_of_finite_mixedLpNorm 2 2 le_rfl le_rfl I measure_Ioo_lt_top
      P measure_ball_lt_top u humP hu.2.2.2.2.2.2.1
  have huL2 : MemLp u 2 (μ.prod ν) := by
    rw [← spacetime_restrict_eq_prod I S]
    exact huL2P.mono_measure (Measure.restrict_mono (prod_mono_right hSP) le_rfl)
  have hu0prod : ∀ᵐ z ∂μ.prod ν, 0 ≤ u z := by
    rw [← spacetime_restrict_eq_prod I S]
    exact ae_restrict_of_ae_restrict_of_subset
      (prod_mono_right (subset_univ S)) hu0
  have hpower : Integrable (fun z : SpaceTime d => (u z + ε) ^ (1 / 2 : ℝ))
      (μ.prod ν) := integrated_half_power_integrable huL2 hu0prod hε
  have hMouter : Integrable M μ := hpower.integral_prod_left
  have hMassSlices := hpower.prod_right_ae
  have huNonnegSlices : ∀ᵐ t ∂μ, ∀ᵐ x ∂volume, 0 ≤ u (t, x) := by
    simpa only [Measure.restrict_univ] using ae_slices_of_ae_spacetime_restrict hu0
  have hM0 : ∀ᵐ t ∂μ, 0 ≤ M t := by
    filter_upwards [huNonnegSlices] with t ht
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_of_ae ht] with x hx
    exact Real.rpow_nonneg (add_nonneg hx hε.le) _
  have hD0 : ∀ᵐ t ∂μ, 0 ≤ D t := by
    filter_upwards [huNonnegSlices] with t ht
    apply mul_nonneg ENNReal.toReal_nonneg
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_of_ae ht] with x hx
    exact Real.rpow_nonneg (add_nonneg hx hε.le) _
  have hDsm : AEStronglyMeasurable D μ := hTint.aestronglyMeasurable.mul hAsm
  have hHM : ∀ᵐ t ∂μ, H t ≤ M t := by
    filter_upwards [htrace, huNonnegSlices, hMassSlices, ae_restrict_mem measurableSet_Ioo]
      with t htr ht0 htint htI
    have htrS := ae_restrict_of_ae_restrict_of_subset hSB htr
    have hEq : (fun x => eta x ^ 2 * (((h t : Space d → ℝ) x + ε) ^ (1 / 2 : ℝ)))
        =ᵐ[ν] (fun x => eta x ^ 2 * (u (t, x) + ε) ^ (1 / 2 : ℝ)) := by
      filter_upwards [htrS] with x hx
      by_cases heta : eta x = 0
      · simp only [heta, zero_pow (by decide : 2 ≠ 0), zero_mul]
      · have hi : dist x x₀ < 2 * R := hsuppS heta
        have hp : ballCutoff x₀ (16 * rparent / 7) (by positivity) x = 1 := by
          apply ballCutoff_one
          change dist x x₀ ≤ (16 * rparent / 7) / 2
          linarith only [hi, hRparent, hrparent]
        rw [hx, hp, one_mul]
    have hlocalInt := (hHint t (Ioo_subset_Icc_self htI)).mono_measure
      (Measure.restrict_mono hSB le_rfl)
    calc
      H t = ∫ x, eta x ^ 2 * (u (t, x) + ε) ^ (1 / 2 : ℝ) ∂ν :=
        (hHlocal t).trans (integral_congr_ae hEq)
      _ ≤ M t := by
        apply integral_mono_ae (hlocalInt.congr hEq) htint
        filter_upwards [ae_restrict_of_ae ht0] with x hx0
        have hetaSq : eta x ^ 2 ≤ 1 := (givenScalarWeight_sq_mem_Icc eta hrange x).2
        exact (mul_le_mul_of_nonneg_right hetaSq
          (Real.rpow_nonneg (add_nonneg hx0 hε.le) _)).trans_eq (one_mul _)
  have hspatial : ∀ᵐ t ∂μ, alpha * D t ≤ -E t + C * M t := by
    filter_upwards [hretained, huNonnegSlices, hMassSlices] with t ht ht0 htint
    have hmass : (∫ x in Metric.ball x₀ R, (u (t, x) + ε) ^ (1 / 2 : ℝ)) ≤ M t := by
      apply integral_mono_measure (Measure.restrict_mono (Metric.ball_subset_ball (by linarith
        only [hR])) le_rfl)
        _ htint
      filter_upwards [ae_restrict_of_ae ht0] with x hx
      exact Real.rpow_nonneg (add_nonneg hx hε.le) _
    have hret : alpha * D t ≤ -E t + C *
        (∫ x in Metric.ball x₀ R, (u (t, x) + ε) ^ (1 / 2 : ℝ)) := by
      simpa only [alpha, D, E, C, mul_assoc] using ht
    exact hret.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hmass hC))
  have hcoarse : ∀ᵐ t ∂μ, E t ≤ C * M t := by
    filter_upwards [hspatial, hD0] with t ht hDt
    have hn := mul_nonneg halpha.le hDt
    linarith only [ht, hn]
  obtain ⟨chi, hchi, hchiRange, hchiOne, hchiZero, hchiDeriv⟩ :=
    hplateau ((a + b) / 2) ((b - a) / 4) ((b - a) / 2)
      (by linarith only [hab]) (by linarith only [hab])
  exact integrated_retained_tail_time hab halpha hC hEint hMouter hM0 hH0 hHM hclosed
    hDsm hD0 hspatial hcoarse (hchi.of_le (by norm_num)) hchiRange hchiOne hchiZero hchiDeriv

end MathLeanDirichletHeatKernelBounds.Internal.Interior

end
