/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Interior.ShiftedTailWeightedBalance
import MathLeanDirichletHeatKernelBounds.Internal.Interior.PositiveWeightedEndpoint
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Estimates.NestedTimeCutoff
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.LocalZeroRegionalEnergy
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The cutoff endpoint of the modified-level argument in
Kassmann2024-v2-main.tex:736--794. The exterior density has already cancelled
in the actual weighted balance. No iteration or local boundedness is asserted.
-/

@[expose] public section
noncomputable section
namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open MeasureTheory Set Filter
open MathLeanDirichletHeatKernelBounds.Internal
open MathLeanDirichletHeatKernelBounds.Internal.Variational
open scoped ENNReal NNReal Topology Interval

/-- Only the annular mass needs an AE, rather than endpoint, sign. The positive
representative is private to this scalar calculation; every integral below is
returned with the original density. -/
private theorem shiftedCutoff_endpoint_ae
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (a b : ℝ) (hab : a ≤ b)
    (h : ℝ → H) (hh : ContinuousOn h (Icc a b))
    (zeta : ℝ → ℝ) (hzeta : ContDiff ℝ 1 zeta)
    (hzrange : ∀ t, zeta t ∈ Icc (0 : ℝ) 1) (hza : zeta a = 0)
    (alpha nu beta : ℝ) (halpha : 0 < alpha) (hnu : 0 ≤ nu) (hbeta : 0 ≤ beta)
    (E M A : ℝ → ℝ)
    (hE : IntegrableOn E (Ioo a b) volume)
    (hM : IntegrableOn M (Ioo a b) volume)
    (hA : IntegrableOn A (Ioo a b) volume)
    (hE0 : ∀ t ∈ Icc a b, 0 ≤ E t)
    (hM0 : ∀ t ∈ Icc a b, 0 ≤ M t)
    (hA0 : ∀ᵐ t ∂volume.restrict (Ioo a b), 0 ≤ A t)
    (hbalance : ∀ e ∈ Icc a b,
      zeta e ^ 2 * ‖h e‖ ^ 2 / 2 - zeta a ^ 2 * ‖h a‖ ^ 2 / 2 +
        alpha * (∫ t in a..e, zeta t ^ 2 * E t) ≤
      (∫ t in a..e, deriv (fun t => zeta t ^ 2) t * (‖h t‖ ^ 2 / 2)) +
        nu * (∫ t in a..e, zeta t ^ 2 * M t) +
        beta * (∫ t in a..e, zeta t ^ 2 * A t)) :
    let D := (∫ t in a..b,
        |deriv (fun t => zeta t ^ 2) t| * (‖h t‖ ^ 2 / 2)) +
      nu * (∫ t in a..b, zeta t ^ 2 * M t) +
      beta * (∫ t in a..b, zeta t ^ 2 * A t)
    0 ≤ D ∧ traceWeightedSup a b zeta h ≤ D ∧
      alpha * (∫ t in a..b, zeta t ^ 2 * E t) ≤ D ∧
      IntervalIntegrable (fun t => zeta t ^ 2 * E t) volume a b := by
  let Aplus : ℝ → ℝ := fun t => max (A t) 0
  have heq : A =ᵐ[volume.restrict (Ioo a b)] Aplus := by
    filter_upwards [hA0] with t ht
    exact (max_eq_left ht).symm
  have hAp : IntegrableOn Aplus (Ioo a b) volume := hA.congr heq
  have hint : ∀ e ∈ Icc a b,
      (∫ t in a..e, zeta t ^ 2 * Aplus t) =
        ∫ t in a..e, zeta t ^ 2 * A t := by
    intro e he
    rw [intervalIntegral.integral_of_le he.1,
      intervalIntegral.integral_of_le he.1, integral_Ioc_eq_integral_Ioo,
      integral_Ioc_eq_integral_Ioo]
    apply integral_congr_ae
    have hsub : Ioo a e ⊆ Ioo a b := fun t ht => ⟨ht.1, ht.2.trans_le he.2⟩
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub heq] with t ht
    rw [ht]
  have hb : ∀ e ∈ Icc a b,
      zeta e ^ 2 * ‖h e‖ ^ 2 / 2 - zeta a ^ 2 * ‖h a‖ ^ 2 / 2 +
        alpha * (∫ t in a..e, zeta t ^ 2 * E t) ≤
      (∫ t in a..e, deriv (fun t => zeta t ^ 2) t * (‖h t‖ ^ 2 / 2)) +
        nu * (∫ t in a..e, zeta t ^ 2 * M t) +
        beta * (∫ t in a..e, zeta t ^ 2 * Aplus t) +
        ∫ t in a..e, zeta t ^ 2 * (0 : ℝ) := by
    intro e he
    rw [hint e he]
    simpa only [mul_zero, intervalIntegral.integral_zero, add_zero] using hbalance e he
  have hout := positiveWeightedEndpoint_sup_energy_le a b hab h hh zeta hzeta
    hzrange hza alpha nu beta halpha hnu hbeta E M Aplus (fun _ => 0)
    hE hM hAp (integrableOn_zero) hE0 hM0 (fun t _ => le_max_right _ _) hb
  dsimp only at hout ⊢
  rw [hint b (right_mem_Icc.mpr hab)] at hout
  simpa only [mul_zero, abs_zero, intervalIntegral.integral_zero, add_zero] using hout

/-- AE sections suffice. Raw endpoint sections are never identified with the
continuous trace. Slice integrability follows from that same AE equality. -/
private theorem shiftedCutoff_mixedNorm_sq_le
    {d : ℕ} {a b : ℝ} (hab : a ≤ b)
    (E : Set (Space d)) (hE : MeasurableSet E)
    (w : SpaceTime d → ℝ)
    (h : ℝ → Lp ℝ 2 (volume.restrict E))
    (hh : ContinuousOn h (Icc a b))
    (hrep : ∀ᵐ t ∂volume.restrict (Ioo a b),
      (h t : Space d → ℝ) =ᵐ[volume.restrict E] (fun x => w (t, x)))
    (hzero : ∀ t x, x ∉ E → w (t, x) = 0)
    (zeta : ℝ → ℝ) (hzeta : Continuous zeta)
    (hz0 : ∀ t, 0 ≤ zeta t) :
    (mixedLpNorm ∞ 2 (Ioo a b) univ (fun z => zeta z.1 * w z)) ^ 2 ≤
      ENNReal.ofReal (2 * traceWeightedSup a b zeta h) := by
  let G : ℝ → ℝ≥0∞ := fun t => ENNReal.ofReal (zeta t * ‖h t‖)
  have hGcont : ContinuousOn G (Icc a b) :=
    ENNReal.continuous_ofReal.comp_continuousOn (hzeta.continuousOn.mul hh.norm)
  have hGm : AEStronglyMeasurable G (volume.restrict (Ioo a b)) :=
    hGcont.aestronglyMeasurable_of_subset_isCompact isCompact_Icc
      measurableSet_Ioo Ioo_subset_Icc_self
  have hnorm : ∀ᵐ t ∂volume.restrict (Ioo a b),
      eLpNorm (fun x => zeta t * w (t, x)) 2 (volume.restrict univ) = G t := by
    filter_upwards [hrep] with t ht
    have hzeroAE : (fun x => w (t, x)) =ᵐ[volume.restrict (univ \ E)] 0 :=
      ae_restrict_of_forall_mem (MeasurableSet.univ.diff hE)
        (fun x hx => hzero t x hx.2)
    have hle := eLpNorm_localZero_le E univ hE (fun x => w (t, x)) hzeroAE
    have hge := eLpNorm_mono_measure (p := 2) (fun x => w (t, x))
      (Measure.restrict_mono_set volume (subset_univ E))
    have hfull : eLpNorm (fun x => w (t, x)) 2 (volume.restrict univ) =
        ENNReal.ofReal ‖h t‖ := by
      rw [le_antisymm hle hge, ← eLpNorm_congr_ae ht, ← Lp.eNorm_def,
        ← ofReal_norm]
    calc
      _ = ‖zeta t‖ₑ * eLpNorm (fun x => w (t, x)) 2 (volume.restrict univ) :=
        eLpNorm_const_smul (zeta t) (fun x => w (t, x)) 2 (volume.restrict univ)
      _ = G t := by
        rw [hfull, Real.eNorm_of_nonneg (hz0 t), ← ENNReal.ofReal_mul (hz0 t)]
  have hspec := traceWeightedSup_spec hab zeta hzeta h hh
  have hbound : ∀ᵐ t ∂volume.restrict (Ioo a b),
      ‖G t‖ₑ ≤ ENNReal.ofReal (Real.sqrt (2 * traceWeightedSup a b zeta h)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [eNorm_eq_self]
    apply ENNReal.ofReal_le_ofReal
    apply Real.le_sqrt_of_sq_le
    have hb := hspec.2.1 t (Ioo_subset_Icc_self ht)
    rw [mul_pow]
    linarith only [hb]
  have hn : mixedLpNorm ∞ 2 (Ioo a b) univ (fun z => zeta z.1 * w z) ≤
      ENNReal.ofReal (Real.sqrt (2 * traceWeightedSup a b zeta h)) := by
    unfold mixedLpNorm
    rw [eLpNorm_congr_ae hnorm, eLpNorm_exponent_top hGm]
    exact eLpNormEssSup_le_of_ae_eNorm_bound hbound
  calc
    _ ≤ ENNReal.ofReal (Real.sqrt (2 * traceWeightedSup a b zeta h)) ^ 2 :=
      pow_le_pow_left₀ zero_le hn 2
    _ = _ := by
      rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg _),
        Real.sq_sqrt (mul_nonneg (by norm_num) hspec.1)]

/-- Actual modified-level cutoff norm and integrated fractional energy. A
single primitive coefficient precedes all radii, and one original localized
continuous trace precedes all levels. No exterior-tail term remains in D. -/
theorem publicWeak_original_shiftedTail_cutoff_estimate_exists
    {d : ℕ} (hd : 0 < d) {s lambda Lambda : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hds : 2 * s < (d : ℝ))
    (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda) :
    ∃ Cchi : ℝ, 0 < Cchi ∧ ∃ Cstatic : ℝ, 0 < Cstatic ∧
    ∃ Ctime : ℝ, 0 < Ctime ∧
    ∀ rho sigma : ℝ, 1 / 2 ≤ rho → rho < sigma → sigma ≤ 3 / 4 →
    let theta := (rho + 3 * sigma) / 4
    let E := (univ : Set (Space d)) ∩ Metric.ball (0 : Space d) theta
    ∃ (eta : Space d → ℝ) (zeta : ℝ → ℝ),
      ContDiff ℝ (↑(⊤ : ℕ∞)) eta ∧
      (∀ x, eta x ∈ Icc (0 : ℝ) 1) ∧
      (∀ x ∈ Metric.closedBall 0 rho, eta x = 1) ∧
      HasCompactSupport eta ∧
      tsupport eta ⊆ Metric.ball 0 ((rho + theta) / 2) ∧
      tsupport eta ⊆ Metric.ball 0 ((rho + sigma) / 2) ∧
      LipschitzWith (Real.toNNReal (Cchi / (sigma - rho))) eta ∧
      ContDiff ℝ (↑(⊤ : ℕ∞)) zeta ∧
      (∀ t, zeta t ∈ Icc (0 : ℝ) 1) ∧
      (∀ t, t ≤ -sigma ^ (2 * s) → zeta t = 0) ∧
      (∀ t, -rho ^ (2 * s) ≤ t → zeta t = 1) ∧
      (∀ t, |deriv (fun t => zeta t ^ 2) t| ≤ Ctime / (sigma - rho) ^ 2) ∧
    ∀ (K : Kernel d), IsEllipticKernel s lambda Lambda K →
    ∀ (u : SpaceTime d → ℝ),
      IsWeakSolution s K (Ioo (-1) 0) (Metric.ball 0 (16 / 7)) u (fun _ => 0) →
      (∀ᵐ z ∂volume.restrict (Ioo (-1) 0 ×ˢ (univ : Set (Space d))), 0 ≤ u z) →
    ∀ pTail : ℝ≥0∞, 2 ≤ pTail →
      tailTimeNorm pTail (Ioo (-1) 0) s (8 / 7) 0 u < ∞ →
    let I := Ioo (-sigma ^ (2 * s)) 0
    let T : ℝ → ℝ := fun t => (tail s 1 0 u t).toReal
    let H : ℝ → ℝ := fun t => Cstatic * ∫ τ in (-1 : ℝ)..t, T τ
    let v : SpaceTime d → ℝ := fun z => u z - H z.1
    ContinuousOn H (Icc (-1) 0) ∧
    ∃ h : ℝ → Lp ℝ 2 (volume.restrict E),
      ContinuousOn h (Icc (-1) 0) ∧
      (∀ᵐ t ∂volume.restrict (Ioo (-1) 0),
        (h t : Space d → ℝ) =ᵐ[volume.restrict E] (fun x => eta x * v (t, x))) ∧
    ∀ k : ℝ, 0 ≤ k →
    ∃ (cE : Lp ℝ 2 (volume.restrict E))
      (hlevel : ℝ → Lp ℝ 2 (volume.restrict E)),
      (cE : Space d → ℝ) =ᵐ[volume.restrict E] (fun x => k * eta x) ∧
      hlevel = (fun t => h t - cE) ∧
      ContinuousOn hlevel (Icc (-1) 0) ∧
      (∀ᵐ t ∂volume.restrict I,
        (positivePartL2 (hlevel t) : Space d → ℝ) =ᵐ[volume.restrict E]
          (fun x => eta x * levelPositivePart k (v (t, x)))) ∧
    let w : SpaceTime d → ℝ := fun z => levelPositivePart k (v z)
    let M : ℝ → ℝ := fun t => ∫ x in Metric.ball 0 sigma, w (t, x) ^ 2
    let A : ℝ → ℝ := fun t =>
      (∫ x in Metric.ball 0 sigma, w (t, x)) * (∫ x in Metric.ball 0 1, u (t, x))
    let D := (∫ t in I, |deriv (fun t => zeta t ^ 2) t| *
        positivePartPotential (hlevel t)) +
      Cstatic * (sigma - rho) ^ (-2 * s) * (∫ t in I, zeta t ^ 2 * M t) +
      Cstatic * (sigma - rho) ^ (-((d : ℝ) + 2 * s)) *
        (∫ t in I, zeta t ^ 2 * A t)
    AEStronglyMeasurable (fun z => zeta z.1 * (eta z.2 * w z))
      (volume.restrict (I ×ˢ (univ : Set (Space d)))) ∧
    (∀ᵐ t ∂volume.restrict I,
      MemLp (fun x => eta x * w (t, x)) 2 (volume.restrict E) ∧
      fractionalEnergy s univ univ (fun x => eta x * w (t, x)) < ∞) ∧
    0 ≤ D ∧
    (mixedLpNorm ∞ 2 I univ (fun z => zeta z.1 * (eta z.2 * w z))) ^ 2 ≤
      ENNReal.ofReal (2 * D) ∧
    Integrable (fun t => zeta t ^ 2 *
      (fractionalEnergy s univ univ (fun x => eta x * w (t, x))).toReal)
      (volume.restrict I) ∧
    (lambda / 2) * (∫ t in I, zeta t ^ 2 *
      (fractionalEnergy s univ univ (fun x => eta x * w (t, x))).toReal) ≤ D := by
  obtain ⟨Cchi, hCchi, Cstatic, hCstatic, hfamily⟩ :=
    publicWeak_original_shiftedTail_weighted_cancelled_balance_exists
      hd hs0 hs1 hds hlambda hLambda
  obtain ⟨Ct, hCt, htime⟩ := exists_nested_parabolic_time_cutoff s hs0 hs1
  refine ⟨Cchi, hCchi, Cstatic, hCstatic, 2 * Ct, mul_pos (by norm_num) hCt, ?_⟩
  intro rho sigma hrho hrs hsigma theta E
  have hsigma1 : sigma ≤ 1 := hsigma.trans (by norm_num)
  obtain ⟨eta, hsmooth, hrange, hone, hcompact, hsupp, hsupp', hlip, hpaths⟩ :=
    hfamily rho sigma hrho hrs hsigma
  obtain ⟨zeta, hzeta, hzrange, hzzero, hzone, hzderiv⟩ :=
    htime 1 (by norm_num) rho sigma hrho hrs hsigma1 0
  have hz1 : ContDiff ℝ 1 zeta := hzeta.of_le (by simp)
  have hchi : ContDiff ℝ 1 (fun t => zeta t ^ 2) := hz1.pow 2
  have hzderiv' : ∀ t, |deriv zeta t| ≤ Ct / (sigma - rho) ^ 2 := by
    intro t
    simpa only [Real.one_rpow, mul_one] using hzderiv t
  have hchislope (t : ℝ) : |deriv (fun t => zeta t ^ 2) t| ≤ (2 * Ct) / (sigma - rho) ^ 2 := by
    simpa only [mul_div_assoc] using nestedTimeCutoff_sq_deriv_bound hz1 hzrange hzderiv' t
  refine ⟨eta, zeta, hsmooth, hrange, hone, hcompact, hsupp, hsupp', hlip,
    hzeta, hzrange, (fun t ht => hzzero t (by simpa only [zero_sub] using ht)),
    (fun t ht => hzone t (by simpa only [zero_sub] using ht)), hchislope, ?_⟩
  intro K hK u hu hu0 pTail hpTail htail I T H v
  obtain ⟨hHcont, _hH0, _hTfin, _hT2, h, hhcont, hhrep, hlevels⟩ :=
    hpaths K hK u hu hu0 pTail hpTail htail
  refine ⟨hHcont, h, hhcont, hhrep, ?_⟩
  have hsigma0 : 0 < sigma :=
    lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) (hrho.trans hrs.le)
  have hpow0 : 0 < sigma ^ (2 * s) := Real.rpow_pos_of_pos hsigma0 _
  have hpow1 : sigma ^ (2 * s) ≤ 1 := by
    simpa only [Real.one_rpow] using
      Real.rpow_le_rpow hsigma0.le hsigma1 (mul_nonneg (by norm_num) hs0.le)
  let a : ℝ := -sigma ^ (2 * s)
  have ha : a ∈ Icc (-1 : ℝ) 0 := ⟨neg_le_neg hpow1, (neg_nonpos.mpr hpow0.le)⟩
  have hab : a ≤ 0 := ha.2
  have hI : I ⊆ Ioo (-1 : ℝ) 0 := Ioo_subset_Ioo_left ha.1
  have hclosed : Icc a 0 ⊆ Icc (-1 : ℝ) 0 := Icc_subset_Icc_left ha.1
  have hza : zeta a = 0 := hzzero a (by simp only [a, zero_sub, le_refl])
  intro k hk
  obtain ⟨cE, hlevel, hcE, hlevelEq, hlevelCont, hpositive, _hlevel0,
      _hlevelAlgebra, hrefined, _hF, hEnergy, hM, hA, _hZ, _hsource, _hAC,
      hweighted⟩ := hlevels k hk
  have hposI := ae_restrict_of_ae_restrict_of_subset hI hpositive
  refine ⟨cE, hlevel, hcE, hlevelEq, hlevelCont, hposI, ?_⟩
  intro w M A D
  let hplus : ℝ → Lp ℝ 2 (volume.restrict E) :=
    fun t => positivePartL2 (hlevel t)
  -- Establish actual extended sectional finiteness before using real energy.
  have hsections : ∀ᵐ t ∂volume.restrict I,
      MemLp (fun x => eta x * w (t, x)) 2 (volume.restrict E) ∧
      fractionalEnergy s univ univ (fun x => eta x * w (t, x)) < ∞ := by
    filter_upwards [hposI, ae_restrict_of_ae_restrict_of_subset hI hrefined] with t ht hEt
    exact ⟨(Lp.memLp (hplus t)).ae_eq ht, hEt.2.2.2.1⟩
  let energy : ℝ → ℝ := fun t =>
    (fractionalEnergy s univ univ (fun x => eta x * w (t, x))).toReal
  have hplusCont : ContinuousOn hplus (Icc a 0) :=
    (positivePartL2_continuous.comp_continuousOn hlevelCont).mono hclosed
  have hpotential : ∀ t, positivePartPotential (hlevel t) = ‖hplus t‖ ^ 2 / 2 := by
    intro t
    change (1 / 2 : ℝ) * ‖hplus t‖ ^ 2 = ‖hplus t‖ ^ 2 / 2
    ring
  have hA0 : ∀ᵐ t ∂volume.restrict I, 0 ≤ A t := by
    have hslices : ∀ᵐ t ∂volume.restrict (Ioo (-1 : ℝ) 0),
        ∀ᵐ x ∂volume, 0 ≤ u (t, x) := by
      simpa only [Measure.restrict_univ] using ae_slices_of_ae_spacetime_restrict hu0
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hI hslices] with t ht
    exact mul_nonneg
      (integral_nonneg (fun x => (show 0 ≤ levelPositivePart k (v (t, x)) from
        le_max_right _ _)))
      (integral_nonneg_of_ae (ae_restrict_of_ae ht))
  have hbalance : ∀ e ∈ Icc a 0,
      zeta e ^ 2 * ‖hplus e‖ ^ 2 / 2 - zeta a ^ 2 * ‖hplus a‖ ^ 2 / 2 +
        (lambda / 2) * (∫ t in a..e, zeta t ^ 2 * energy t) ≤
      (∫ t in a..e, deriv (fun t => zeta t ^ 2) t * (‖hplus t‖ ^ 2 / 2)) +
        Cstatic * (sigma - rho) ^ (-2 * s) * (∫ t in a..e, zeta t ^ 2 * M t) +
        Cstatic * (sigma - rho) ^ (-((d : ℝ) + 2 * s)) *
          (∫ t in a..e, zeta t ^ 2 * A t) := by
    intro e he
    obtain ⟨_, _, _, _, _, _, _, hb⟩ :=
      hweighted a e ha (hclosed he) he.1 (fun t => zeta t ^ 2) hchi
    have hb' := hb (fun t _ => sq_nonneg (zeta t))
    simp_rw [hpotential] at hb'
    simpa only [mul_div_assoc] using hb'
  have hendpoint := shiftedCutoff_endpoint_ae a 0 hab hplus hplusCont
    zeta hz1 hzrange hza (lambda / 2)
    (Cstatic * (sigma - rho) ^ (-2 * s))
    (Cstatic * (sigma - rho) ^ (-((d : ℝ) + 2 * s)))
    (div_pos hlambda (by norm_num))
    (mul_nonneg hCstatic.le (Real.rpow_nonneg (sub_pos.mpr hrs).le _))
    (mul_nonneg hCstatic.le (Real.rpow_nonneg (sub_pos.mpr hrs).le _))
    energy M A (hEnergy.mono_measure (Measure.restrict_mono hI le_rfl))
      (hM.mono_measure (Measure.restrict_mono hI le_rfl))
      (hA.mono_measure (Measure.restrict_mono hI le_rfl))
    (fun t _ => ENNReal.toReal_nonneg)
    (fun t _ => integral_nonneg (fun x => sq_nonneg (w (t, x)))) hA0 hbalance
  have hconvert (f : ℝ → ℝ) : (∫ t in a..0, f t) = ∫ t in I, f t := by
    rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo]
  simp_rw [hconvert, ← hpotential] at hendpoint
  have hEset : MeasurableSet E := MeasurableSet.univ.inter Metric.isOpen_ball.measurableSet
  have hzero : ∀ t x, x ∉ E → eta x * w (t, x) = 0 := by
    intro t x hx
    have htheta : (rho + theta) / 2 ≤ theta := by dsimp only [theta]; linarith only [hrs]
    have heta : eta x = 0 := image_eq_zero_of_notMem_tsupport
      (fun ht => hx ⟨mem_univ x, Metric.ball_subset_ball htheta (hsupp ht)⟩)
    rw [heta, zero_mul]
  have hnorm := shiftedCutoff_mixedNorm_sq_le hab E hEset
    (fun z => eta z.2 * w z) hplus hplusCont hposI hzero zeta hzeta.continuous
    (fun t => (hzrange t).1)
  have hnormD : (mixedLpNorm ∞ 2 I univ
      (fun z => zeta z.1 * (eta z.2 * w z))) ^ 2 ≤ ENNReal.ofReal (2 * D) :=
    hnorm.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left hendpoint.2.1 (by norm_num)))
  have hHmeas : AEStronglyMeasurable H (volume.restrict I) :=
    hHcont.aestronglyMeasurable_of_subset_isCompact isCompact_Icc
      measurableSet_Ioo (fun t ht => hclosed (Ioo_subset_Icc_self ht))
  have hHjoint : AEStronglyMeasurable (fun z : SpaceTime d => H z.1)
      (volume.restrict (I ×ˢ (univ : Set (Space d)))) := by
    rw [spacetime_restrict_eq_prod I univ]
    exact hHmeas.comp_fst
  have humeas : AEStronglyMeasurable u
      (volume.restrict (I ×ˢ (univ : Set (Space d)))) :=
    hu.2.2.2.1.mono_measure (Measure.restrict_mono (prod_mono_left hI) le_rfl)
  have hwmeas : AEStronglyMeasurable w
      (volume.restrict (I ×ˢ (univ : Set (Space d)))) :=
    (levelPositivePart_lipschitz k).continuous.comp_aestronglyMeasurable
      (humeas.sub hHjoint)
  have hcutmeas : AEStronglyMeasurable (fun z => zeta z.1 * (eta z.2 * w z))
      (volume.restrict (I ×ˢ (univ : Set (Space d)))) :=
    (hzeta.continuous.measurable.comp measurable_fst).aestronglyMeasurable.mul
      ((hsmooth.continuous.measurable.comp measurable_snd).aestronglyMeasurable.mul hwmeas)
  have hweightedEnergy : Integrable (fun t => zeta t ^ 2 * energy t)
      (volume.restrict I) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).1 hendpoint.2.2.2
  exact ⟨hcutmeas, hsections, hendpoint.1, hnormD, hweightedEnergy, hendpoint.2.2.1⟩

end MathLeanDirichletHeatKernelBounds.Internal.Interior
