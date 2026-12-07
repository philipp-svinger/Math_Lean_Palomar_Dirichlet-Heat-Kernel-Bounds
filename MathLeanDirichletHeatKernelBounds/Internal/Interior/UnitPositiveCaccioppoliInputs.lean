/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Interior.EnergyForcingAbsorption
public import MathLeanDirichletHeatKernelBounds.Internal.Interior.MixedIterationIdentities
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.PositivePartPotential
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! Literal cutoff forcing, trace-mass, time-derivative, source-slice, and
gap-power inputs for the unit positive-level estimate. The complete raw RHS
upper bound and its final PDE energy absorption are separate steps. -/

@[expose] public section
noncomputable section
namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open MeasureTheory Set Filter
open MathLeanDirichletHeatKernelBounds.Internal
open MathLeanDirichletHeatKernelBounds.Internal.Variational
open scoped Topology ENNReal NNReal Interval

private theorem unitFinal_cutoff_domination (z e v : ℝ)
    (hz : z ∈ Icc (0 : ℝ) 1) (he : e ∈ Icc (0 : ℝ) 1) (hv : 0 ≤ v) :
    ‖z ^ 2 * (e ^ 2 * v)‖ ≤ ‖z * (e * v)‖ := by
  have hzsq : z ^ 2 ≤ z := by
    nlinarith only [mul_nonneg hz.1 (sub_nonneg.mpr hz.2)]
  have hesq : e ^ 2 ≤ e := by
    nlinarith only [mul_nonneg he.1 (sub_nonneg.mpr he.2)]
  have hp := mul_le_mul hzsq hesq (sq_nonneg e) hz.1
  have hpv := mul_le_mul_of_nonneg_right hp hv
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (sq_nonneg z) (mul_nonneg (sq_nonneg e) hv)),
    abs_of_nonneg (mul_nonneg hz.1 (mul_nonneg he.1 hv))]
  simpa only [mul_assoc] using hpv

/-- The actual squared-cutoff positive-level source test is absorbed by the
energy of the single-cutoff positive level. The hats are the literal strict
mixed-iteration hats, and the indicator in the conclusion uses the actual
representative. Energy-class finiteness is the natural analytic input; no
energy bound or critical mixed-norm finiteness is assumed. -/
theorem positiveLevel_cutoff_forcing_energy_absorb
    {d : ℕ} (s : ℝ) (hs : 0 < s ∧ s < 1) (hds : 2 * s < (d : ℝ)) :
    ∃ C : ℝ, 0 < C ∧
    ∀ (q r q' r' : ℝ≥0∞)
      [ENNReal.HolderConjugate q q'] [ENNReal.HolderConjugate r r']
      (_hgap : 2 * s * invExponent q + (d : ℝ) * invExponent r < 2 * s),
    let κ := (2 * s - 2 * s * invExponent q - (d : ℝ) * invExponent r) / (d : ℝ)
    let Q := ENNReal.ofReal (2 * (1 + κ) / (1 - invExponent q))
    let P := ENNReal.ofReal (2 * (1 + κ) / (1 - invExponent r))
    ∀ (I : Set ℝ) (D : Set (Space d)) (_hI : volume I < ∞) (_hD : volume D < ∞)
      (eta : Space d → ℝ) (_heta : Measurable eta)
      (_hetaRange : ∀ x, eta x ∈ Icc (0 : ℝ) 1)
      (zeta : ℝ → ℝ) (_hzeta : Measurable zeta)
      (_hzetaRange : ∀ t, zeta t ∈ Icc (0 : ℝ) 1)
      (u f : SpaceTime d → ℝ)
      (_hu : AEStronglyMeasurable u (volume.restrict (I ×ˢ univ)))
      (_hf : AEStronglyMeasurable f (volume.restrict (I ×ˢ D)))
      (k : ℝ) (_hk : 0 < k)
      (_hfheight : mixedLpNorm q r I D f ≤ ENNReal.ofReal k)
      (_hwA : mixedLpNorm ∞ 2 I univ
        (fun z => zeta z.1 * (eta z.2 * levelPositivePart k (u z))) < ∞)
      (_hwE : (∫⁻ t in I, fractionalEnergy s univ univ
        (fun x => zeta t * (eta x * levelPositivePart k (u (t, x))))) < ∞),
    mixedLpNorm Q P I D
      (fun z => zeta z.1 ^ 2 * (eta z.2 ^ 2 * levelPositivePart k (u z))) < ∞ ∧
    ∀ epsilon : ℝ, 0 < epsilon →
      (∫⁻ z in I ×ˢ D,
        ‖f z * (zeta z.1 ^ 2 * (eta z.2 ^ 2 * levelPositivePart k (u z)))‖ₑ) ≤
        ENNReal.ofReal epsilon *
          ((mixedLpNorm ∞ 2 I univ
              (fun z => zeta z.1 * (eta z.2 * levelPositivePart k (u z)))) ^ 2 +
            ∫⁻ t in I, fractionalEnergy s univ univ
              (fun x => zeta t * (eta x * levelPositivePart k (u (t, x))))) +
        ENNReal.ofReal (C / epsilon) * ENNReal.ofReal (k ^ 2) *
          (volume D ^ (1 / P.toReal) * volume I ^ (1 / Q.toReal)) ^ (2 * κ) *
            (mixedLpNorm Q P I D (fun z => if k < u z then (1 : ℝ) else 0)) ^
              (2 * (1 + κ)) := by
  have analytic := mixed_holder_active_set_energy_absorb s hs hds
  refine analytic.elim ?_
  intro C hC
  refine ⟨C, hC.1, ?_⟩
  intro q r q' r' instq instr hgap κ Q P I D hI hD
    eta heta hetaRange zeta hzeta hzetaRange u f hu hf k hk hfheight hwA hwE
  have factory := strict_mixed_iteration_holder_exponents
    (d : ℝ) s hs.1 hds q r q' r' hgap
  rcases factory with ⟨hκ, _hq'fin, _hr'fin, hQ, hQfin, hP, hPfin,
    _hU, _hUfin, _hV, _hVfin, _hPcap, hcritical, htripleQ, htripleP⟩
  have identities := strict_mixed_iteration_holder_identities
    (d : ℝ) s hs.1 hds q r q' r' hgap
  let : ENNReal.HolderTriple Q (Q / ENNReal.ofReal (1 + 2 * κ)) q' :=
    (congrArg (fun U : ℝ≥0∞ => ENNReal.HolderTriple Q U q') identities.2.2.1).mp htripleQ
  let : ENNReal.HolderTriple P (P / ENNReal.ofReal (1 + 2 * κ)) r' :=
    (congrArg (fun V : ℝ≥0∞ => ENNReal.HolderTriple P V r') identities.2.2.2).mp htripleP
  let w : SpaceTime d → ℝ :=
    fun z => zeta z.1 * (eta z.2 * levelPositivePart k (u z))
  let test : SpaceTime d → ℝ :=
    fun z => zeta z.1 ^ 2 * (eta z.2 ^ 2 * levelPositivePart k (u z))
  have hlevelMeas : AEStronglyMeasurable (fun z => levelPositivePart k (u z))
      (volume.restrict (I ×ˢ univ)) :=
    (levelPositivePart_lipschitz k).continuous.comp_aestronglyMeasurable hu
  have hwMeas : AEStronglyMeasurable w (volume.restrict (I ×ˢ univ)) :=
    ((hzeta.comp measurable_fst).aestronglyMeasurable).mul
      (((heta.comp measurable_snd).aestronglyMeasurable).mul hlevelMeas)
  have htestGlobal : AEStronglyMeasurable test (volume.restrict (I ×ˢ univ)) :=
    (((hzeta.comp measurable_fst).pow_const 2).aestronglyMeasurable).mul
      ((((heta.comp measurable_snd).pow_const 2).aestronglyMeasurable).mul hlevelMeas)
  have htestMeas : AEStronglyMeasurable test (volume.restrict (I ×ˢ D)) :=
    htestGlobal.mono_measure (Measure.restrict_mono
      (Set.prod_mono (Subset.refl I) (subset_univ D)) le_rfl)
  have hdom : ∀ᵐ z ∂volume.restrict (I ×ˢ D), ‖test z‖ ≤ ‖w z‖ := by
    filter_upwards [] with z
    exact unitFinal_cutoff_domination (zeta z.1) (eta z.2) (levelPositivePart k (u z))
      (hzetaRange z.1) (hetaRange z.2) (by
        unfold levelPositivePart
        exact le_max_right _ _)
  let um : SpaceTime d → ℝ := hu.mk u
  let S : Set (SpaceTime d) := {z | k < um z}
  have hum : Measurable um := hu.measurable_mk
  have hS : MeasurableSet S := measurableSet_lt measurable_const hum
  have hueq : u =ᵐ[volume.restrict (I ×ˢ D)] um :=
    ae_restrict_of_ae_restrict_of_subset
      (Set.prod_mono (Subset.refl I) (subset_univ D)) hu.ae_eq_mk
  have htestSupport : S.indicator test =ᵐ[volume.restrict (I ×ˢ D)] test := by
    filter_upwards [hueq] with z hz
    by_cases hzS : z ∈ S
    · exact indicator_of_mem hzS test
    · have hnot : ¬ k < u z := by
        intro hlt
        exact hzS (by change k < um z; exact hz ▸ hlt)
      have hlevelZero : levelPositivePart k (u z) = 0 := by
        unfold levelPositivePart
        exact max_eq_right (sub_nonpos.mpr (le_of_not_gt hnot))
      simp only [indicator_of_notMem hzS, test, hlevelZero, mul_zero]
  have hIndicator : S.indicator (fun _ => (1 : ℝ)) =ᵐ[volume.restrict (I ×ˢ D)]
      (fun z => if k < u z then (1 : ℝ) else 0) := by
    filter_upwards [hueq] with z hz
    simp only [S, indicator_apply, mem_ofPred_eq, hz]
  have hIndicatorNorm := mixedLpNorm_congr_ae Q P I D hIndicator
  have hfN : mixedLpNorm q r I D f < ∞ := hfheight.trans_lt ENNReal.ofReal_lt_top
  have absorbed := hC.2 q r q' r' Q P κ hκ
    (ne_of_gt (zero_lt_two.trans hQ)) hQfin.ne
    (ne_of_gt (zero_lt_two.trans hP)) hPfin.ne hQ.le hP.le hcritical
    I D hI hD S hS f test w hf htestMeas hwMeas hdom hfN hwA hwE
  refine ⟨absorbed.1, ?_⟩
  intro epsilon hepsilon
  have hb := absorbed.2 epsilon hepsilon
  have hleft : (∫⁻ z in I ×ˢ D, ‖f z * S.indicator test z‖ₑ) =
      ∫⁻ z in I ×ˢ D, ‖f z * test z‖ₑ := by
    apply lintegral_congr_ae
    filter_upwards [htestSupport] with z hz
    exact congrArg (fun y : ℝ => ‖f z * y‖ₑ) hz
  rw [hleft, hIndicatorNorm] at hb
  have hfSquare : (mixedLpNorm q r I D f) ^ 2 ≤ ENNReal.ofReal (k ^ 2) := by
    calc
      _ ≤ (ENNReal.ofReal k) ^ 2 := pow_le_pow_left₀ zero_le hfheight 2
      _ = ENNReal.ofReal (k ^ 2) := (ENNReal.ofReal_pow hk.le 2).symm
  exact hb.trans (add_le_add le_rfl
    (mul_le_mul' (mul_le_mul' (mul_le_mul' le_rfl hfSquare) le_rfl) le_rfl))

private theorem unitFinal_norm_sq_integral {α : Type*} [MeasurableSpace α]
    {μ : Measure α} (g : α → ℝ) (hg : MemLp g 2 μ) :
    (eLpNorm g 2 μ).toReal ^ 2 = ∫ x, g x ^ 2 ∂μ := by
  have hnorm : eLpNorm g 2 μ = ENNReal.ofReal (Real.sqrt (∫ x, ‖g x‖ ^ 2 ∂μ)) := by
    have h := hg.eLpNorm_eq_integral_rpow_norm
      (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
    simpa [Real.sqrt_eq_rpow] using h
  rw [hnorm, ENNReal.toReal_ofReal (Real.sqrt_nonneg _), Real.sq_sqrt]
  · simp only [Real.norm_eq_abs, sq_abs]
  · exact integral_nonneg (fun x => sq_nonneg ‖g x‖)

/-- The actual positive trace of a spatial cutoff has at most one half of the
regional squared level mass, on the common a.e. time event. Only literal
section identities and natural local L² sections are used. -/
theorem positiveLevel_cutoff_trace_potential_le_mass
    {d : ℕ} (I : Set ℝ) (E N : Set (Space d)) (hEN : E ⊆ N)
    (eta : Space d → ℝ) (hrange : ∀ x, eta x ∈ Icc (0 : ℝ) 1)
    (u : SpaceTime d → ℝ) (k : ℝ)
    (hlevel : ℝ → Lp ℝ 2 (volume.restrict E))
    (hsections : ∀ᵐ t ∂volume.restrict I,
      (positivePartL2 (hlevel t) : Space d → ℝ) =ᵐ[volume.restrict E]
        (fun x => eta x * levelPositivePart k (u (t, x))))
    (hlocal : ∀ᵐ t ∂volume.restrict I,
      MemLp (fun x => levelPositivePart k (u (t, x))) 2 (volume.restrict N)) :
    ∀ᵐ t ∂volume.restrict I,
      positivePartPotential (hlevel t) ≤
        (1 / 2 : ℝ) * (∫ x in N, levelPositivePart k (u (t, x)) ^ 2) := by
  filter_upwards [hsections, hlocal] with t ht hlocalT
  have hnorm : eLpNorm (positivePartL2 (hlevel t)) 2 (volume.restrict E) ≤
      eLpNorm (fun x => levelPositivePart k (u (t, x))) 2 (volume.restrict N) := by
    calc
      _ = eLpNorm (fun x => eta x * levelPositivePart k (u (t, x))) 2
          (volume.restrict E) := eLpNorm_congr_ae ht
      _ ≤ eLpNorm (fun x => levelPositivePart k (u (t, x))) 2
          (volume.restrict E) := by
        apply eLpNorm_mono_ae ((Lp.aestronglyMeasurable (positivePartL2 (hlevel t))).congr ht)
        filter_upwards [] with x
        rw [norm_mul]
        have hη : ‖eta x‖ ≤ 1 := by
          rw [Real.norm_eq_abs, abs_of_nonneg (hrange x).1]
          exact (hrange x).2
        exact mul_le_of_le_one_left (norm_nonneg _) hη
      _ ≤ _ := eLpNorm_mono_measure _ (Measure.restrict_mono_set volume hEN)
  have hr := ENNReal.toReal_mono hlocalT.eLpNorm_lt_top.ne hnorm
  have htraceNorm : ‖positivePartL2 (hlevel t)‖ ≤
      (eLpNorm (fun x => levelPositivePart k (u (t, x))) 2 (volume.restrict N)).toReal := by
    simpa only [← Lp.norm_def] using hr
  have hsquare := pow_le_pow_left₀ (norm_nonneg (positivePartL2 (hlevel t))) htraceNorm 2
  rw [unitFinal_norm_sq_integral _ hlocalT] at hsquare
  exact mul_le_mul_of_nonneg_left hsquare (by norm_num : (0 : ℝ) ≤ 1 / 2)

/-- The derivative term in the raw RHS is controlled by the actual regional
level mass. The trace identity and local integrability are natural data, not
an endpoint or energy-response estimate. -/
theorem positiveLevel_cutoff_timeDerivative_le_mass
    {d : ℕ} (a b : ℝ) (hab : a ≤ b)
    (E N : Set (Space d)) (hEN : E ⊆ N)
    (eta : Space d → ℝ) (hrange : ∀ x, eta x ∈ Icc (0 : ℝ) 1)
    (u : SpaceTime d → ℝ) (k : ℝ)
    (hlevel : ℝ → Lp ℝ 2 (volume.restrict E))
    (hcont : ContinuousOn hlevel (Icc a b))
    (hsections : ∀ᵐ t ∂volume.restrict (Ioo a b),
      (positivePartL2 (hlevel t) : Space d → ℝ) =ᵐ[volume.restrict E]
        (fun x => eta x * levelPositivePart k (u (t, x))))
    (hlocal : ∀ᵐ t ∂volume.restrict (Ioo a b),
      MemLp (fun x => levelPositivePart k (u (t, x))) 2 (volume.restrict N))
    (hmass : IntegrableOn (fun t => ∫ x in N, levelPositivePart k (u (t, x)) ^ 2)
      (Ioo a b) volume)
    (zeta : ℝ → ℝ) (hzeta : ContDiff ℝ 1 zeta)
    (hzrange : ∀ t, zeta t ∈ Icc (0 : ℝ) 1)
    (Ctime delta : ℝ) (hCtime : 0 ≤ Ctime) (hdelta : 0 < delta)
    (hderiv : ∀ t, |deriv zeta t| ≤ Ctime / delta ^ 2) :
    IntervalIntegrable (fun t => |deriv (fun t => zeta t ^ 2) t| *
      positivePartPotential (hlevel t)) volume a b ∧
    (∫ t in a..b, |deriv (fun t => zeta t ^ 2) t| * positivePartPotential (hlevel t)) ≤
      (Ctime / delta ^ 2) *
        (∫ t in a..b, ∫ x in N, levelPositivePart k (u (t, x)) ^ 2) := by
  let L := Ctime / delta ^ 2
  have hL : 0 ≤ L := div_nonneg hCtime (sq_pos_of_pos hdelta).le
  have hsquareDeriv : ∀ t, |deriv (fun t => zeta t ^ 2) t| ≤ 2 * L := by
    intro t
    have hd := (hzeta.differentiable (by norm_num) t).hasDerivAt.pow 2
    have hd' : deriv (fun t => zeta t ^ 2) t = 2 * zeta t * deriv zeta t := by
      change HasDerivAt (fun t => zeta t ^ 2) _ t at hd
      simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one] using hd.deriv
    rw [hd', abs_mul, abs_of_nonneg (mul_nonneg (by norm_num) (hzrange t).1)]
    calc
      (2 * zeta t) * |deriv zeta t| ≤ (2 * zeta t) * L :=
        mul_le_mul_of_nonneg_left (hderiv t)
          (mul_nonneg (by norm_num) (hzrange t).1)
      _ ≤ 2 * L := mul_le_mul_of_nonneg_right (by linarith only [(hzrange t).2]) hL
  have hpotentialCont : ContinuousOn (fun t => positivePartPotential (hlevel t))
      (Icc a b) := by
    change ContinuousOn (fun t => (1 / 2 : ℝ) * ‖positivePartL2 (hlevel t)‖ ^ 2) _
    exact continuousOn_const.mul ((positivePartL2_continuous.comp_continuousOn hcont).norm.pow 2)
  have hleftCont := ((hzeta.pow 2).continuous_deriv_one.abs.continuousOn).mul hpotentialCont
  have hleft : IntegrableOn (fun t => |deriv (fun t => zeta t ^ 2) t| *
      positivePartPotential (hlevel t)) (Ioo a b) volume :=
    (hleftCont.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  have hpot := positiveLevel_cutoff_trace_potential_le_mass
    (Ioo a b) E N hEN eta hrange u k hlevel hsections hlocal
  have hpoint : ∀ᵐ t ∂volume.restrict (Ioo a b),
      |deriv (fun t => zeta t ^ 2) t| * positivePartPotential (hlevel t) ≤
        L * (∫ x in N, levelPositivePart k (u (t, x)) ^ 2) := by
    filter_upwards [hpot] with t ht
    have hpot0 : 0 ≤ positivePartPotential (hlevel t) := by
      unfold positivePartPotential
      positivity
    have hfirst := mul_le_mul_of_nonneg_right (hsquareDeriv t) hpot0
    have hsecond := mul_le_mul_of_nonneg_left ht
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hL)
    linarith only [hfirst, hsecond]
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioo_of_le hab).2 hleft, ?_⟩
  have hi := integral_mono_ae hleft (hmass.const_mul L) hpoint
  simpa only [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo,
    integral_const_mul] using hi

/-- The absolute signed source slice retained in the raw PDE bound is
controlled by the actual spacetime integral norm. Integrability is the actual
weighted-source integrability supplied by the weighted balance. -/
theorem weighted_source_slice_abs_le_lintegral_norm
    {d : ℕ} (a b : ℝ) (hab : a ≤ b) (D : Set (Space d))
    (g : SpaceTime d → ℝ) (chi : ℝ → ℝ)
    (hg : Integrable (fun z => chi z.1 * g z)
      (volume.restrict (Ioo a b ×ˢ D))) :
    ENNReal.ofReal (∫ t in a..b, |chi t * (∫ x in D, g (t, x))|) ≤
      ∫⁻ z in Ioo a b ×ˢ D, ‖chi z.1 * g z‖ₑ := by
  have hgprod : Integrable (fun z : SpaceTime d => chi z.1 * g z)
      ((volume.restrict (Ioo a b)).prod (volume.restrict D)) := by
    rw [← spacetime_restrict_eq_prod]
    exact hg
  rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo]
  calc
    _ = ENNReal.ofReal (∫ t in Ioo a b, ‖∫ x in D, chi t * g (t, x)‖) := by
      congr 1
      apply integral_congr_ae
      filter_upwards [] with t
      rw [integral_const_mul, Real.norm_eq_abs]
    _ ≤ ENNReal.ofReal (∫ t in Ioo a b, ∫ x in D, ‖chi t * g (t, x)‖) := by
      apply ENNReal.ofReal_le_ofReal
      exact integral_mono_ae hgprod.integral_prod_left.norm hgprod.integral_norm_prod_left
        (Eventually.of_forall fun t => norm_integral_le_integral_norm _)
    _ = ENNReal.ofReal (∫ z, ‖chi z.1 * g z‖
        ∂((volume.restrict (Ioo a b)).prod (volume.restrict D))) :=
      congrArg ENNReal.ofReal (integral_prod _ hgprod.norm).symm
    _ = ∫⁻ z, ‖chi z.1 * g z‖ₑ
        ∂((volume.restrict (Ioo a b)).prod (volume.restrict D)) :=
      ofReal_integral_norm_eq_lintegral_eNorm hgprod
    _ = _ := by rw [spacetime_restrict_eq_prod]

/-- The gap power `-(d + 2)` controls the time, near, and far errors, including in dimension one. -/
theorem unit_positiveLevel_gap_powers_le {d : ℕ} (s : ℝ) (hs1 : s < 1)
    (rho sigma : ℝ) (hhalf : 1 / 2 ≤ rho) (hrs : rho < sigma) (hsigma : sigma ≤ 1) :
    (sigma - rho) ^ (-2 : ℝ) ≤ (sigma - rho) ^ (-((d : ℝ) + 2)) ∧
    (sigma - rho) ^ (-2 * s) ≤ (sigma - rho) ^ (-((d : ℝ) + 2)) ∧
    (sigma - rho) ^ (-((d : ℝ) + 2 * s)) ≤
      (sigma - rho) ^ (-((d : ℝ) + 2)) := by
  have hg : 0 < sigma - rho := sub_pos.mpr hrs
  have hg1 : sigma - rho ≤ 1 := by linarith only [hhalf, hsigma]
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  refine ⟨Real.rpow_le_rpow_of_exponent_ge hg hg1 (by linarith only [hd0]),
    Real.rpow_le_rpow_of_exponent_ge hg hg1 (by linarith only [hd0, hs1]),
    Real.rpow_le_rpow_of_exponent_ge hg hg1 (by linarith only [hs1])⟩

end MathLeanDirichletHeatKernelBounds.Internal.Interior
