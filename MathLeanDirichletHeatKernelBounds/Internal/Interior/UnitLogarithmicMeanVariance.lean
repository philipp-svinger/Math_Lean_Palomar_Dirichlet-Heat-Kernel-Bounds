/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Interior.UnitReciprocalLogEnergy
public import MathLeanDirichletHeatKernelBounds.Internal.Interior.UnitSpatialLogVariance
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.WeightedLogMeanIdentity
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.CutoffWeightedMeasure
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The unit unforced logarithmic mean inequality on the original common L²
trace. Closed-time values belong to the trace, while the spatial means and
variance use the original weak solution only at almost every time. -/

public section
noncomputable section
namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open MeasureTheory Set Filter
open MathLeanDirichletHeatKernelBounds.Internal
open MathLeanDirichletHeatKernelBounds.Internal.Variational
open scoped ENNReal Topology

/-- The actual outer-cutoff trace gives both the local raw L² condition and
the weighted mean identity. Nonnegativity is proved on the base measure. -/
private theorem unit_trace_log_mean
    {d : ℕ} (H : Lp ℝ 2 (volume.restrict (Metric.ball (0 : Space d) (2 * 1))))
    (u : Space d → ℝ)
    (hH : (H : Space d → ℝ) =ᵐ[volume.restrict (Metric.ball (0 : Space d) (2 * 1))]
      (fun x => ballCutoff 0 (16 / 7) (by norm_num) x * u x))
    (hu0 : ∀ᵐ x ∂volume, 0 ≤ u x) {ε : ℝ} (hε : 0 < ε) :
    let τ := ballCutoff (0 : Space d) 1 zero_lt_one
    let μ := (volume.restrict (Metric.ball (0 : Space d) 1)).withDensity
      (fun x => ENNReal.ofReal ((τ x)^2))
    MemLp u 2 (volume.restrict (Metric.ball (0 : Space d) 1)) ∧
      (⨍ x, -Real.log ((u x + ε) / τ x) ∂μ) =
        (-weightedClippedLogPotential ε (fun x => (τ x)^2) H +
          ∫ x, Real.log (τ x) ∂μ - μ.real univ * Real.log ε) / μ.real univ := by
  let τ := ballCutoff (0 : Space d) 1 zero_lt_one
  let ν : Measure (Space d) := volume.restrict (Metric.ball 0 (2 * 1))
  let ν₁ : Measure (Space d) := volume.restrict (Metric.ball 0 1)
  let μ := ν₁.withDensity (fun x => ENNReal.ofReal ((τ x)^2))
  let : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr
    (ball_volume_pos_finite (0 : Space d) (by norm_num : (0 : ℝ) < 2 * 1)).2.ne
  have hsub : ν₁ ≤ ν := Measure.restrict_mono
    (Metric.ball_subset_ball (by norm_num)) le_rfl
  have hH₁ := hH.filter_mono (ae_mono hsub)
  have heq : (H : Space d → ℝ) =ᵐ[ν₁] u := by
    filter_upwards [hH₁, ae_restrict_mem measurableSet_ball] with x hx hxb
    have houter : ballCutoff 0 (16 / 7) (by norm_num) x = 1 := by
      apply ballCutoff_one
      apply Metric.mem_closedBall.mpr
      have hh := Metric.mem_ball.mp hxb
      linarith only [hh]
    simpa only [houter, one_mul] using hx
  have hu2 : MemLp u 2 ν₁ := (memLp_congr_ae heq).1
    ((Lp.memLp H).mono_measure hsub)
  have hH0 : ∀ᵐ x ∂ν, 0 ≤ H x := by
    filter_upwards [hH, ae_restrict_of_ae hu0] with x hx hx0
    rw [hx]
    exact mul_nonneg (ballCutoff_mem_Icc 0 (16 / 7) (by norm_num) x).1 hx0
  obtain ⟨hfin, _, _, hmean⟩ := weighted_log_mean_identity
    (ballCutoff_contDiff 0 1 zero_lt_one).continuous.measurable
    (fun x => (ballCutoff_mem_Icc 0 1 zero_lt_one x).1)
    (fun x => (ballCutoff_mem_Icc 0 1 zero_lt_one x).2) H hH0 hε
  have hμ : ν.withDensity (fun x => ENNReal.ofReal ((τ x)^2)) = μ :=
    ballCutoff_weightedMeasure_eq_inner 0 1 zero_lt_one
  rw [hμ] at hmean
  have hμle : μ ≤ ν₁ := by
    calc
      μ = ballCutoffWeightedMeasure (0 : Space d) 1 zero_lt_one :=
        (ballCutoff_weightedMeasure_eq_inner 0 1 zero_lt_one).symm
      _ ≤ ν₁ := ballCutoff_weightedMeasure_le 0 1 zero_lt_one
  refine ⟨hu2, ?_⟩
  calc
    _ = ⨍ x, -Real.log ((H x + ε) / τ x) ∂μ := by
      apply average_congr
      filter_upwards [heq.filter_mono (ae_mono hμle)] with x hx
      rw [hx]
    _ = _ := hmean

/-- A measurable global spacetime model and a measurable extension of the
continuous mean give measurability of the *raw* spatial variance. No spatial
integrability is needed for this Bochner parameter-integral theorem. -/
private theorem unit_log_variance_aestronglyMeasurable
    {d : ℕ} {u : SpaceTime d → ℝ}
    (hum : AEStronglyMeasurable u
      ((volume.restrict (Ioo (-1) 1)).prod (volume : Measure (Space d))))
    {V : ℝ → ℝ} (hV : ContinuousOn V (Icc (-1) 1)) (ε : ℝ) :
    AEStronglyMeasurable (fun t => ∫ x in Metric.ball (0 : Space d) (1 / 2),
      (-Real.log (u (t, x) + ε) - V t)^2) (volume.restrict (Ioo (-1) 1)) := by
  classical
  let f := hum.aemeasurable.mk u
  let W := (Icc (-1 : ℝ) 1).piecewise V (fun _ => 0)
  have hfm : Measurable f := hum.aemeasurable.measurable_mk
  have hWm : Measurable W :=
    hV.measurable_piecewise continuousOn_const measurableSet_Icc
  have hF : Measurable (fun z : ℝ × Space d =>
      (-Real.log (f z + ε) - W z.1)^2) :=
    ((Real.measurable_log.comp (hfm.add measurable_const)).neg.sub
      (hWm.comp measurable_fst)).pow_const 2
  have hmodel := hF.stronglyMeasurable.integral_prod_right'
    (ν := volume.restrict (Metric.ball (0 : Space d) (1 / 2)))
  apply hmodel.aestronglyMeasurable.congr
  have hfib := Measure.ae_ae_of_ae_prod hum.aemeasurable.ae_eq_mk
  filter_upwards [hfib, ae_restrict_mem measurableSet_Ioo] with t ht hti
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae ht] with x hx
  have hWt : W t = V t := by
    exact piecewise_eq_of_mem _ _ _ ⟨hti.1.le, hti.2.le⟩
  change (-Real.log (f (t, x) + ε) - W t)^2 =
    (-Real.log (u (t, x) + ε) - V t)^2
  change u (t, x) = f (t, x) at hx
  rw [hWt, ← hx]

/-- Constants depend only on the dimension, order and ellipticity data, and
precede the kernel, weak solution, finite extended-tail exponent and ε.
One continuous L² trace precedes every ε. The normalized potential is the
actual cutoff-weighted logarithmic mean almost everywhere in time. -/
theorem publicWeak_unit_logarithmic_mean_variance_exists
    {d : ℕ} (hd : 0 < d) {s lambda Lambda : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1)
    (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ (K : Kernel d), IsEllipticKernel s lambda Lambda K →
      ∀ (u : SpaceTime d → ℝ),
      IsWeakSolution s K (Ioo (-1) 1) (Metric.ball (0 : Space d) (16 / 7)) u 0 →
      ∀ (p : ℝ≥0∞), 2 ≤ p →
      tailTimeNorm p (Ioo (-1) 1) s (8 / 7) 0 u < ∞ →
      (∀ᵐ z ∂volume.restrict (Ioo (-1) 1 ×ˢ (univ : Set (Space d))), 0 ≤ u z) →
      ∃ h : ℝ → Lp ℝ 2 (volume.restrict (Metric.ball (0 : Space d) (2 * 1))),
        ContinuousOn h (Icc (-1) 1) ∧
        (∀ᵐ t ∂volume.restrict (Ioo (-1) 1),
          (h t : Space d → ℝ) =ᵐ[volume.restrict (Metric.ball (0 : Space d) (2 * 1))]
            (fun x => ballCutoff 0 (16 / 7) (by norm_num) x * u (t, x))) ∧
        ∀ ε : ℝ, 0 < ε →
          let τ := ballCutoff (0 : Space d) 1 zero_lt_one
          let μ := (volume.restrict (Metric.ball (0 : Space d) 1)).withDensity
            (fun x => ENNReal.ofReal ((τ x)^2))
          let m := μ.real univ
          let staticOffset := (∫ x, Real.log (τ x) ∂μ) - m * Real.log ε
          let V := fun t =>
            (-weightedClippedLogPotential ε (fun x => (τ x)^2) (h t) + staticOffset) / m
          let Q := fun t => ∫ x in Metric.ball (0 : Space d) (1 / 2),
            (-Real.log (u (t, x) + ε) - V t)^2
          ContinuousOn V (Icc (-1) 1) ∧
          AbsolutelyContinuousOnInterval V (-1) 1 ∧
          (∀ᵐ t ∂volume.restrict (Ioo (-1) 1),
            V t = ⨍ x, -Real.log ((u (t, x) + ε) / τ x) ∂μ) ∧
          Integrable Q (volume.restrict (Ioo (-1) 1)) ∧
          (∀ r t : ℝ, r ∈ Icc (-1) 1 → t ∈ Icc (-1) 1 → r ≤ t →
            V t - V r + c * (∫ z in r..t, Q z) ≤ C * (t - r)) := by
  obtain ⟨a, b, ha, hb, hspatial⟩ :=
    unit_spatial_log_variance_exists hd hs0 hs1 hlambda hLambda
  obtain ⟨D, hD, hproducer⟩ :=
    publicWeak_unit_reciprocal_logEnergy_exists hd hs0 hs1 hlambda hLambda
  let τ := ballCutoff (0 : Space d) 1 zero_lt_one
  let μ := (volume.restrict (Metric.ball (0 : Space d) 1)).withDensity
    (fun x => ENNReal.ofReal ((τ x)^2))
  let m := μ.real univ
  have hmass := ballCutoff_weightedMeasure_mass_bounds hd (0 : Space d) 1 zero_lt_one
  simp only [ballCutoff_weightedMeasure_eq_inner] at hmass
  have hm : 0 < m := lt_of_lt_of_le hmass.1 hmass.2.1
  refine ⟨a / m, b / m, div_pos ha hm, div_pos hb hm, ?_⟩
  intro K hK u hu p hp htail hnonneg
  obtain ⟨h, hhc, htrace, hlog⟩ := hproducer K hK u hu p hp htail hnonneg
  refine ⟨h, hhc, htrace, ?_⟩
  intro ε hε
  let E := fun t => energyForm K t (fun x => u (t, x))
    (fun x => (τ x)^2 / (u (t, x) + ε))
  let J := fun t => weightedClippedLogPotential ε (fun x => (τ x)^2) (h t)
  let A := (∫ x, Real.log (τ x) ∂μ) - m * Real.log ε
  let V := fun t => (-J t + A) / m
  let Q := fun t => ∫ x in Metric.ball (0 : Space d) (1 / 2),
    (-Real.log (u (t, x) + ε) - V t)^2
  change ContinuousOn V (Icc (-1) 1) ∧
    AbsolutelyContinuousOnInterval V (-1) 1 ∧ _
  obtain ⟨hJAC, hEi, hbalance, _⟩ := hlog ε hε
  have hconst : AbsolutelyContinuousOnInterval (fun _ : ℝ => A) (-1) 1 :=
    (contDiff_const : ContDiff ℝ 1 (fun _ : ℝ => A)).contDiffOn.absolutelyContinuousOnInterval
  have hVAC : AbsolutelyContinuousOnInterval V (-1) 1 := by
    have hAC := (hJAC.fun_neg.fun_add hconst).const_mul (1 / m)
    have heq : V = (fun t => (1 / m) * (-J t + A)) := by
      funext t
      change (-J t + A) / m = (1 / m) * (-J t + A)
      ring
    exact heq.symm ▸ hAC
  have hVc : ContinuousOn V (Icc (-1) 1) := by
    simpa only [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] using hVAC.continuousOn
  have hpos : ∀ᵐ t ∂volume.restrict (Ioo (-1) 1), ∀ᵐ x ∂volume, 0 ≤ u (t, x) := by
    simpa only [Measure.restrict_univ] using ae_slices_of_ae_spacetime_restrict hnonneg
  have hum : AEStronglyMeasurable u
      ((volume.restrict (Ioo (-1) 1)).prod (volume : Measure (Space d))) := by
    have hh := hu.2.2.2.1
    rw [spacetime_restrict_eq_prod, Measure.restrict_univ] at hh
    exact hh
  have hmeans : ∀ᵐ t ∂volume.restrict (Ioo (-1) 1),
      MemLp (fun x => u (t, x)) 2 (volume.restrict (Metric.ball (0 : Space d) 1)) ∧
      V t = ⨍ x, -Real.log ((u (t, x) + ε) / τ x) ∂μ := by
    filter_upwards [htrace, hpos] with t ht ht0
    obtain ⟨hu2, hmidentity⟩ := unit_trace_log_mean (h t) (fun x => u (t, x)) ht ht0 hε
    refine ⟨hu2, ?_⟩
    dsimp only [V, J, A]
    convert hmidentity.symm using 1; ring
  have hraw := publicWeak_unit_reciprocal_integrand_integrable hd hs0 hs1 hK
    hlambda hLambda hu p hp htail hnonneg hε
  have hbound : ∀ᵐ t ∂volume.restrict (Ioo (-1) 1), a * Q t ≤ -E t + b := by
    filter_upwards [hmeans, hraw, hpos, hum.prodMk_left] with t ht hrt ht0 hmt
    have hnegative : Integrable (energyIntegrand K t (fun x => u (t, x))
        (fun x => -(τ x)^2 / (u (t, x) + ε))) volume := by
      convert hrt.neg using 1
      funext z
      simp only [Pi.neg_apply, energyIntegrand, τ]
      ring
    have hh := (hspatial K hK t (fun x => u (t, x)) hmt.aemeasurable
      ht0 ht.1 ε hε hnegative).2
    have hsign : energyForm K t (fun x => u (t, x))
        (fun x => -(τ x)^2 / (u (t, x) + ε)) = -E t := by
      convert energyForm_neg_right_raw K t (fun x => u (t, x))
        (fun x => (τ x)^2 / (u (t, x) + ε)) using 1; simp only [neg_div]
    change a * (∫ x in Metric.ball (0 : Space d) (1 / 2),
      (-Real.log (u (t, x) + ε) -
        (⨍ y, -Real.log ((u (t, y) + ε) / τ y) ∂μ))^2) ≤
      energyForm K t (fun x => u (t, x))
        (fun x => -(τ x)^2 / (u (t, x) + ε)) + b at hh
    rw [← ht.2, hsign] at hh
    exact hh
  have hQm := unit_log_variance_aestronglyMeasurable hum hVc ε
  have hQi : Integrable Q (volume.restrict (Ioo (-1) 1)) := by
    apply ((hEi.norm.add (integrable_const b)).div_const a).mono' hQm
    filter_upwards [hbound] with t ht
    have hQ0 : 0 ≤ Q t := integral_nonneg fun x => sq_nonneg _
    rw [Real.norm_eq_abs, abs_of_nonneg hQ0, le_div_iff₀ ha]
    have hEabs : -E t ≤ ‖E t‖ := by
      simpa only [Real.norm_eq_abs] using neg_le_abs (E t)
    calc
      Q t * a = a * Q t := mul_comm _ _
      _ ≤ -E t + b := ht
      _ ≤ ‖E t‖ + b := add_le_add hEabs (le_refl b)
  refine ⟨hVc, hVAC, hmeans.mono (fun _ ht => ht.2), hQi, ?_⟩
  intro r t hr ht hrt
  have hEi' := (intervalIntegrable_iff_integrableOn_Ioo_of_le
    (by norm_num : (-1 : ℝ) ≤ 1)).2 hEi
  have hQi' := (intervalIntegrable_iff_integrableOn_Ioo_of_le
    (by norm_num : (-1 : ℝ) ≤ 1)).2 hQi
  have hsub : uIcc r t ⊆ uIcc (-1 : ℝ) 1 := by
    rw [uIcc_of_le hrt, uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    exact Icc_subset_Icc hr.1 ht.2
  have hErt := hEi'.mono_set hsub
  have hQrt := hQi'.mono_set hsub
  have hbndrt : (fun z => a * Q z) ≤ᵐ[volume.restrict (Icc r t)]
      (fun z => -E z + b) := by
    have hlocal := hbound.filter_mono (ae_mono (Measure.restrict_mono
      (Ioo_subset_Ioo hr.1 ht.2) le_rfl))
    have hμ : (volume : Measure ℝ).restrict (Ioo r t) = volume.restrict (Icc r t) :=
      restrict_Ioo_eq_restrict_Icc
    exact Eq.mp (congrArg (fun μ : Measure ℝ =>
      (fun z => a * Q z) ≤ᵐ[μ] (fun z => -E z + b)) hμ) hlocal
  have hint := intervalIntegral.integral_mono_ae_restrict hrt
    (hQrt.const_mul a) (hErt.neg.add intervalIntegrable_const) hbndrt
  have hint' : a * (∫ z in r..t, Q z) ≤
      -(∫ z in r..t, E z) + (t - r) * b := by
    calc
      _ = ∫ z in r..t, a * Q z :=
        (intervalIntegral.integral_const_mul a Q).symm
      _ ≤ ∫ z in r..t, -E z + b := hint
      _ = -(∫ z in r..t, E z) + (t - r) * b := by
        have hadd := intervalIntegral.integral_add hErt.neg
          (intervalIntegrable_const (c := b))
        simpa only [Pi.neg_def, Pi.add_def, intervalIntegral.integral_neg,
          intervalIntegral.integral_const, smul_eq_mul] using hadd
  have hbal := hbalance r t hr ht hrt
  change J t - J r + (∫ z in r..t, E z) = 0 at hbal
  change V t - V r + a / m * (∫ z in r..t, Q z) ≤ b / m * (t - r)
  have hnum : -(J t - J r) + a * (∫ z in r..t, Q z) ≤ b * (t - r) := by
    linarith only [hint', hbal]
  calc
    _ = (-(J t - J r) + a * (∫ z in r..t, Q z)) / m := by
      dsimp only [V]
      field_simp [hm.ne']; ring
    _ ≤ (b * (t - r)) / m := div_le_div_of_nonneg_right hnum hm.le
    _ = _ := by ring

end MathLeanDirichletHeatKernelBounds.Internal.Interior
