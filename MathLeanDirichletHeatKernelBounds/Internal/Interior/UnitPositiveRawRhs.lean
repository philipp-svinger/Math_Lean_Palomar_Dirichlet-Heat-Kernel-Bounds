/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Interior.TailLevelMass
public import MathLeanDirichletHeatKernelBounds.Internal.Interior.ActiveSetVolume
public import MathLeanDirichletHeatKernelBounds.Internal.Interior.MixedIterationIdentities
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.PositivePartPotential
import MathLeanDirichletHeatKernelBounds.Internal.Interior.LevelCutoffComparison
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Actual regional sections, positive-trace transport, uniform volume and
active-set bounds, the original unsquared far term at the common gap power,
and real-slice normalization. The combined RHS and PDE absorption use these
analytic inputs in subsequent modules. -/

@[expose] public section
noncomputable section
namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open MeasureTheory Set Filter
open MathLeanDirichletHeatKernelBounds.Internal
open MathLeanDirichletHeatKernelBounds.Internal.Variational
open scoped Topology ENNReal NNReal Interval

/-- Actual regional level sections inherit both measurability and L² from
natural spacetime data. This explicitly supplies the measurability needed by
real Bochner norm-square identities, without a global measurable-u premise. -/
theorem regional_level_sections_of_spacetime_L2
    {d : ℕ} (I : Set ℝ) (N : Set (Space d)) (u : SpaceTime d → ℝ)
    (hu : AEStronglyMeasurable u (volume.restrict (I ×ˢ univ)))
    (hL2 : MemLp u 2 (volume.restrict (I ×ˢ N))) (k : ℝ) (hk : 0 ≤ k) :
    ∀ᵐ t ∂volume.restrict I,
      AEStronglyMeasurable (fun x => u (t, x)) volume ∧
      AEStronglyMeasurable (fun x => levelPositivePart k (u (t, x))) (volume.restrict N) ∧
      MemLp (fun x => levelPositivePart k (u (t, x))) 2 (volume.restrict N) := by
  let um : SpaceTime d → ℝ := hu.mk u
  have hum : Measurable um := hu.measurable_mk
  have hsections : ∀ᵐ t ∂volume.restrict I,
      (fun x => u (t, x)) =ᵐ[volume] (fun x => um (t, x)) := by
    simpa only [Measure.restrict_univ, EventuallyEq] using
      ae_slices_of_ae_spacetime_restrict hu.ae_eq_mk
  have hsq : Integrable (fun z : SpaceTime d => u z ^ 2)
      ((volume.restrict I).prod (volume.restrict N)) := by
    rw [← spacetime_restrict_eq_prod]
    exact hL2.integrable_sq
  filter_upwards [hsections, hsq.prod_right_ae] with t ht hlocalSq
  have humeas : AEStronglyMeasurable (fun x => u (t, x)) volume :=
    ((hum.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable).congr ht.symm
  have humeasN : AEStronglyMeasurable (fun x => u (t, x))
      (volume.restrict N) := humeas.mono_measure Measure.restrict_le_self
  have hvmeas := (levelPositivePart_lipschitz k).continuous.comp_aestronglyMeasurable humeasN
  have huLp : MemLp (fun x => u (t, x)) 2 (volume.restrict N) :=
    (memLp_two_iff_integrable_sq humeasN).2 hlocalSq
  refine ⟨humeas, hvmeas, ?_⟩
  apply MemLp.of_le_mul (c := 1) huLp hvmeas
  filter_upwards [] with x
  simpa only [Real.norm_eq_abs, one_mul] using levelPositivePart_abs_le_abs k (u (t, x)) hk

/-- The actual positive trace is obtained from the actual shifted trace by
positive-part representatives and nonnegativity of the same supplied cutoff. -/
theorem positive_level_trace_of_shifted_sections
    {d : ℕ} (I : Set ℝ) (E : Set (Space d))
    (eta : Space d → ℝ) (heta : ∀ x, 0 ≤ eta x)
    (u : SpaceTime d → ℝ) (k : ℝ)
    (hlevel : ℝ → Lp ℝ 2 (volume.restrict E))
    (hshift : ∀ᵐ t ∂volume.restrict I,
      (hlevel t : Space d → ℝ) =ᵐ[volume.restrict E]
        (fun x => eta x * (u (t, x) - k))) :
    ∀ᵐ t ∂volume.restrict I,
      (positivePartL2 (hlevel t) : Space d → ℝ) =ᵐ[volume.restrict E]
        (fun x => eta x * levelPositivePart k (u (t, x))) := by
  filter_upwards [hshift] with t ht
  filter_upwards [positivePartL2_ae (hlevel t), ht] with x hp hx
  rw [hp, hx]
  simpa only [levelPositivePart, mul_zero] using
    (mul_max_of_nonneg (u (t, x) - k) (0 : ℝ) (heta x)).symm

/-- Uniform finite-cylinder volume control. Both zero-volume sets and infinite
exponents are permitted; the spatial majorant is at least one. -/
theorem unit_mixed_volume_factor_le
    {d : ℕ} (q r : ℝ≥0∞) (_hq : 1 ≤ q) (hr : 1 ≤ r)
    (I : Set ℝ) (D : Set (Space d)) (V : ℝ) (hV : 1 ≤ V)
    (hI : volume I ≤ 1) (hD : volume D ≤ ENNReal.ofReal V) :
    volume D ^ (1 / r.toReal) * volume I ^ (1 / q.toReal) ≤ ENNReal.ofReal V := by
  have hV0 : 0 ≤ V := zero_le_one.trans hV
  have hrInv0 : 0 ≤ 1 / r.toReal := div_nonneg zero_le_one ENNReal.toReal_nonneg
  have hqInv0 : 0 ≤ 1 / q.toReal := div_nonneg zero_le_one ENNReal.toReal_nonneg
  have hrInv1 : 1 / r.toReal ≤ 1 := by
    have hi := ENNReal.toReal_mono ENNReal.one_ne_top (ENNReal.inv_le_one.2 hr)
    simpa only [ENNReal.toReal_inv, ENNReal.toReal_one, one_div] using hi
  have hspace : volume D ^ (1 / r.toReal) ≤ ENNReal.ofReal V := by
    calc
      _ ≤ (ENNReal.ofReal V) ^ (1 / r.toReal) := ENNReal.rpow_le_rpow hD hrInv0
      _ = ENNReal.ofReal (V ^ (1 / r.toReal)) :=
        ENNReal.ofReal_rpow_of_nonneg hV0 hrInv0
      _ ≤ ENNReal.ofReal V := ENNReal.ofReal_le_ofReal
        (Real.rpow_le_self_of_one_le hV hrInv1)
  have htime := ENNReal.rpow_le_one hI hqInv0
  calc
    _ ≤ ENNReal.ofReal V * 1 := mul_le_mul' hspace htime
    _ = ENNReal.ofReal V := mul_one _

/-- The original, possibly only a.e. measurable superlevel set has a uniform
measure-to-hat-norm bound on every nested unit cylinder. The constant is chosen
before the radii and function. -/
theorem unit_level_active_volume_bound
    {d : ℕ} (s : ℝ) (hs : 0 < s) (hds : 2 * s < (d : ℝ))
    (q r q' r' : ℝ≥0∞)
    [ENNReal.HolderConjugate q q'] [ENNReal.HolderConjugate r r']
    (hgap : 2 * s * invExponent q + (d : ℝ) * invExponent r < 2 * s) :
    let κ := (2 * s - 2 * s * invExponent q - (d : ℝ) * invExponent r) / (d : ℝ)
    let Q := ENNReal.ofReal (2 * (1 + κ) / (1 - invExponent q))
    let P := ENNReal.ofReal (2 * (1 + κ) / (1 - invExponent r))
    ∃ V : ℝ, 1 ≤ V ∧
      ∀ rho sigma : ℝ, 1 / 2 ≤ rho → rho < sigma → sigma ≤ 1 →
      let I := Ioo (-sigma ^ (2 * s)) 0
      let N := Metric.ball (0 : Space d) sigma
      ∀ (u : SpaceTime d → ℝ) (k : ℝ),
        AEStronglyMeasurable u (volume.restrict (I ×ˢ N)) →
        (∫⁻ z in I ×ˢ N, if k < u z then (1 : ℝ≥0∞) else 0) ≤
          ENNReal.ofReal V *
            (mixedLpNorm Q P I N (fun z => if k < u z then (1 : ℝ) else 0)) ^
              (2 * (1 + κ)) := by
  intro κ Q P
  let V : ℝ := max 1 ((volume : Measure (Space d)) (Metric.ball (0 : Space d) 1)).toReal
  have hV : 1 ≤ V := le_max_left _ _
  refine ⟨V, hV, ?_⟩
  intro rho sigma hhalf hrs hsigma I N u k hu
  have hsigma0 : 0 < sigma := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2)
    (hhalf.trans hrs.le)
  have htimePow : sigma ^ (2 * s) ≤ 1 := by
    simpa only [Real.one_rpow] using
      Real.rpow_le_rpow hsigma0.le hsigma (by positivity : 0 ≤ 2 * s)
  have hI1 : volume I ≤ 1 := by
    rw [Real.volume_Ioo]
    simpa only [zero_sub, neg_neg, ENNReal.ofReal_one] using
      ENNReal.ofReal_le_ofReal htimePow
  have hN1 : volume N ≤ ENNReal.ofReal V := by
    calc
      _ ≤ volume (Metric.ball (0 : Space d) 1) := measure_mono (Metric.ball_subset_ball hsigma)
      _ = ENNReal.ofReal ((volume (Metric.ball (0 : Space d) 1)).toReal) :=
        (ENNReal.ofReal_toReal measure_ball_lt_top.ne).symm
      _ ≤ ENNReal.ofReal V := ENNReal.ofReal_le_ofReal (le_max_right _ _)
  have hIfin : volume I < ∞ := hI1.trans_lt (by norm_num)
  have hNfin : volume N < ∞ := hN1.trans_lt ENNReal.ofReal_lt_top
  have factory := strict_mixed_iteration_holder_exponents
    (d : ℝ) s hs hds q r q' r' hgap
  have hκ := factory.1
  have hq'finite := factory.2.1
  have hr'finite := factory.2.2.1
  have identities := strict_mixed_iteration_holder_identities
    (d : ℝ) s hs hds q r q' r' hgap
  let um : SpaceTime d → ℝ := hu.mk u
  let S : Set (SpaceTime d) := {z | k < um z}
  have hum : Measurable um := hu.measurable_mk
  have hS : MeasurableSet S := measurableSet_lt measurable_const hum
  have hIndicator : S.indicator (fun _ => (1 : ℝ)) =ᵐ[volume.restrict (I ×ˢ N)]
      (fun z => if k < u z then (1 : ℝ) else 0) := by
    filter_upwards [hu.ae_eq_mk] with z hz
    change u z = um z at hz
    simp only [S, indicator_apply, mem_ofPred_eq, hz]
  have hIndicatorENN : (fun z => if k < u z then (1 : ℝ≥0∞) else 0)
      =ᵐ[volume.restrict (I ×ˢ N)] S.indicator (fun _ => (1 : ℝ≥0∞)) := by
    filter_upwards [hu.ae_eq_mk] with z hz
    change u z = um z at hz
    simp only [S, indicator_apply, mem_ofPred_eq, hz]
  have hIndicatorNorm := mixedLpNorm_congr_ae Q P I N hIndicator
  have hmeasure : (∫⁻ z in I ×ˢ N, if k < u z then (1 : ℝ≥0∞) else 0) =
      (volume.restrict (I ×ˢ N)) S :=
    (lintegral_congr_ae hIndicatorENN).trans (lintegral_indicator_one hS)
  have ha : 0 < 2 * (1 + κ) := by linarith only [hκ]
  have hvol := measure_active_set_le_mixed_indicator_power q r q' r'
    (ne_of_gt (zero_lt_one.trans_le (ENNReal.HolderConjugate.one_le q' q))) hq'finite.ne
    (ne_of_gt (zero_lt_one.trans_le (ENNReal.HolderConjugate.one_le r' r))) hr'finite.ne
    (2 * (1 + κ)) ha I N hIfin hNfin S hS
  have hvol' : (volume.restrict (I ×ˢ N)) S ≤
      (volume N ^ (1 / r.toReal) * volume I ^ (1 / q.toReal)) *
        (mixedLpNorm Q P I N (S.indicator (fun _ => (1 : ℝ)))) ^ (2 * (1 + κ)) := by
    have hQid : Q = q' * ENNReal.ofReal (2 * (1 + κ)) := identities.1
    have hPid : P = r' * ENNReal.ofReal (2 * (1 + κ)) := identities.2.1
    rw [hQid, hPid]
    exact hvol
  have hfactor := unit_mixed_volume_factor_le q r
    (ENNReal.HolderConjugate.one_le q q') (ENNReal.HolderConjugate.one_le r r')
    I N V hV hI1 hN1
  rw [hmeasure]
  calc
    _ ≤ (volume N ^ (1 / r.toReal) * volume I ^ (1 / q.toReal)) *
        (mixedLpNorm Q P I N (S.indicator (fun _ => (1 : ℝ)))) ^ (2 * (1 + κ)) := hvol'
    _ ≤ ENNReal.ofReal V *
        (mixedLpNorm Q P I N (S.indicator (fun _ => (1 : ℝ)))) ^ (2 * (1 + κ)) :=
      mul_le_mul' hfactor le_rfl
    _ = _ := by rw [hIndicatorNorm]

/-- The actual unsquared ordinary tail times truncated L¹ mass has a uniform
unit-cylinder active-set bound. No square-tail replacement is used. -/
theorem unit_ordinaryTail_level_mass_bound
    {d : ℕ} (s : ℝ) (hs : 0 < s) (hds : 2 * s < (d : ℝ))
    (q r q' r' : ℝ≥0∞)
    [ENNReal.HolderConjugate q q'] [ENNReal.HolderConjugate r r']
    (hgap : 2 * s * invExponent q + (d : ℝ) * invExponent r < 2 * s) :
    let κ := (2 * s - 2 * s * invExponent q - (d : ℝ) * invExponent r) / (d : ℝ)
    let Q := ENNReal.ofReal (2 * (1 + κ) / (1 - invExponent q))
    let P := ENNReal.ofReal (2 * (1 + κ) / (1 - invExponent r))
    ∃ V : ℝ, 1 ≤ V ∧
      ∀ rho sigma : ℝ, 1 / 2 ≤ rho → rho < sigma → sigma ≤ 1 →
      let I := Ioo (-sigma ^ (2 * s)) 0
      let N := Metric.ball (0 : Space d) sigma
      ∀ (u : SpaceTime d → ℝ) (k : ℝ), 0 ≤ k →
        AEStronglyMeasurable u (volume.restrict (I ×ˢ N)) →
        (∀ᵐ t ∂volume.restrict I, tail s (1 / 2) (0 : Space d) u t ≤ ENNReal.ofReal k) →
        (∫⁻ z in I ×ˢ N,
          ENNReal.ofReal ((tail s (1 / 2) (0 : Space d) u z.1).toReal *
            |levelPositivePart k (u z)|)) ≤
          ENNReal.ofReal V *
            ((∫⁻ z in I ×ˢ N, ENNReal.ofReal (levelPositivePart k (u z) ^ 2)) +
              ENNReal.ofReal (k ^ 2) *
                (mixedLpNorm Q P I N (fun z => if k < u z then (1 : ℝ) else 0)) ^
                  (2 * (1 + κ))) := by
  intro κ Q P
  have active := unit_level_active_volume_bound s hs hds q r q' r' hgap
  refine active.elim ?_
  intro V hV
  refine ⟨V, hV.1, ?_⟩
  intro rho sigma hhalf hrs hsigma I N u k hk hu hheight
  have hactive := hV.2 rho sigma hhalf hrs hsigma u k hu
  have htail := ordinaryTail_height_level_mass_lintegral_le s (1 / 2) (0 : Space d)
    I N u k hk hheight hu
  have hVenn : (1 : ℝ≥0∞) ≤ ENNReal.ofReal V := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hV.1
  calc
    _ ≤ (∫⁻ z in I ×ˢ N, ENNReal.ofReal (levelPositivePart k (u z) ^ 2)) +
        ENNReal.ofReal (k ^ 2) *
          (∫⁻ z in I ×ˢ N, if k < u z then (1 : ℝ≥0∞) else 0) := htail
    _ ≤ (∫⁻ z in I ×ˢ N, ENNReal.ofReal (levelPositivePart k (u z) ^ 2)) +
        ENNReal.ofReal (k ^ 2) * (ENNReal.ofReal V *
          (mixedLpNorm Q P I N (fun z => if k < u z then (1 : ℝ) else 0)) ^
            (2 * (1 + κ))) := add_le_add le_rfl (mul_le_mul' le_rfl hactive)
    _ ≤ ENNReal.ofReal V *
        ((∫⁻ z in I ×ˢ N, ENNReal.ofReal (levelPositivePart k (u z) ^ 2)) +
          ENNReal.ofReal (k ^ 2) *
            (mixedLpNorm Q P I N (fun z => if k < u z then (1 : ℝ) else 0)) ^
              (2 * (1 + κ))) := by
      conv_rhs => rw [mul_add]
      apply add_le_add
      · simpa only [one_mul] using mul_le_mul' hVenn
          (le_refl (∫⁻ z in I ×ˢ N, ENNReal.ofReal (levelPositivePart k (u z) ^ 2)))
      · exact le_of_eq (by ac_rfl)

private theorem unitRhs_ratio_bound {d : ℕ} (s : ℝ) (hs : 0 < s) (hs1 : s < 1)
    (rho sigma : ℝ) (hhalf : 1 / 2 ≤ rho) (hrs : rho < sigma) (hsigma : sigma ≤ 1) :
    (2 * sigma / (sigma - rho)) ^ ((d : ℝ) + 2 * s) ≤
      2 ^ ((d : ℝ) + 2 * s) * (sigma - rho) ^ (-((d : ℝ) + 2)) := by
  have hsigma0 : 0 < sigma := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2)
    (hhalf.trans hrs.le)
  have hg : 0 < sigma - rho := sub_pos.mpr hrs
  have hg1 : sigma - rho ≤ 1 := by linarith only [hhalf, hsigma]
  have hpower : 0 ≤ (d : ℝ) + 2 * s := by positivity
  have hnum : (2 * sigma) ^ ((d : ℝ) + 2 * s) ≤ 2 ^ ((d : ℝ) + 2 * s) :=
    Real.rpow_le_rpow (by positivity) (by linarith only [hsigma]) hpower
  have hgap : (sigma - rho) ^ (-((d : ℝ) + 2 * s)) ≤
      (sigma - rho) ^ (-((d : ℝ) + 2)) :=
    Real.rpow_le_rpow_of_exponent_ge hg hg1 (by linarith only [hs1])
  calc
    _ = (2 * sigma) ^ ((d : ℝ) + 2 * s) *
        (sigma - rho) ^ (-((d : ℝ) + 2 * s)) := by
      rw [Real.div_rpow (by positivity) hg.le, Real.rpow_neg hg.le, div_eq_mul_inv]
    _ ≤ _ := mul_le_mul hnum hgap (Real.rpow_nonneg hg.le _) (by positivity)

/-- The entire weighted far-interaction coefficient of the raw RHS is
uniformly controlled at the coarse gap power, retaining the actual level mass
and the literal hat-indicator gain. The constant precedes both radii and data. -/
theorem unit_positiveLevel_far_rhs_bound
    {d : ℕ} (s : ℝ) (hs : 0 < s) (hs1 : s < 1) (hds : 2 * s < (d : ℝ))
    (Lambda : ℝ) (hLambda : 0 ≤ Lambda)
    (q r q' r' : ℝ≥0∞)
    [ENNReal.HolderConjugate q q'] [ENNReal.HolderConjugate r r']
    (hgap : 2 * s * invExponent q + (d : ℝ) * invExponent r < 2 * s) :
    let κ := (2 * s - 2 * s * invExponent q - (d : ℝ) * invExponent r) / (d : ℝ)
    let Q := ENNReal.ofReal (2 * (1 + κ) / (1 - invExponent q))
    let P := ENNReal.ofReal (2 * (1 + κ) / (1 - invExponent r))
    ∃ Ctail : ℝ, 0 < Ctail ∧
      ∀ rho sigma : ℝ, 1 / 2 ≤ rho → rho < sigma → sigma ≤ 1 →
      let I := Ioo (-sigma ^ (2 * s)) 0
      let N := Metric.ball (0 : Space d) sigma
      ∀ (u : SpaceTime d → ℝ) (k : ℝ), 0 ≤ k →
        AEStronglyMeasurable u (volume.restrict (I ×ˢ N)) →
        (∀ᵐ t ∂volume.restrict I, tail s (1 / 2) (0 : Space d) u t ≤ ENNReal.ofReal k) →
      ∀ zeta : ℝ → ℝ, (∀ t, zeta t ∈ Icc (0 : ℝ) 1) →
        (∫⁻ z in I ×ˢ N, ENNReal.ofReal
          (zeta z.1 ^ 2 * (Lambda * (2 * sigma / (sigma - rho)) ^ ((d : ℝ) + 2 * s) *
            (|levelPositivePart k (u z)| *
              ((1 / 2 : ℝ) ^ (-2 * s) * (tail s (1 / 2) (0 : Space d) u z.1).toReal))))) ≤
          ENNReal.ofReal (Ctail * (sigma - rho) ^ (-((d : ℝ) + 2))) *
            ((∫⁻ z in I ×ˢ N, ENNReal.ofReal (levelPositivePart k (u z) ^ 2)) +
              ENNReal.ofReal (k ^ 2) *
                (mixedLpNorm Q P I N (fun z => if k < u z then (1 : ℝ) else 0)) ^
                  (2 * (1 + κ))) := by
  intro κ Q P
  have tailData := unit_ordinaryTail_level_mass_bound s hs hds q r q' r' hgap
  refine tailData.elim ?_
  intro V hV
  let radial : ℝ := (1 / 2 : ℝ) ^ (-2 * s)
  have hradial : 0 ≤ radial := Real.rpow_nonneg (by norm_num) _
  let Ctail : ℝ := Lambda * 2 ^ ((d : ℝ) + 2 * s) * radial * V + 1
  have hV0 : 0 ≤ V := zero_le_one.trans hV.1
  have hCtail : 0 < Ctail := by
    have hc : 0 ≤ Lambda * 2 ^ ((d : ℝ) + 2 * s) * radial * V :=
      mul_nonneg (mul_nonneg (mul_nonneg hLambda (by positivity)) hradial) hV0
    dsimp [Ctail]
    linarith only [hc]
  refine ⟨Ctail, hCtail, ?_⟩
  intro rho sigma hhalf hrs hsigma I N u k hk hu hheight zeta hzrange
  let c : ℝ := Lambda * (2 * sigma / (sigma - rho)) ^ ((d : ℝ) + 2 * s)
  have hsigma0 : 0 < sigma := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2)
    (hhalf.trans hrs.le)
  have hg : 0 < sigma - rho := sub_pos.mpr hrs
  have hc0 : 0 ≤ c := mul_nonneg hLambda (Real.rpow_nonneg (by positivity) _)
  have hcoefficient : c * radial * V ≤ Ctail * (sigma - rho) ^ (-((d : ℝ) + 2)) := by
    have hr := unitRhs_ratio_bound (d := d) s hs hs1 rho sigma hhalf hrs hsigma
    have hm := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr hLambda) hradial) hV0
    have hpower0 : 0 ≤ (sigma - rho) ^ (-((d : ℝ) + 2)) := Real.rpow_nonneg hg.le _
    have hc : Lambda * 2 ^ ((d : ℝ) + 2 * s) * radial * V ≤ Ctail := by
      dsimp [Ctail]
      exact le_add_of_nonneg_right zero_le_one
    calc
      c * radial * V ≤
          (Lambda * 2 ^ ((d : ℝ) + 2 * s) * radial * V) *
            (sigma - rho) ^ (-((d : ℝ) + 2)) := by
        convert hm using 1
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hc hpower0
  have hpoint : ∀ z : SpaceTime d,
      ENNReal.ofReal (zeta z.1 ^ 2 * (c * (|levelPositivePart k (u z)| *
        (radial * (tail s (1 / 2) (0 : Space d) u z.1).toReal)))) ≤
      ENNReal.ofReal (c * radial) * ENNReal.ofReal
        ((tail s (1 / 2) (0 : Space d) u z.1).toReal * |levelPositivePart k (u z)|) := by
    intro z
    rw [← ENNReal.ofReal_mul (mul_nonneg hc0 hradial)]
    apply ENNReal.ofReal_le_ofReal
    have hzsq : zeta z.1 ^ 2 ≤ 1 := by
      have hz := hzrange z.1
      nlinarith only [mul_nonneg hz.1 (sub_nonneg.mpr hz.2), hz.2]
    calc
      _ ≤ 1 * (c * (|levelPositivePart k (u z)| *
          (radial * (tail s (1 / 2) (0 : Space d) u z.1).toReal))) :=
        mul_le_mul_of_nonneg_right hzsq
          (mul_nonneg hc0 (mul_nonneg (abs_nonneg _)
            (mul_nonneg hradial ENNReal.toReal_nonneg)))
      _ = _ := by ring
  have ht := hV.2 rho sigma hhalf hrs hsigma u k hk hu hheight
  calc
    _ ≤ ∫⁻ z in I ×ˢ N, ENNReal.ofReal (c * radial) * ENNReal.ofReal
        ((tail s (1 / 2) (0 : Space d) u z.1).toReal * |levelPositivePart k (u z)|) :=
      lintegral_mono hpoint
    _ = ENNReal.ofReal (c * radial) *
        (∫⁻ z in I ×ˢ N, ENNReal.ofReal
          ((tail s (1 / 2) (0 : Space d) u z.1).toReal * |levelPositivePart k (u z)|)) := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ENNReal.ofReal (c * radial) * (ENNReal.ofReal V *
        ((∫⁻ z in I ×ˢ N, ENNReal.ofReal (levelPositivePart k (u z) ^ 2)) +
          ENNReal.ofReal (k ^ 2) *
            (mixedLpNorm Q P I N (fun z => if k < u z then (1 : ℝ) else 0)) ^
              (2 * (1 + κ)))) := mul_le_mul' le_rfl ht
    _ = ENNReal.ofReal (c * radial * V) *
        ((∫⁻ z in I ×ˢ N, ENNReal.ofReal (levelPositivePart k (u z) ^ 2)) +
          ENNReal.ofReal (k ^ 2) *
            (mixedLpNorm Q P I N (fun z => if k < u z then (1 : ℝ) else 0)) ^
              (2 * (1 + κ))) := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul (mul_nonneg hc0 hradial)]
    _ ≤ _ := mul_le_mul' (ENNReal.ofReal_le_ofReal hcoefficient) le_rfl

/-- For an actual nonnegative integrable spacetime density, its real sliced
integral and its ENN integral agree. This is the normalization needed to apply
the tail bound to the literal real far term of the raw RHS. -/
theorem nonnegative_slice_integral_ofReal_eq
    {d : ℕ} (a b : ℝ) (hab : a ≤ b) (D : Set (Space d))
    (g : SpaceTime d → ℝ)
    (hg : Integrable g (volume.restrict (Ioo a b ×ˢ D)))
    (hg0 : ∀ᵐ z ∂volume.restrict (Ioo a b ×ˢ D), 0 ≤ g z) :
    ENNReal.ofReal (∫ t in a..b, ∫ x in D, g (t, x)) =
      ∫⁻ z in Ioo a b ×ˢ D, ENNReal.ofReal (g z) := by
  have hgprod : Integrable g ((volume.restrict (Ioo a b)).prod (volume.restrict D)) := by
    rw [← spacetime_restrict_eq_prod]
    exact hg
  rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo]
  calc
    _ = ENNReal.ofReal (∫ z in Ioo a b ×ˢ D, g z) := by
      congr 1
      rw [spacetime_restrict_eq_prod]
      exact (integral_prod _ hgprod).symm
    _ = _ := ofReal_integral_eq_lintegral_ofReal hg hg0

end MathLeanDirichletHeatKernelBounds.Internal.Interior
