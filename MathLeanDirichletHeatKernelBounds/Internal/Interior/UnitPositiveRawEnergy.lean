/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Interior.NestedPositiveCoerciveBalance
import MathLeanDirichletHeatKernelBounds.Internal.Interior.UnitPositiveCutoffData
import MathLeanDirichletHeatKernelBounds.Internal.Interior.PositiveWeightedEndpoint
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.WeakSolutionTransport
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.WeightedParabolicEnergy
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Estimates.NestedTimeCutoff
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The actual unit positive-level PDE estimate with
unestimated physical mass, original unsquared tail, and physical source.
No active-set forcing absorption or iteration is asserted. -/

@[expose] public section
noncomputable section
namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open MeasureTheory Set Filter
open MathLeanDirichletHeatKernelBounds.Internal
open MathLeanDirichletHeatKernelBounds.Internal.Variational
open scoped Topology ENNReal NNReal Interval InnerProductSpace

private theorem unitRaw_potential {d : ℕ} {D : Set (Space d)}
    (h : Lp ℝ 2 (volume.restrict D)) :
    ‖positivePartL2 h‖ ^ 2 / 2 = positivePartPotential h := by
  rw [positivePartPotential]
  ring

private theorem unitRaw_weighted_potential {d : ℕ} {D : Set (Space d)}
    (c : ℝ) (h : Lp ℝ 2 (volume.restrict D)) :
    c * ‖positivePartL2 h‖ ^ 2 / 2 = c * positivePartPotential h := by
  rw [mul_div_assoc, unitRaw_potential]

private theorem unitRaw_source_integral {d : ℕ} {a e : ℝ}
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

private theorem unitRaw_scalar (lambda D X Y : ℝ) (hlambda : 0 < lambda)
    (hX : X ≤ D) (hY : (lambda / 2) * Y ≤ D) :
    2 * X + Y ≤ (2 + 2 / lambda) * D := by
  have hhalf : 0 < lambda / 2 := by positivity
  have hy : Y ≤ D / (lambda / 2) :=
    (le_div_iff₀ hhalf).2 (by linarith only [hY])
  have hquot : D / (lambda / 2) = (2 / lambda) * D := by
    field_simp [hlambda.ne']
  rw [hquot] at hy
  calc
    2 * X + Y ≤ 2 * D + (2 / lambda) * D :=
      add_le_add (mul_le_mul_of_nonneg_left hX (by norm_num)) hy
    _ = (2 + 2 / lambda) * D := by ring

/-- Integrating the weighted fractional energy preserves the real interval integral. -/
theorem fractionalEnergy_timeCutoff_lintegral_eq_ofReal {d : ℕ} (s a b : ℝ) (hab : a ≤ b)
    (v : SpaceTime d → ℝ) (ζ : ℝ → ℝ)
    (hfinite : ∀ᵐ t ∂volume.restrict (Ioo a b),
      fractionalEnergy s univ univ (fun x => v (t, x)) < ∞)
    (hweighted : IntervalIntegrable (fun t => ζ t ^ 2 *
      (fractionalEnergy s univ univ (fun x => v (t, x))).toReal) volume a b) :
    (∫⁻ t in Ioo a b, fractionalEnergy s univ univ (fun x => ζ t * v (t, x))) =
      ENNReal.ofReal (∫ t in a..b, ζ t ^ 2 *
        (fractionalEnergy s univ univ (fun x => v (t, x))).toReal) := by
  let E (t : ℝ) := fractionalEnergy s univ univ (fun x => v (t, x))
  have hInt := (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).1 hweighted
  rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo,
    ofReal_integral_eq_lintegral_ofReal hInt
      (Eventually.of_forall fun t => mul_nonneg (sq_nonneg (ζ t)) ENNReal.toReal_nonneg)]
  apply lintegral_congr_ae
  filter_upwards [hfinite] with t ht
  change fractionalEnergy s univ univ (fun x => ζ t * v (t, x)) =
    ENNReal.ofReal (ζ t ^ 2 * (E t).toReal)
  rw [fractionalEnergy_smul, ENNReal.ofReal_mul (sq_nonneg (ζ t)), ENNReal.ofReal_toReal ht.ne]

/-- Actual unit-cylinder positive-level testing, with the physical RHS left
unestimated. The cutoffs precede all PDE data and the level. The represented
paths, finite energy class, and bound are produced from the original PDE. -/
theorem publicWeak_unit_positiveLevel_raw_energy_exists
    {d : ℕ} (hd : 0 < d) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hds : 2 * s < (d : ℝ)) (q r : ℝ≥0∞) (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hgap : 2 * s * invExponent q + (d : ℝ) * invExponent r < 2 * s) :
    ∃ Cchi : ℝ, 0 < Cchi ∧ ∃ Cnear : ℝ, 0 < Cnear ∧
      Cnear = (Cchi ^ 2 + 1) *
        ((d : ℝ) * (volume : Measure (Space d)).real (Metric.ball (0 : Space d) 1) *
          ((2 - 2 * s)⁻¹ + (2 * s)⁻¹)) ∧
      ∃ Ctime : ℝ, 0 < Ctime ∧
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
      let a := -sigma ^ (2 * s)
      let I := Ioo a 0
      let E := Ω ∩ Metric.ball (0 : Space d) ((rho + 3 * sigma) / 4)
      letI : NormedAddCommGroup (HsZero d s E) := inferInstance
      letI : InnerProductSpace ℝ (HsZero d s E) := inferInstance
      ∃ (hlevel : ℝ → Lp ℝ 2 (volume.restrict E)) (P W : ParabolicEnergy d s E I),
        ContinuousOn hlevel (Icc a 0) ∧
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
        let D :=
          (∫ t in a..0, |deriv (fun t => zeta t ^ 2) t| * positivePartPotential (hlevel t)) +
          Cnear * Lambda * (sigma - rho) ^ (-2 * s) *
            (∫ t in a..0, zeta t ^ 2 *
              (∫ x in Metric.ball (0 : Space d) sigma, levelPositivePart k (u (t, x)) ^ 2)) +
          Lambda * (2 * sigma / (sigma - rho)) ^ ((d : ℝ) + 2 * s) *
            (∫ t in a..0, zeta t ^ 2 *
              ((∫ x in Metric.ball (0 : Space d) sigma, |levelPositivePart k (u (t, x))|) *
                ((1 / 2 : ℝ) ^ (-2 * s) * (tail s (1 / 2) (0 : Space d) u t).toReal))) +
          ∫ t in a..0, |zeta t ^ 2 *
            (∫ x in E, f (t, x) * (eta x ^ 2 * levelPositivePart k (u (t, x))))|
        0 ≤ D ∧
          (mixedLpNorm ∞ 2 I univ
            (fun z => zeta z.1 * (eta z.2 * levelPositivePart k (u z)))) ^ 2 +
            (∫⁻ t in I, fractionalEnergy s univ univ
              (fun x => zeta t * (eta x * levelPositivePart k (u (t, x))))) ≤
            ENNReal.ofReal ((2 + 2 / lambda) * D) := by
  obtain ⟨Cchi, hCchi, Cnear, hCnear, hCnearEq, hspatial⟩ :=
    publicWeak_nestedCutoff_positiveLevel_coercive_weighted_balance_exists
      hd hs0 hs1 hds q r hq hr hgap
  obtain ⟨Ctime, hCtime, htime⟩ := exists_nested_parabolic_time_cutoff s hs0 hs1
  refine ⟨Cchi, hCchi, Cnear, hCnear, hCnearEq, Ctime, hCtime, ?_⟩
  intro rho sigma hhalf hrs hsigma
  obtain ⟨eta, hsmooth, hrange, hone, hcompact, _, hsupport', hlip, hpaths⟩ :=
    hspatial (0 : Space d) 1 rho sigma (by norm_num) hhalf hrs hsigma
  obtain ⟨zeta, hzeta, hzrange, hzzero, hzone, hzderiv⟩ :=
    htime 1 (by norm_num) rho sigma hhalf hrs hsigma 0
  have hzderiv' : ∀ t, |deriv zeta t| ≤ Ctime / (sigma - rho) ^ 2 := by
    intro t
    simpa only [Real.one_rpow, mul_one] using hzderiv t
  refine ⟨eta, zeta, hsmooth, hrange, hone, hcompact, hsupport', hlip,
    hzeta, hzrange, ?_, ?_, hzderiv', ?_⟩
  · intro t ht
    exact hzzero t (by simpa only [zero_sub] using ht)
  · intro t ht
    exact hzone t (by simpa only [zero_sub] using ht)
  intro Ω hΩ lambda Lambda K hK hlambda hLambda u f hu hzero k hk hfheight htailheight a I E
  let : NormedAddCommGroup (HsZero d s E) := inferInstance
  let : InnerProductSpace ℝ (HsZero d s E) := inferInstance
  have hsigma0 : 0 < sigma := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) (hhalf.trans hrs.le)
  have hsigmapow : 0 < sigma ^ (2 * s) := Real.rpow_pos_of_pos hsigma0 _
  have hsigmapow1 : sigma ^ (2 * s) ≤ 1 := by
    simpa only [Real.one_rpow] using
      Real.rpow_le_rpow hsigma0.le hsigma (by positivity : 0 ≤ 2 * s)
  have hab : a < 0 := by dsimp [a]; linarith only [hsigmapow]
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
  have htailI := htail1.mono_measure (Measure.restrict_mono hI le_rfl)
  obtain ⟨_, _, _, hdata⟩ := hpaths a 0 hab Ω hΩ lambda Lambda K hK hlambda hLambda
    u f huI hzeroI htailI hfN
  obtain ⟨_, hlevel, P, pdata⟩ := hdata k hk.le
  rcases pdata with ⟨_hcE, _hlevelEq, hcont, hshift, _hpositive, hPrep, hPdomain,
    _hpair, _hform, hsource, henergyFinite, henergyInt, hmassInt, hfarInt,
    _hAC, hweighted, hcoercive⟩
  let v : SpaceTime d → ℝ := fun z => eta z.2 * levelPositivePart k (u z)
  let chi : ℝ → ℝ := fun t => zeta t ^ 2
  let energy : ℝ → ℝ := fun t =>
    (fractionalEnergy s univ univ (fun x => v (t, x))).toReal
  let mass : ℝ → ℝ := fun t =>
    ∫ x in Metric.ball (0 : Space d) sigma, levelPositivePart k (u (t, x)) ^ 2
  let far : ℝ → ℝ := fun t =>
    (∫ x in Metric.ball (0 : Space d) sigma, |levelPositivePart k (u (t, x))|) *
      ((1 / 2 : ℝ) ^ (-2 * s) * (tail s (1 / 2) (0 : Space d) u t).toReal)
  let source : SpaceTime d → ℝ :=
    fun z => f z * (eta z.2 ^ 2 * levelPositivePart k (u z))
  let F : ℝ → ℝ := fun t => ∫ x in E, source (t, x)
  let Ac : ℝ := Cnear * Lambda * (sigma - rho) ^ (-2 * s)
  let Bc : ℝ := Lambda * (2 * sigma / (sigma - rho)) ^ ((d : ℝ) + 2 * s)
  let hplus := fun t => positivePartL2 (hlevel t)
  let X := traceWeightedSup a 0 zeta hplus
  let Y : ℝ := ∫ t in a..0, chi t * energy t
  let D : ℝ := (∫ t in a..0, |deriv chi t| * positivePartPotential (hlevel t)) +
    Ac * (∫ t in a..0, chi t * mass t) + Bc * (∫ t in a..0, chi t * far t) +
    ∫ t in a..0, |chi t * F t|
  have hLambda0 : 0 ≤ Lambda := hlambda.le.trans hLambda
  have hAc : 0 ≤ Ac := mul_nonneg (mul_nonneg hCnear.le hLambda0)
    (Real.rpow_nonneg (sub_pos.mpr hrs).le _)
  have hBc : 0 ≤ Bc := mul_nonneg hLambda0 (Real.rpow_nonneg (by positivity) _)
  have hchi : ContDiff ℝ 1 chi := (hzeta.of_le (by simp)).pow 2
  have hza : zeta a = 0 := hzzero a (by dsimp [a]; simp only [zero_sub, le_refl])
  have hFint : IntegrableOn F I volume := by
    rw [spacetime_restrict_eq_prod] at hsource
    exact hsource.integral_prod_left
  have hbalance : ∀ e ∈ Icc a 0,
      zeta e ^ 2 * ‖hplus e‖ ^ 2 / 2 - zeta a ^ 2 * ‖hplus a‖ ^ 2 / 2 +
          (lambda / 2) * (∫ t in a..e, chi t * energy t) ≤
        (∫ t in a..e, deriv chi t * (‖hplus t‖ ^ 2 / 2)) +
          Ac * (∫ t in a..e, chi t * mass t) + Bc * (∫ t in a..e, chi t * far t) +
          ∫ t in a..e, chi t * F t := by
    intro e he
    have hc := hcoercive a e (left_mem_Icc.mpr hab.le) he he.1 chi hchi
      (fun t _ => sq_nonneg (zeta t))
    have hw := hweighted a e (left_mem_Icc.mpr hab.le) he he.1 chi hchi
    have hfub := unitRaw_source_integral he.1 E source chi hw.2.2.1
    have hc' := hc.2.2.2
    rw [hfub] at hc'
    simpa only [hplus, unitRaw_weighted_potential, unitRaw_potential] using hc'
  have hplusCont : ContinuousOn hplus (Icc a 0) :=
    positivePartL2_continuous.comp_continuousOn hcont
  have endpoint := positiveWeightedEndpoint_sup_energy_le a 0 hab.le hplus hplusCont
    zeta (hzeta.of_le (by simp)) hzrange hza (lambda / 2) Ac Bc
    (by positivity) hAc hBc energy mass far F henergyInt hmassInt hfarInt hFint
    (fun _ _ => ENNReal.toReal_nonneg)
    (fun t _ => integral_nonneg (fun x => sq_nonneg _))
    (fun t _ => mul_nonneg (integral_nonneg (fun x => abs_nonneg _))
      (mul_nonneg (Real.rpow_nonneg (by norm_num) _) ENNReal.toReal_nonneg)) hbalance
  have hEndpoint : 0 ≤ D ∧ X ≤ D ∧ (lambda / 2) * Y ≤ D ∧
      IntervalIntegrable (fun t => chi t * energy t) volume a 0 := by
    simpa only [D, X, Y, hplus, unitRaw_potential] using endpoint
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
  have hEnergyEq := fractionalEnergy_timeCutoff_lintegral_eq_ofReal s a 0 hab.le
    v zeta henergyFinite hEndpoint.2.2.2
  have hX0 : 0 ≤ X := (traceWeightedSup_spec hab.le zeta hzeta.continuous hplus hplusCont).1
  have hY0 : 0 ≤ Y := intervalIntegral.integral_nonneg hab.le
    (fun t _ => mul_nonneg (sq_nonneg (zeta t)) ENNReal.toReal_nonneg)
  have hreal := unitRaw_scalar lambda D X Y hlambda hEndpoint.2.1 hEndpoint.2.2.1
  have hbound : (mixedLpNorm ∞ 2 I univ (fun z => zeta z.1 * v z)) ^ 2 +
      (∫⁻ t in I, fractionalEnergy s univ univ (fun x => zeta t * v (t, x))) ≤
        ENNReal.ofReal ((2 + 2 / lambda) * D) := by
    calc
      _ ≤ ENNReal.ofReal (2 * X) + ENNReal.ofReal Y := by
        rw [hEnergyEq]
        exact add_le_add hsingle le_rfl
      _ = ENNReal.ofReal (2 * X + Y) :=
        (ENNReal.ofReal_add (mul_nonneg (by norm_num) hX0) hY0).symm
      _ ≤ ENNReal.ofReal ((2 + 2 / lambda) * D) := ENNReal.ofReal_le_ofReal hreal
  exact ⟨hlevel, P, W, hcont, hshift, hPrep, hPdomain, hWrep, hAfin, hEfin,
    hEndpoint.1, hbound⟩

end MathLeanDirichletHeatKernelBounds.Internal.Interior
