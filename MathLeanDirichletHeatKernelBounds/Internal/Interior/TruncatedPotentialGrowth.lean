/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Interior.InteriorTruncatedMixedBalance
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Closed-trace growth of the unforced positive-level potential.
The actual sharp PDE balance is used with temporal weight one. Its two
nonnegative energy terms are dropped, after integrability is supplied by
the PDE producer. The remaining actual densities are bounded by the given
truncation height and extended truncation-tail height. No measure-persistence
or pointwise initial value of the original public representative is asserted. -/

@[expose] public section
noncomputable section
namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open MeasureTheory Set Filter
open MathLeanDirichletHeatKernelBounds.Internal
open MathLeanDirichletHeatKernelBounds.Internal.Variational
open scoped Topology ENNReal NNReal Interval InnerProductSpace

private theorem truncatedGrowth_integral_upper {a b c e : ℝ}
    (hc : c ∈ Icc a b) (he : e ∈ Icc a b) (hce : c ≤ e)
    (v : ℝ → ℝ) (hv : Integrable v (volume.restrict (Ioo a b)))
    (C : ℝ) (hbound : ∀ᵐ t ∂volume.restrict (Ioo a b), v t ≤ C) :
    (∫ t in c..e, v t) ≤ (e - c) * C := by
  have hsub : Ioo c e ⊆ Ioo a b := fun t ht =>
    ⟨lt_of_le_of_lt hc.1 ht.1, lt_of_lt_of_le ht.2 he.2⟩
  have hvOn : IntegrableOn v (Ioo a b) volume := hv
  let : IsFiniteMeasure (volume.restrict (Ioo c e)) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  have hi := integral_mono_ae (hvOn.mono_set hsub) (integrable_const C)
    (hbound.filter_mono (ae_mono (Measure.restrict_mono hsub le_rfl)))
  have hi' : (∫ t in c..e, v t) ≤ ∫ _ in c..e, C := by
    simpa only [intervalIntegral.integral_of_le hce, integral_Ioc_eq_integral_Ioo] using hi
  exact hi'.trans_eq (by rw [intervalIntegral.integral_const, smul_eq_mul])

/-- Actual closed-trace potential growth for an unforced interior public
solution. Both height assumptions concern the actual positive truncation;
all trace/path and integrability data are constructed from the weak equation.
The constants and cutoff precede the solution, level and supplied heights. -/
theorem publicWeak_interiorCutoff_truncated_potential_growth_exists
    {d : ℕ} (hd : 0 < d) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hds : 2 * s < (d : ℝ)) :
    ∃ Cchi : ℝ, 0 < Cchi ∧
      ∃ Cnear : ℝ, 0 < Cnear ∧
        Cnear = (Cchi ^ 2 + 1) *
          ((d : ℝ) * (volume : Measure (Space d)).real
            (Metric.ball (0 : Space d) 1) * ((2 - 2 * s)⁻¹ + (2 * s)⁻¹)) ∧
      ∀ (x₀ : Space d) (R rho sigma : ℝ), 0 < R →
        R / 2 ≤ rho → rho < sigma → sigma ≤ R →
        let theta := (rho + 3 * sigma) / 4
        ∃ eta : Space d → ℝ,
          ContDiff ℝ (↑(⊤ : ℕ∞)) eta ∧
          (∀ x, eta x ∈ Icc (0 : ℝ) 1) ∧
          (∀ x ∈ Metric.closedBall x₀ rho, eta x = 1) ∧
          HasCompactSupport eta ∧
          tsupport eta ⊆ Metric.ball x₀ ((rho + theta) / 2) ∧
          tsupport eta ⊆ Metric.ball x₀ ((rho + sigma) / 2) ∧
          LipschitzWith (Real.toNNReal (Cchi / (sigma - rho))) eta ∧
        ∀ (a b : ℝ), a < b →
          ∀ (lambda Lambda : ℝ) (K : Kernel d),
            IsEllipticKernel s lambda Lambda K → 0 < lambda → lambda ≤ Lambda →
          ∀ u : SpaceTime d → ℝ,
            IsWeakSolution s K (Ioo a b) (Metric.ball x₀ R) u (fun _ => 0) →
            MemLp (fun t => (tail s (R / 2) x₀ u t).toReal) 2
              (volume.restrict (Ioo a b)) →
          ∀ (k M T : ℝ), 0 ≤ M → 0 ≤ T →
            (∀ᵐ z ∂volume.restrict (Ioo a b ×ˢ Metric.ball x₀ sigma),
              levelPositivePart k (u z) ≤ M) →
            (∀ᵐ t ∂volume.restrict (Ioo a b),
              tail s (R / 2) x₀ (fun z => levelPositivePart k (u z)) t ≤ ENNReal.ofReal T) →
            let I := Ioo a b
            let E := Metric.ball x₀ theta
            letI : NormedAddCommGroup (HsZero d s E) := inferInstance
            letI : InnerProductSpace ℝ (HsZero d s E) := inferInstance
            ∃ (hlevel : ℝ → Lp ℝ 2 (volume.restrict E))
              (P : ParabolicEnergy d s E I),
              ContinuousOn hlevel (Icc a b) ∧
              (∀ᵐ t ∂volume.restrict I,
                (hlevel t : Space d → ℝ) =ᵐ[volume.restrict E]
                  (fun x => eta x * (u (t, x) - k))) ∧
              (∀ᵐ t ∂volume.restrict I,
                (positivePartL2 (hlevel t) : Space d → ℝ) =ᵐ[volume.restrict E]
                  (fun x => eta x * levelPositivePart k (u (t, x)))) ∧
              ParabolicEnergy.Represents P
                (fun z => eta z.2 * levelPositivePart k (u z)) ∧
              (∀ᵐ t ∂volume.restrict I,
                HsZero.toL2Domain s E (P.val.1 t) = positivePartL2 (hlevel t)) ∧
              AbsolutelyContinuousOnInterval (fun t => positivePartPotential (hlevel t)) a b ∧
              ∀ c e : ℝ, c ∈ Icc a b → e ∈ Icc a b → c ≤ e →
                positivePartPotential (hlevel e) ≤ positivePartPotential (hlevel c) +
                  (e - c) *
                    (Cnear * Lambda * (sigma - rho) ^ (-2 * s) * M ^ 2 *
                        (volume : Measure (Space d)).real (Metric.ball x₀ sigma) +
                      Lambda * (2 * sigma / (sigma - rho)) ^ ((d : ℝ) + 2 * s) * M *
                        (volume : Measure (Space d)).real (Metric.ball x₀ sigma) *
                        ((R / 2) ^ (-2 * s) * T)) := by
  have hgap : 2 * s * invExponent (∞ : ℝ≥0∞) +
      (d : ℝ) * invExponent (∞ : ℝ≥0∞) < 2 * s := by
    simpa only [invExponent_top, mul_zero, zero_add] using mul_pos (by norm_num : (0 : ℝ) < 2) hs0
  have base := publicWeak_interiorCutoff_arbitraryLevel_truncated_mixed_weighted_balance_exists
    hd hs0 hs1 hds ∞ ∞ (by simp) (by simp) hgap
  refine base.elim ?_
  intro Cchi afterChi
  refine afterChi.2.elim ?_
  intro Cnear nearData
  refine ⟨Cchi, afterChi.1, Cnear, nearData.1, nearData.2.1, ?_⟩
  intro x₀ R rho sigma hR hhalf hrs hsigmaR theta
  have geometry := nearData.2.2 x₀ R rho sigma hR hhalf hrs hsigmaR
  refine geometry.elim ?_
  intro eta heta
  rcases heta with ⟨hsmooth, hrange, hone, hcompact, hsupport, hsupport', hlip, hpaths⟩
  refine ⟨eta, hsmooth, hrange, hone, hcompact, hsupport, hsupport', hlip, ?_⟩
  intro a b hab lambda Lambda K hK hlambda hLambda u hu hTail2 k M T hM hT hBound hTailHeight I E
  let : NormedAddCommGroup (HsZero d s E) := inferInstance
  let : InnerProductSpace ℝ (HsZero d s E) := inferInstance
  have hzeroNorm : mixedLpNorm ∞ ∞ I (Metric.ball x₀ R) (fun _ => (0 : ℝ)) < ∞ := by
    simp [mixedLpNorm]
  have paths := hpaths a b hab lambda Lambda K hK hlambda hLambda u (fun _ => 0)
    hu hTail2 hzeroNorm k
  refine paths.elim ?_
  intro hlevel afterH
  refine afterH.elim ?_
  intro P pdata
  rcases pdata with ⟨_, _, hcont, hshift, hpositive, hPrep, hPdomain, _, _, _,
    _, _, hmass, hfar, hMixed0, _, hAC, _, hweighted⟩
  let N := Metric.ball x₀ sigma
  let v : SpaceTime d → ℝ := fun z => levelPositivePart k (u z)
  let energy : ℝ → ℝ := fun t =>
    (fractionalEnergy s univ univ (fun x => eta x * v (t, x))).toReal
  let mass : ℝ → ℝ := fun t => ∫ x in N, v (t, x) ^ 2
  let far : ℝ → ℝ := fun t => (∫ x in N, |v (t, x)|) *
    ((R / 2) ^ (-2 * s) * (tail s (R / 2) x₀ v t).toReal)
  let mixed : ℝ → ℝ := fun t => (lambda / (2 * rho) ^ ((d : ℝ) + 2 * s)) *
    (∫ x in Metric.ball x₀ rho, v (t, x)) *
    (∫ y in Metric.ball x₀ rho, negativePart (u (t, y) - k))
  let A : ℝ := Cnear * Lambda * (sigma - rho) ^ (-2 * s)
  let B : ℝ := Lambda * (2 * sigma / (sigma - rho)) ^ ((d : ℝ) + 2 * s)
  have hgap0 : 0 < sigma - rho := sub_pos.mpr hrs
  have hrho : 0 < rho := (half_pos hR).trans_le hhalf
  have hsigma : 0 < sigma := hrho.trans hrs
  have hLambda0 : 0 ≤ Lambda := hlambda.le.trans hLambda
  have hA0 : 0 ≤ A := mul_nonneg (mul_nonneg nearData.1.le hLambda0)
    (Real.rpow_nonneg hgap0.le _)
  have hB0 : 0 ≤ B := mul_nonneg hLambda0
    (Real.rpow_nonneg (div_nonneg (by positivity : 0 ≤ 2 * sigma) hgap0.le) _)
  have hRadius0 : 0 ≤ (R / 2) ^ (-2 * s) := Real.rpow_nonneg (half_pos hR).le _
  have hVol0 : 0 ≤ (volume : Measure (Space d)).real N := ENNReal.toReal_nonneg
  have hum : AEStronglyMeasurable u (volume.restrict (I ×ˢ univ)) := hu.2.2.2.1
  have hvMeas : AEStronglyMeasurable v ((volume.restrict I).prod (volume.restrict N)) := by
    rw [← spacetime_restrict_eq_prod]
    exact ((levelPositivePart_lipschitz k).continuous.comp_aestronglyMeasurable hum).mono_measure
      (Measure.restrict_mono (Set.prod_mono (Subset.refl I) (subset_univ N)) le_rfl)
  have hBoundProd : ∀ᵐ z ∂((volume.restrict I).prod (volume.restrict N)), v z ≤ M := by
    rw [← spacetime_restrict_eq_prod]
    exact hBound
  have hBoundSlices := Measure.ae_ae_of_ae_prod hBoundProd
  have hSliceMeas := hvMeas.prodMk_left
  have : IsFiniteMeasure (volume.restrict N) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have hDensityBounds : ∀ᵐ t ∂volume.restrict I,
      mass t ≤ M ^ 2 * (volume : Measure (Space d)).real N ∧
      far t ≤ M * (volume : Measure (Space d)).real N * ((R / 2) ^ (-2 * s) * T) := by
    filter_upwards [hSliceMeas, hBoundSlices, hTailHeight] with t hmeas hbound htail
    have hp0 (x : Space d) : 0 ≤ v (t, x) := le_max_right _ _
    have hpLp : MemLp (fun x => v (t, x)) 2 (volume.restrict N) := by
      apply MemLp.of_bound hmeas M
      filter_upwards [hbound] with x hx
      simpa only [Real.norm_eq_abs, abs_of_nonneg (hp0 x)] using hx
    have hpSq : Integrable (fun x => v (t, x) ^ 2) (volume.restrict N) := by
      simpa only [Real.norm_eq_abs, sq_abs] using hpLp.integrable_sq
    have hpInt : Integrable (fun x => v (t, x)) (volume.restrict N) :=
      memLp_one_iff_integrable.mp (hpLp.mono_exponent (by norm_num))
    have hpAbs : Integrable (fun x => |v (t, x)|) (volume.restrict N) := by
      simpa only [Real.norm_eq_abs] using hpInt.norm
    have hmassBound : mass t ≤ M ^ 2 * (volume : Measure (Space d)).real N := by
      have hi := integral_mono_ae hpSq (integrable_const (M ^ 2))
        (hbound.mono (fun x hx => pow_le_pow_left₀ (hp0 x) hx 2))
      apply hi.trans_eq
      rw [setIntegral_const, smul_eq_mul]
      exact mul_comm _ _
    have hL1Bound : (∫ x in N, |v (t, x)|) ≤ M * (volume : Measure (Space d)).real N := by
      have hi := integral_mono_ae hpAbs (integrable_const M)
        (hbound.mono (fun x hx => by simpa only [abs_of_nonneg (hp0 x)] using hx))
      apply hi.trans_eq
      rw [setIntegral_const, smul_eq_mul]
      exact mul_comm _ _
    have htailFinite : tail s (R / 2) x₀ v t < ∞ := htail.trans_lt ENNReal.ofReal_lt_top
    have htailReal : (tail s (R / 2) x₀ v t).toReal ≤ T := by
      have ht := (ENNReal.toReal_le_toReal htailFinite.ne ENNReal.ofReal_ne_top).2 htail
      simpa only [ENNReal.toReal_ofReal hT] using ht
    refine ⟨hmassBound, ?_⟩
    exact mul_le_mul hL1Bound (mul_le_mul_of_nonneg_left htailReal hRadius0)
      (mul_nonneg hRadius0 ENNReal.toReal_nonneg) (mul_nonneg hM hVol0)
  refine ⟨hlevel, P, hcont, hshift, hpositive, hPrep, hPdomain, hAC, ?_⟩
  intro c e hc he hce
  have hb := hweighted c e hc he hce (fun _ => (1 : ℝ)) contDiff_const
    (fun _ _ => by norm_num)
  simp only [one_mul, deriv_const, zero_mul, integral_zero,
    intervalIntegral.integral_zero, zero_add, add_zero] at hb
  have hPotential : positivePartPotential (hlevel e) - positivePartPotential (hlevel c) +
      (lambda / 2) * (∫ t in c..e, energy t) + (∫ t in c..e, mixed t) ≤
      A * (∫ t in c..e, mass t) + B * (∫ t in c..e, far t) := hb.2.2.2.2
  have hEnergyNonneg : 0 ≤ (lambda / 2) * (∫ t in c..e, energy t) := by
    apply mul_nonneg (by linarith only [hlambda])
    exact intervalIntegral.integral_nonneg_of_forall hce (fun _ => ENNReal.toReal_nonneg)
  have hMixedNonneg : 0 ≤ ∫ t in c..e, mixed t :=
    intervalIntegral.integral_nonneg_of_forall hce hMixed0
  have hDrop : positivePartPotential (hlevel e) - positivePartPotential (hlevel c) ≤
      A * (∫ t in c..e, mass t) + B * (∫ t in c..e, far t) := by
    linarith only [hPotential, hEnergyNonneg, hMixedNonneg]
  have hMassI := truncatedGrowth_integral_upper hc he hce mass hmass
    (M ^ 2 * (volume : Measure (Space d)).real N) (hDensityBounds.mono (fun _ ht => ht.1))
  have hFarI := truncatedGrowth_integral_upper hc he hce far hfar
    (M * (volume : Measure (Space d)).real N * ((R / 2) ^ (-2 * s) * T))
    (hDensityBounds.mono (fun _ ht => ht.2))
  have hFinal := hDrop.trans (add_le_add
    (mul_le_mul_of_nonneg_left hMassI hA0) (mul_le_mul_of_nonneg_left hFarI hB0))
  have hscalar : A * ((e - c) * (M ^ 2 * (volume : Measure (Space d)).real N)) +
      B * ((e - c) * (M * (volume : Measure (Space d)).real N * ((R / 2) ^ (-2 * s) * T))) =
      (e - c) * (A * M ^ 2 * (volume : Measure (Space d)).real N +
        B * M * (volume : Measure (Space d)).real N * ((R / 2) ^ (-2 * s) * T)) := by ring
  rw [hscalar] at hFinal
  change positivePartPotential (hlevel e) ≤ positivePartPotential (hlevel c) +
    (e - c) * (A * M ^ 2 * (volume : Measure (Space d)).real N +
      B * M * (volume : Measure (Space d)).real N * ((R / 2) ^ (-2 * s) * T))
  linarith only [hFinal]

end MathLeanDirichletHeatKernelBounds.Internal.Interior
