/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Interior.ConcreteLogarithmicEnergy
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.WeightedBallPoincare
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.WeightedLogIntegrability
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.RadialIntegrals
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.KernelBasics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Static unit-ball logarithmic variance with the actual cutoff-square mean.
This supplies the spatial Poincaré step of FK13, proof of `prop:loglemma`,
and KW2022I, Lemma MSgen2. Original negative signed-pair integrability is
explicit data; no weak equation or time derivative is asserted here. -/

public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open MeasureTheory Set Filter
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ENNReal

/-- Convert a genuinely integrable real pair energy. At a diagonal point the
squared difference vanishes even when the extended kernel is infinite. -/
theorem weighted_pair_lintegral_eq_ofReal_integral
    {d : ℕ} {s lambda Lambda : ℝ} {K : Kernel d}
    (hK : IsEllipticKernel s lambda Lambda K) (t : ℝ)
    (ν : Measure (Space d × Space d)) (w v : Space d → ℝ)
    (hw : ∀ x, 0 ≤ w x)
    (hfinite : Integrable (fun z : Space d × Space d =>
      min (w z.1) (w z.2) * (v z.1 - v z.2)^2 * (K t z.1 z.2).toReal) ν) :
    (∫⁻ z : Space d × Space d,
      ENNReal.ofReal (min (w z.1) (w z.2) * (v z.1 - v z.2)^2) * K t z.1 z.2 ∂ν) =
      ENNReal.ofReal (∫ z : Space d × Space d,
        min (w z.1) (w z.2) * (v z.1 - v z.2)^2 * (K t z.1 z.2).toReal ∂ν) := by
  have hn (z : Space d × Space d) :
      0 ≤ min (w z.1) (w z.2) * (v z.1 - v z.2)^2 :=
    mul_nonneg (le_min (hw _) (hw _)) (sq_nonneg _)
  rw [ofReal_integral_eq_lintegral_ofReal hfinite
    (Eventually.of_forall fun z => mul_nonneg (hn z) ENNReal.toReal_nonneg)]
  apply lintegral_congr
  intro z
  by_cases hdiag : z.1 = z.2
  · simp only [hdiag, sub_self, zero_pow (by norm_num : 2 ≠ 0), mul_zero,
      ENNReal.ofReal_zero, zero_mul]
  · rw [ENNReal.ofReal_mul (hn z),
      ENNReal.ofReal_toReal (kernel_ne_top_offDiagonal hK t hdiag)]

/-- Data-only constants precede the kernel, time, raw locally square-integrable
function and regularization. The mean is the actual cutoff-square weighted
average. In particular neither a log norm nor a Poincaré bound is a premise. -/
theorem unit_spatial_log_variance_exists
    {d : ℕ} (hd : 0 < d) {s lambda Lambda : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1)
    (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ (K : Kernel d), IsEllipticKernel s lambda Lambda K →
      ∀ (t : ℝ) (u : Space d → ℝ), AEMeasurable u volume →
      (∀ᵐ x ∂volume, 0 ≤ u x) →
      MemLp u 2 (volume.restrict (Metric.ball (0 : Space d) 1)) →
      ∀ ε : ℝ, 0 < ε →
      let τ := ballCutoff (0 : Space d) 1 zero_lt_one
      let μ := (volume.restrict (Metric.ball (0 : Space d) 1)).withDensity
        (fun x => ENNReal.ofReal ((τ x)^2))
      let A := ⨍ x, -Real.log ((u x + ε) / τ x) ∂μ
      Integrable (energyIntegrand K t u (fun x => -(τ x)^2 / (u x + ε))) volume →
      Integrable (fun x => (-Real.log (u x + ε) - A)^2)
        (volume.restrict (Metric.ball (0 : Space d) (1 / 2))) ∧
      c * (∫ x in Metric.ball (0 : Space d) (1 / 2),
        (-Real.log (u x + ε) - A)^2) ≤
        energyForm K t u (fun x => -(τ x)^2 / (u x + ε)) + C := by
  let b := (volume : Measure (Space d)).real (Metric.ball (0 : Space d) (1 / 2))
  have hb : 0 < b := by
    dsimp only [b]
    rw [ball_volume_real_eq_radius_pow hd (0 : Space d) (by norm_num : (0 : ℝ) < 1 / 2)]
    exact mul_pos (pow_pos (by norm_num) _) (unit_ball_volume_real_pos hd)
  let P := (2 : ℝ)^((d : ℝ) + 2 * s) / (2 * lambda * b)
  have hP : 0 < P := div_pos (Real.rpow_pos_of_pos (by norm_num) _)
    (mul_pos (mul_pos (by norm_num) hlambda) hb)
  obtain ⟨Ccut, hCcut, henergy⟩ :=
    concrete_logarithmic_energy_exists hd hs0 hs1 hlambda hLambda
  refine ⟨1 / (8 * P), Ccut / 8, by positivity, by positivity, ?_⟩
  intro K hK t u hum hu0 hu2 ε hε
  dsimp only
  intro hraw
  let τ := ballCutoff (0 : Space d) 1 zero_lt_one
  let w := fun x => (τ x)^2
  let ν : Measure (Space d) := volume.restrict (Metric.ball 0 1)
  let μ := ν.withDensity (fun x => ENNReal.ofReal (w x))
  let f := fun x => max (hum.mk u x) 0
  let v := fun x => -Real.log ((f x + ε) / τ x)
  have hτm : Measurable τ := (ballCutoff_contDiff 0 1 zero_lt_one).continuous.measurable
  have hτ0 (x) : 0 ≤ τ x := (ballCutoff_mem_Icc 0 1 zero_lt_one x).1
  have hτ1 (x) : τ x ≤ 1 := (ballCutoff_mem_Icc 0 1 zero_lt_one x).2
  have hτcore (x : Space d) (hx : x ∈ Metric.ball 0 (1 / 2 : ℝ)) : τ x = 1 :=
    ballCutoff_one 0 1 zero_lt_one (Metric.ball_subset_closedBall hx)
  have hwm : Measurable w := hτm.pow_const 2
  have hw0 (x) : 0 ≤ w x := sq_nonneg _
  have hw1 (x) : w x ≤ 1 := by
    calc
      w x = τ x * τ x := pow_two _
      _ ≤ 1 * 1 := mul_le_mul (hτ1 x) (hτ1 x) (hτ0 x) zero_le_one
      _ = 1 := one_mul _
  have hwcore (x) (hx : x ∈ Metric.ball (0 : Space d) (1 / 2)) : w x = 1 := by
    dsimp only [w]
    rw [hτcore x hx, one_pow]
  have hμν : μ ≤ ν := by
    calc
      μ ≤ ν.withDensity 1 := withDensity_mono (Eventually.of_forall fun x => by
        simpa only [Pi.one_apply, ENNReal.ofReal_one] using
          ENNReal.ofReal_le_ofReal (hw1 x))
      _ = ν := withDensity_one
  have : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr
    (ball_volume_pos_finite (0 : Space d) zero_lt_one).2.ne
  have : IsFiniteMeasure μ := isFiniteMeasure_of_le ν hμν
  have hfm : Measurable f := hum.measurable_mk.max measurable_const
  have huf : u =ᵐ[volume] f := by
    filter_upwards [hum.ae_eq_mk, hu0] with x hx hx0
    dsimp only [f]
    rw [← hx, max_eq_left hx0]
  have hf2 : MemLp f 2 ν := (memLp_congr_ae (ae_restrict_of_ae huf)).1 hu2
  have hvm : Measurable v :=
    (Real.measurable_log.comp ((hfm.add measurable_const).div hτm)).neg
  have hv2 : MemLp v 2 μ :=
    (memLp_log_div_weightedDensity hfm (fun x => le_max_right _ _) hf2
      hτm hτ0 hτ1 hε).neg
  have hmean : (⨍ x, v x ∂μ) = ⨍ x, -Real.log ((u x + ε) / τ x) ∂μ := by
    apply average_congr
    filter_upwards [ae_mono hμν (ae_restrict_of_ae huf)] with x hx
    dsimp only [v]
    rw [← hx]
  have hμcore : μ.restrict (Metric.ball 0 (1 / 2 : ℝ)) =
      (volume : Measure (Space d)).restrict (Metric.ball 0 (1 / 2 : ℝ)) := by
    change (ν.withDensity _).restrict _ = _
    rw [restrict_withDensity measurableSet_ball]
    have hνcore : ν.restrict (Metric.ball 0 (1 / 2 : ℝ)) =
        (volume : Measure (Space d)).restrict (Metric.ball 0 (1 / 2 : ℝ)) := by
      exact Measure.restrict_restrict_of_subset (Metric.ball_subset_ball (by norm_num))
    rw [hνcore]
    calc
      _ = (volume.restrict (Metric.ball (0 : Space d) (1 / 2))).withDensity 1 := by
        apply withDensity_congr_ae
        filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
        simp only [hwcore x hx, ENNReal.ofReal_one, Pi.one_apply]
      _ = _ := withDensity_one
  have hvari : Integrable (fun x => (v x - ⨍ y, v y ∂μ)^2) μ :=
    (hv2.sub (memLp_const _)).integrable_sq
  have hcorei := hvari.restrict (s := Metric.ball (0 : Space d) (1 / 2))
  rw [hμcore] at hcorei
  have hcoreeq : (fun x => (v x - ⨍ y, v y ∂μ)^2) =ᵐ[
      volume.restrict (Metric.ball (0 : Space d) (1 / 2))]
      (fun x => (-Real.log (u x + ε) -
        ⨍ y, -Real.log ((u y + ε) / τ y) ∂μ)^2) := by
    filter_upwards [ae_restrict_of_ae huf, ae_restrict_mem measurableSet_ball] with x hx hxc
    rw [hmean]
    dsimp only [v]
    rw [← hx, hτcore x hxc, div_one]
  have hcorele : (∫ x in Metric.ball (0 : Space d) (1 / 2),
      (-Real.log (u x + ε) - ⨍ y, -Real.log ((u y + ε) / τ y) ∂μ)^2) ≤
      ∫ x, (v x - ⨍ y, v y ∂μ)^2 ∂μ := by
    have hh := integral_mono_measure
      (Measure.restrict_le_self (μ := μ) (s := Metric.ball (0 : Space d) (1 / 2)))
      (Eventually.of_forall fun x => sq_nonneg (v x - ⨍ y, v y ∂μ)) hvari
    rw [hμcore, integral_congr_ae hcoreeq] at hh
    exact hh
  let L := fun z : Space d × Space d =>
    min (w z.1) (w z.2) * (v z.1 - v z.2)^2 * (K t z.1 z.2).toReal
  have hL0 (z : Space d × Space d) : 0 ≤ L z :=
    mul_nonneg (mul_nonneg (le_min (hw0 _) (hw0 _)) (sq_nonneg _))
      ENNReal.toReal_nonneg
  obtain ⟨hLiRaw, hLboundRaw⟩ :=
    henergy K hK t (0 : Space d) 1 zero_lt_one u hum hu0 ε hε hraw
  have hpair : ∀ᵐ z ∂(volume : Measure (Space d × Space d)),
      u z.1 = f z.1 ∧ u z.2 = f z.2 := by
    rw [space_pair_volume_eq_prod]
    exact ae_pair_of_ae huf huf
  have hLeq : L =ᵐ[volume] (fun z : Space d × Space d =>
      min ((τ z.1)^2) ((τ z.2)^2) *
        (Real.log ((u z.1 + ε) / τ z.1) -
          Real.log ((u z.2 + ε) / τ z.2))^2 * (K t z.1 z.2).toReal) := by
    filter_upwards [hpair] with z hz
    dsimp only [L, w, v]
    rw [← hz.1, ← hz.2]
    ring
  have hLi : Integrable L volume := hLiRaw.congr hLeq.symm
  have hLbound : (∫ z, L z) ≤
      8 * energyForm K t u (fun x => -(τ x)^2 / (u x + ε)) + Ccut := by
    rw [integral_congr_ae hLeq]
    simpa only [Real.one_rpow, mul_one] using hLboundRaw
  have hνpair : ν.prod ν = (volume : Measure (Space d × Space d)).restrict
      (Metric.ball (0 : Space d) 1 ×ˢ Metric.ball (0 : Space d) 1) :=
    (space_pair_restrict_eq_prod _ _).symm
  have hLib : Integrable L (ν.prod ν) := by
    rw [hνpair]
    exact hLi.restrict
  have hLcompare : (∫ z, L z ∂(ν.prod ν)) ≤ ∫ z, L z := by
    rw [hνpair]
    exact integral_mono_measure Measure.restrict_le_self
      (Eventually.of_forall hL0) hLi
  have hpo := (weighted_ball_poincare_kernel_energy hd hs0 hs1 hlambda hLambda
    (0 : Space d) t zero_lt_one K hK w hwm hw0 hw1 hwcore v hvm hv2).2.2.2
  simp only [mul_one] at hpo
  have hconvert := weighted_pair_lintegral_eq_ofReal_integral hK t
    (ν.prod ν) w v hw0 hLib
  change ENNReal.ofReal (∫ x, (v x - ⨍ y, v y ∂μ)^2 ∂μ) ≤
    ENNReal.ofReal P * (∫⁻ z : Space d × Space d,
      ENNReal.ofReal (min (w z.1) (w z.2) * (v z.1 - v z.2)^2) *
        K t z.1 z.2 ∂(ν.prod ν)) at hpo
  rw [hconvert, ← ENNReal.ofReal_mul hP.le] at hpo
  have hLbn : 0 ≤ ∫ z, L z ∂(ν.prod ν) := integral_nonneg hL0
  have hreal : (∫ x, (v x - ⨍ y, v y ∂μ)^2 ∂μ) ≤
      P * (∫ z, L z ∂(ν.prod ν)) :=
    (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hP.le hLbn)).1 hpo
  have htotal := hcorele.trans (hreal.trans
    (mul_le_mul_of_nonneg_left (hLcompare.trans hLbound) hP.le))
  refine ⟨hcorei.congr hcoreeq, ?_⟩
  calc
    _ ≤ (1 / (8 * P)) * (P *
        (8 * energyForm K t u (fun x => -(τ x)^2 / (u x + ε)) + Ccut)) :=
      mul_le_mul_of_nonneg_left htotal (by positivity)
    _ = _ := by field_simp [hP.ne']; ring

end MathLeanDirichletHeatKernelBounds.Internal.Interior
