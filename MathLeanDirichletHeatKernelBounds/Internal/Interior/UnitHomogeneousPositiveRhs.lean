/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Interior.UnitPositiveRawRhs
import MathLeanDirichletHeatKernelBounds.Internal.Interior.UnitPositiveCaccioppoliInputs
import MathLeanDirichletHeatKernelBounds.Internal.Interior.UnitPositiveCutoffData
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Dimension-free zero-source estimate for the literal positive-level RHS.
This is an analytic helper: the continuous shifted trace is supplied honestly;
the homogeneous PDE consumer must construct it from its actual UnitRaw path.
No forcing estimate, critical embedding, or energy-response bound is used. -/

@[expose] public section
noncomputable section
namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open MeasureTheory Set Filter
open MathLeanDirichletHeatKernelBounds.Internal
open MathLeanDirichletHeatKernelBounds.Internal.Variational
open scoped Topology ENNReal NNReal Interval

private theorem homogeneousRhs_ratio_le {d : ℕ} (s : ℝ) (hs : 0 < s)
    (rho sigma : ℝ) (hhalf : 1 / 2 ≤ rho) (hrs : rho < sigma) (hsigma : sigma ≤ 1) :
    (2 * sigma / (sigma - rho)) ^ ((d : ℝ) + 2 * s) ≤
      2 ^ ((d : ℝ) + 2 * s) * (sigma - rho) ^ (-((d : ℝ) + 2 * s + 2)) := by
  have hsigma0 : 0 < sigma := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2)
    (hhalf.trans hrs.le)
  have hg : 0 < sigma - rho := sub_pos.mpr hrs
  have hg1 : sigma - rho ≤ 1 := by linarith only [hhalf, hsigma]
  have hp : 0 ≤ (d : ℝ) + 2 * s := by positivity
  have hn : (2 * sigma) ^ ((d : ℝ) + 2 * s) ≤ 2 ^ ((d : ℝ) + 2 * s) :=
    Real.rpow_le_rpow (by positivity) (by linarith only [hsigma]) hp
  have hgpow : (sigma - rho) ^ (-((d : ℝ) + 2 * s)) ≤
      (sigma - rho) ^ (-((d : ℝ) + 2 * s + 2)) :=
    Real.rpow_le_rpow_of_exponent_ge hg hg1 (by linarith)
  calc
    _ = (2 * sigma) ^ ((d : ℝ) + 2 * s) *
        (sigma - rho) ^ (-((d : ℝ) + 2 * s)) := by
      rw [Real.div_rpow (by positivity) hg.le, Real.rpow_neg hg.le, div_eq_mul_inv]
    _ ≤ _ := mul_le_mul hn hgpow (Real.rpow_nonneg hg.le _) (by positivity)

private theorem homogeneousRhs_far_bound {Lambda radial k L q r G far : ℝ}
    (hLambda : 0 ≤ Lambda) (hradial : 0 ≤ radial) (hk : 0 ≤ k) (hL : 0 ≤ L)
    (hratio : q ≤ r * G) (hq : 0 ≤ q) (hfar : far ≤ radial * (k * L)) :
    Lambda * q * far ≤ (Lambda * r * radial * G) * (k * L) := by
  calc
    _ ≤ (Lambda * q) * (radial * (k * L)) :=
      mul_le_mul_of_nonneg_left hfar (mul_nonneg hLambda hq)
    _ ≤ (Lambda * (r * G)) * (radial * (k * L)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hratio hLambda)
        (mul_nonneg hradial (mul_nonneg hk hL))
    _ = _ := by ring

private theorem homogeneousRhs_sum {G M T Ct Cn Cf t n f : ℝ}
    (hG : 0 ≤ G) (hM : 0 ≤ M) (hT : 0 ≤ T) (hCt : 0 ≤ Ct) (hCn : 0 ≤ Cn) (hCf : 0 ≤ Cf)
    (ht : t ≤ (Ct * G) * M) (hn : n ≤ (Cn * G) * M) (hf : f ≤ (Cf * G) * T) :
    t + n + f ≤ ((Ct + Cn + Cf + 1) * G) * (M + T) := by
  have hA : Ct + Cn ≤ Ct + Cn + Cf + 1 := by linarith
  have hB : Cf ≤ Ct + Cn + Cf + 1 := by linarith
  calc
    _ ≤ ((Ct + Cn) * G) * M + (Cf * G) * T :=
      (add_le_add (add_le_add ht hn) hf).trans_eq (by ring)
    _ ≤ ((Ct + Cn + Cf + 1) * G) * M + ((Ct + Cn + Cf + 1) * G) * T :=
      add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hA hG) hM)
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hB hG) hT)
    _ = _ := by ring

/-- The homogeneous positive-level estimate bounds the integrated cutoff errors, with no
restriction `2s < d`. The open-interval masses agree with the closed-endpoint integrals because
the endpoints have measure zero. -/
theorem unit_homogeneous_positiveLevel_raw_rhs_bound
    {d : ℕ} (_hd : 0 < d) (s : ℝ) (hs0 : 0 < s) (_hs1 : s < 1)
    (Lambda Cnear Ctime : ℝ) (hLambda : 0 ≤ Lambda)
    (hCnear : 0 ≤ Cnear) (hCtime : 0 ≤ Ctime) :
    ∃ C : ℝ, 0 < C ∧
      ∀ rho sigma : ℝ, 1 / 2 ≤ rho → rho < sigma → sigma ≤ 1 →
      let a := -sigma ^ (2 * s)
      let I := Ioo a 0
      let N := Metric.ball (0 : Space d) sigma
      ∀ E : Set (Space d), MeasurableSet E → E ⊆ N →
      ∀ eta : Space d → ℝ, Measurable eta →
        (∀ x, eta x ∈ Icc (0 : ℝ) 1) → Function.support eta ⊆ N →
      ∀ zeta : ℝ → ℝ, ContDiff ℝ 1 zeta →
        (∀ t, zeta t ∈ Icc (0 : ℝ) 1) →
        (∀ t, |deriv zeta t| ≤ Ctime / (sigma - rho) ^ 2) →
      ∀ u : SpaceTime d → ℝ,
        AEStronglyMeasurable u (volume.restrict (Ioo (-1) 0 ×ˢ univ)) →
        MemLp u 2 (volume.restrict
          (Ioo (-1) 0 ×ˢ Metric.ball (0 : Space d) 1)) →
      ∀ k : ℝ, 0 < k →
        (∀ᵐ t ∂volume.restrict (Ioo (-1) 0),
          tail s (1 / 2) (0 : Space d) u t ≤ ENNReal.ofReal k) →
      ∀ hlevel : ℝ → Lp ℝ 2 (volume.restrict E),
        ContinuousOn hlevel (Icc a 0) →
        (∀ᵐ t ∂volume.restrict I,
          (hlevel t : Space d → ℝ) =ᵐ[volume.restrict E]
            (fun x => eta x * (u (t, x) - k))) →
      let mass := fun t => ∫ x in N, levelPositivePart k (u (t, x)) ^ 2
      let far := fun t => (∫ x in N, |levelPositivePart k (u (t, x))|) *
        ((1 / 2 : ℝ) ^ (-2 * s) * (tail s (1 / 2) (0 : Space d) u t).toReal)
      let D :=
        (∫ t in a..0, |deriv (fun t => zeta t ^ 2) t| * positivePartPotential (hlevel t)) +
        Cnear * Lambda * (sigma - rho) ^ (-2 * s) *
          (∫ t in a..0, zeta t ^ 2 * mass t) +
        Lambda * (2 * sigma / (sigma - rho)) ^ ((d : ℝ) + 2 * s) *
          (∫ t in a..0, zeta t ^ 2 * far t)
      IntervalIntegrable (fun t => |deriv (fun t => zeta t ^ 2) t| *
        positivePartPotential (hlevel t)) volume a 0 ∧
      IntervalIntegrable (fun t => zeta t ^ 2 * mass t) volume a 0 ∧
      IntervalIntegrable (fun t => zeta t ^ 2 * far t) volume a 0 ∧
      D ≤ C * (sigma - rho) ^ (-((d : ℝ) + 2 * s + 2)) *
        ((∫ z in I ×ˢ N, levelPositivePart k (u z) ^ 2) +
          k * (∫ z in I ×ˢ N, |levelPositivePart k (u z)|)) := by
  let radial : ℝ := (1 / 2 : ℝ) ^ (-2 * s)
  let Cfar : ℝ := Lambda * 2 ^ ((d : ℝ) + 2 * s) * radial
  have hradial : 0 ≤ radial := Real.rpow_nonneg (by norm_num) _
  have hCfar : 0 ≤ Cfar := mul_nonneg (mul_nonneg hLambda (by positivity)) hradial
  let C : ℝ := Ctime + Cnear * Lambda + Cfar + 1
  have hnear : 0 ≤ Cnear * Lambda := mul_nonneg hCnear hLambda
  have hC : 0 < C := by dsimp [C]; linarith only [hCtime, hnear, hCfar]
  refine ⟨C, hC, ?_⟩
  intro rho sigma hhalf hrs hsigma a I N E _hE hEN eta _heta hrange _hsupport
    zeta hzeta hzrange hzderiv u huUnit hL2Unit k hk hheightUnit hlevel hcont hshift mass far D
  have hg : 0 < sigma - rho := sub_pos.mpr hrs
  have hg1 : sigma - rho ≤ 1 := by linarith only [hhalf, hsigma]
  have hsigma0 : 0 < sigma := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2)
    (hhalf.trans hrs.le)
  have hab : a < 0 := neg_lt_zero.mpr (Real.rpow_pos_of_pos hsigma0 (2 * s))
  have hsigmapow1 : sigma ^ (2 * s) ≤ 1 := by
    simpa only [Real.one_rpow] using
      Real.rpow_le_rpow hsigma0.le hsigma (by positivity : 0 ≤ 2 * s)
  have hI : I ⊆ Ioo (-1) 0 := fun t ht =>
    ⟨lt_of_le_of_lt (neg_le_neg hsigmapow1) ht.1, ht.2⟩
  have hN : N ⊆ Metric.ball (0 : Space d) 1 := Metric.ball_subset_ball hsigma
  have hu : AEStronglyMeasurable u (volume.restrict (I ×ˢ univ)) :=
    huUnit.mono_measure (Measure.restrict_mono (Set.prod_mono hI Subset.rfl) le_rfl)
  have hL2 : MemLp u 2 (volume.restrict (I ×ˢ N)) :=
    hL2Unit.mono_measure (Measure.restrict_mono (Set.prod_mono hI hN) le_rfl)
  have hheight : ∀ᵐ t ∂volume.restrict I,
      tail s (1 / 2) (0 : Space d) u t ≤ ENNReal.ofReal k :=
    ae_restrict_of_ae_restrict_of_subset hI hheightUnit
  let G : ℝ := (sigma - rho) ^ (-((d : ℝ) + 2 * s + 2))
  have hG : 0 ≤ G := Real.rpow_nonneg hg.le _
  have hgtime : (sigma - rho) ^ (-2 : ℝ) ≤ G :=
    Real.rpow_le_rpow_of_exponent_ge hg hg1 (by
      have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
      linarith only [hd0, hs0])
  have hgnear : (sigma - rho) ^ (-2 * s) ≤ G :=
    Real.rpow_le_rpow_of_exponent_ge hg hg1 (by
      have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
      linarith only [hd0])
  let v : SpaceTime d → ℝ := fun z => levelPositivePart k (u z)
  let chi : ℝ → ℝ := fun t => zeta t ^ 2
  let lmass : ℝ → ℝ := fun t => ∫ x in N, |v (t, x)|
  let M : ℝ := ∫ z in I ×ˢ N, v z ^ 2
  let L : ℝ := ∫ z in I ×ˢ N, |v z|
  have hchi1 : ∀ t, chi t ≤ 1 := by
    intro t
    have hz := hzrange t
    dsimp [chi]
    nlinarith only [mul_nonneg hz.1 (sub_nonneg.mpr hz.2), hz.2]
  have hvN : MemLp v 2 (volume.restrict (I ×ˢ N)) :=
    (levelPositivePart_lipschitz k).comp_memLp (max_eq_right (sub_nonpos.mpr hk.le)) hL2
  let : IsFiniteMeasure (volume.restrict I) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure (volume.restrict N) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have hvProd : MemLp v 2 ((volume.restrict I).prod (volume.restrict N)) := by
    rw [← spacetime_restrict_eq_prod]
    exact hvN
  have hsqProd : Integrable (fun z : SpaceTime d => v z ^ 2)
      ((volume.restrict I).prod (volume.restrict N)) := hvProd.integrable_sq
  have habsProd : Integrable (fun z : SpaceTime d => |v z|)
      ((volume.restrict I).prod (volume.restrict N)) := by
    simpa only [Real.norm_eq_abs, Pi.mul_def] using (MemLp.integrable (by norm_num) hvProd).norm
  have hmass : IntegrableOn mass I volume := hsqProd.integral_prod_left
  have hlmass : IntegrableOn lmass I volume := habsProd.integral_prod_left
  have hmass0 : ∀ t, 0 ≤ mass t := fun t => integral_nonneg (fun x => sq_nonneg _)
  have hlmass0 : ∀ t, 0 ≤ lmass t := fun t => integral_nonneg (fun x => abs_nonneg _)
  -- Establish true tail finiteness before any use of its real value.
  have htailBound : ∀ᵐ t ∂volume.restrict I,
      (tail s (1 / 2) (0 : Space d) u t).toReal ≤ k := by
    filter_upwards [hheight] with t ht
    simpa only [ENNReal.toReal_ofReal hk.le] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top ht
  have htailLp := ordinaryTail_height_memLp s (1 / 2) (0 : Space d) a 0 u hu
    k hk.le hheight 2
  have htailProd := htailLp.comp_fst (volume.restrict N)
  have hbaseProd : Integrable (fun z : SpaceTime d =>
      |v z| * (tail s (1 / 2) (0 : Space d) u z.1).toReal)
      ((volume.restrict I).prod (volume.restrict N)) := by
    simpa only [Real.norm_eq_abs, Pi.mul_def] using hvProd.norm.integrable_mul htailProd
  have hfar : IntegrableOn far I volume := by
    have hp := hbaseProd.integral_prod_left.const_mul radial
    apply hp.congr
    filter_upwards [] with t
    dsimp only [far, v, radial]
    rw [integral_mul_const]
    ring
  have hchiMass : IntegrableOn (fun t => chi t * mass t) I volume :=
    IntegrableOn.continuousOn_mul_of_subset (hzeta.continuous.pow 2).continuousOn hmass
      isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self
  have hchiFar : IntegrableOn (fun t => chi t * far t) I volume :=
    IntegrableOn.continuousOn_mul_of_subset (hzeta.continuous.pow 2).continuousOn hfar
      isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self
  have hpositive := positive_level_trace_of_shifted_sections I E eta
    (fun x => (hrange x).1) u k hlevel hshift
  have hsections := regional_level_sections_of_spacetime_L2 I N u hu hL2 k hk.le
  have hlocal : ∀ᵐ t ∂volume.restrict I,
      MemLp (fun x => v (t, x)) 2 (volume.restrict N) :=
    hsections.mono fun _ ht => ht.2.2
  have hderivative := positiveLevel_cutoff_timeDerivative_le_mass a 0 hab.le E N hEN
    eta hrange u k hlevel hcont hpositive hlocal hmass zeta hzeta hzrange
    Ctime (sigma - rho) hCtime hg hzderiv
  have hmassI := (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).2 hmass
  have hchiMassI := (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).2 hchiMass
  have hchiFarI := (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).2 hchiFar
  -- Only after integrability: Fubini and the actual null endpoint equality.
  have htimeMeasure : (volume : Measure ℝ).restrict (Ioc a 0) = volume.restrict I :=
    (Measure.restrict_congr_set Ioo_ae_eq_Ioc).symm
  have hMassEq : (∫ t in a..0, mass t) = M := by
    rw [intervalIntegral.integral_of_le hab.le, htimeMeasure]
    dsimp only [M]
    rw [spacetime_restrict_eq_prod]
    exact (integral_prod _ hsqProd).symm
  have hLEq : (∫ t in I, lmass t) = L := by
    dsimp only [L]
    rw [spacetime_restrict_eq_prod]
    exact (integral_prod _ habsProd).symm
  have hM0 : 0 ≤ M := integral_nonneg (fun z => sq_nonneg _)
  have hL0 : 0 ≤ L := integral_nonneg (fun z => abs_nonneg _)
  have hnearMass : (∫ t in a..0, chi t * mass t) ≤ M := by
    rw [← hMassEq]
    exact intervalIntegral.integral_mono_on hab.le hchiMassI hmassI
      (fun t _ => mul_le_of_le_one_left (hmass0 t) (hchi1 t))
  have hfarPoint : ∀ᵐ t ∂volume.restrict I,
      chi t * far t ≤ (radial * k) * lmass t := by
    filter_upwards [htailBound] with t ht
    have hfar0 : 0 ≤ far t := mul_nonneg (hlmass0 t)
      (mul_nonneg hradial ENNReal.toReal_nonneg)
    calc
      chi t * far t ≤ far t := mul_le_of_le_one_left hfar0 (hchi1 t)
      _ ≤ lmass t * (radial * k) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left ht hradial) (hlmass0 t)
      _ = _ := mul_comm _ _
  have hfarBound : (∫ t in a..0, chi t * far t) ≤ radial * (k * L) := by
    rw [intervalIntegral.integral_of_le hab.le, htimeMeasure]
    calc
      _ ≤ ∫ t in I, (radial * k) * lmass t :=
        integral_mono_ae hchiFar (hlmass.const_mul (radial * k)) hfarPoint
      _ = radial * (k * L) := by rw [integral_const_mul, hLEq]; ring
  have htimeCoeff : Ctime / (sigma - rho) ^ 2 ≤ Ctime * G := by
    calc
      _ = Ctime * (sigma - rho) ^ (-2 : ℝ) := by
        rw [Real.rpow_neg hg.le, Real.rpow_two, div_eq_mul_inv]
      _ ≤ _ := mul_le_mul_of_nonneg_left hgtime hCtime
  have ht : (∫ t in a..0, |deriv (fun t => zeta t ^ 2) t| *
      positivePartPotential (hlevel t)) ≤ (Ctime * G) * M := by
    have ht := hderivative.2
    rw [hMassEq] at ht
    exact ht.trans (mul_le_mul_of_nonneg_right htimeCoeff hM0)
  have hn : Cnear * Lambda * (sigma - rho) ^ (-2 * s) *
      (∫ t in a..0, chi t * mass t) ≤ ((Cnear * Lambda) * G) * M := by
    have hcoef := mul_le_mul_of_nonneg_left hgnear hnear
    exact (mul_le_mul_of_nonneg_left hnearMass
      (mul_nonneg hnear (Real.rpow_nonneg hg.le _))).trans
        (mul_le_mul_of_nonneg_right hcoef hM0)
  have hf := homogeneousRhs_far_bound hLambda hradial hk.le hL0
    (homogeneousRhs_ratio_le (d := d) s hs0 rho sigma hhalf hrs hsigma)
    (Real.rpow_nonneg (by positivity) _) hfarBound
  exact ⟨hderivative.1, hchiMassI, hchiFarI,
    homogeneousRhs_sum hG hM0 (mul_nonneg hk.le hL0) hCtime hnear hCfar ht hn hf⟩

end MathLeanDirichletHeatKernelBounds.Internal.Interior
