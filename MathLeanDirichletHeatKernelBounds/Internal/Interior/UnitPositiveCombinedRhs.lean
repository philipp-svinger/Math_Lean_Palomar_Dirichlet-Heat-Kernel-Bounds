/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Interior.UnitPositiveRawRhs
import MathLeanDirichletHeatKernelBounds.Internal.Interior.UnitPositiveCaccioppoliInputs
import MathLeanDirichletHeatKernelBounds.Internal.Interior.UnitPositiveCutoffData
import MathLeanDirichletHeatKernelBounds.Internal.Interior.LevelCutoffComparison
import MathLeanDirichletHeatKernelBounds.Internal.Interior.ActiveSetMeasure
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Finiteness
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! All four terms of the literal raw positive-level RHS
are bounded together. The inputs are cutoff, trace, local L² and global
energy-class data; no energy-response or raw-RHS estimate is assumed. -/

@[expose] public section
noncomputable section
namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open MeasureTheory Set Filter
open MathLeanDirichletHeatKernelBounds.Internal
open MathLeanDirichletHeatKernelBounds.Internal.Variational
open scoped Topology ENNReal NNReal Interval

private theorem combinedRhs_coefficient
    (c1 c2 c3 beta epsilon G : ℝ)
    (h1 : 0 ≤ c1) (h2 : 0 ≤ c2) (h3 : 0 ≤ c3) (hb : 0 ≤ beta)
    (he : 0 < epsilon) (hG : 0 ≤ G) :
    c1 * G + c2 * G + c3 * G + (beta / epsilon) * G ≤
      (c1 + c2 + c3 + beta + 1) * (1 + 1 / epsilon) * G := by
  let C := c1 + c2 + c3 + beta + 1
  have hc : c1 + c2 + c3 ≤ C := by dsimp [C]; linarith only [hb]
  have hbc : beta ≤ C := by dsimp [C]; linarith only [h1, h2, h3]
  have hdiv := div_le_div_of_nonneg_right hbc he.le
  have hsum := add_le_add hc hdiv
  have hm := mul_le_mul_of_nonneg_right hsum hG
  calc
    c1 * G + c2 * G + c3 * G + (beta / epsilon) * G =
        (c1 + c2 + c3 + beta / epsilon) * G := by ring
    _ ≤ (C + C / epsilon) * G := hm
    _ = (c1 + c2 + c3 + beta + 1) * (1 + 1 / epsilon) * G := by
      dsimp [C]
      ring

private theorem combinedRhs_indicator_comparison {d : ℕ}
    (Q P : ℝ≥0∞) (hQ0 : Q ≠ 0) (hQfin : Q ≠ ∞)
    (hP0 : P ≠ 0) (hPfin : P ≠ ∞)
    (I : Set ℝ) (E N : Set (Space d)) (hEN : E ⊆ N)
    (hI : volume I < ∞) (hN : volume N < ∞)
    (u : SpaceTime d → ℝ)
    (hu : AEStronglyMeasurable u (volume.restrict (I ×ˢ univ))) (k : ℝ) :
    mixedLpNorm Q P I E (fun z => if k < u z then (1 : ℝ) else 0) ≤
      mixedLpNorm Q P I N (fun z => if k < u z then (1 : ℝ) else 0) ∧
    mixedLpNorm Q P I N (fun z => if k < u z then (1 : ℝ) else 0) < ∞ := by
  let um := hu.mk u
  let S : Set (SpaceTime d) := {z | k < um z}
  have hum : Measurable um := hu.measurable_mk
  have hS : MeasurableSet S := measurableSet_lt measurable_const hum
  have hchi : Measurable (S.indicator (fun _ => (1 : ℝ))) := measurable_const.indicator hS
  have hEq : ∀ D : Set (Space d),
      mixedLpNorm Q P I D (S.indicator (fun _ => (1 : ℝ))) =
        mixedLpNorm Q P I D (fun z => if k < u z then (1 : ℝ) else 0) := by
    intro D
    apply mixedLpNorm_congr_ae
    have heqD := ae_restrict_of_ae_restrict_of_subset
      (Set.prod_mono (Subset.refl I) (subset_univ D)) hu.ae_eq_mk
    filter_upwards [heqD] with z hz
    change u z = um z at hz
    simp only [S, indicator_apply, mem_ofPred_eq, hz]
  have hm := mixedLpNorm_mono_space Q P I hEN (S.indicator (fun _ => (1 : ℝ))) hchi
  have hf := (mixedLpNorm_indicator_const_one_bound Q P hQ0 hQfin hP0 hPfin
    I N hI hN S hS).2
  rw [hEq E, hEq N] at hm
  rw [hEq N] at hf
  exact ⟨hm, hf⟩

private theorem combinedRhs_time_near {d : ℕ} {s rho sigma Ctime Cnear Lambda k : ℝ}
    (hs1 : s < 1) (hhalf : 1 / 2 ≤ rho) (hrs : rho < sigma) (hsigma : sigma ≤ 1)
    (hCtime : 0 < Ctime) (hCnear : 0 < Cnear) (hLambda : 0 ≤ Lambda) (hk : 0 < k)
    (E : Set (Space d)) (eta : Space d → ℝ) (hrange : ∀ x, eta x ∈ Icc (0 : ℝ) 1)
    (zeta : ℝ → ℝ) (hzeta : ContDiff ℝ 1 zeta) (hzrange : ∀ t, zeta t ∈ Icc (0 : ℝ) 1)
    (hzderiv : ∀ t, |deriv zeta t| ≤ Ctime / (sigma - rho) ^ 2)
    (u : SpaceTime d → ℝ) (hlevel : ℝ → Lp ℝ 2 (volume.restrict E)) (gain : ℝ≥0∞) :
    let a := -sigma ^ (2 * s)
    let I := Ioo a 0
    let N := Metric.ball (0 : Space d) sigma
    let chi := fun t => zeta t ^ 2
    let v := fun z => levelPositivePart k (u z)
    let mass := fun t => ∫ x in N, v (t, x) ^ 2
    let M := ∫⁻ z in I ×ˢ N, ENNReal.ofReal (v z ^ 2)
    let Z := M + gain
    let G := (sigma - rho) ^ (-((d : ℝ) + 2))
    let d1 := ∫ t in a..0, |deriv chi t| * positivePartPotential (hlevel t)
    let Ac := Cnear * Lambda * (sigma - rho) ^ (-2 * s)
    let d2 := Ac * (∫ t in a..0, chi t * mass t)
    a < 0 → E ⊆ N →
    AEStronglyMeasurable u (volume.restrict (I ×ˢ univ)) →
    MemLp u 2 (volume.restrict (I ×ˢ N)) → MemLp v 2 (volume.restrict (I ×ˢ N)) →
    ContinuousOn hlevel (Icc a 0) →
    (∀ᵐ t ∂volume.restrict I,
      (hlevel t : Space d → ℝ) =ᵐ[volume.restrict E] (fun x => eta x * (u (t, x) - k))) →
    0 ≤ d1 ∧ 0 ≤ d2 ∧
    ENNReal.ofReal d1 ≤ ENNReal.ofReal (Ctime * G) * Z ∧
    ENNReal.ofReal d2 ≤ ENNReal.ofReal ((Cnear * Lambda) * G) * Z := by
  intro a I N chi v mass M Z G d1 Ac d2 hab hEN hu hL2 hvN hcont hshift
  have hg : 0 < sigma - rho := sub_pos.mpr hrs
  have hG0 : 0 ≤ G := Real.rpow_nonneg hg.le _
  have hchi0 : ∀ t, 0 ≤ chi t := fun t => sq_nonneg _
  have hchi1 : ∀ t, chi t ≤ 1 := by
    intro t
    have hz := hzrange t
    nlinarith only [mul_nonneg hz.1 (sub_nonneg.mpr hz.2), hz.2]
  have hvSq : Integrable (fun z => v z ^ 2) (volume.restrict (I ×ˢ N)) := hvN.integrable_sq
  have hvSqProd : Integrable (fun z : SpaceTime d => v z ^ 2)
      ((volume.restrict I).prod (volume.restrict N)) := by
    rw [← spacetime_restrict_eq_prod]
    exact hvSq
  have hmass : IntegrableOn mass I volume := hvSqProd.integral_prod_left
  have hmass0 : ∀ t, 0 ≤ mass t := fun t => integral_nonneg (fun x => sq_nonneg _)
  have hMassEq : ENNReal.ofReal (∫ t in a..0, mass t) = M :=
    nonnegative_slice_integral_ofReal_eq a 0 hab.le N (fun z => v z ^ 2) hvSq
      (Eventually.of_forall fun z => sq_nonneg _)
  have sections := regional_level_sections_of_spacetime_L2 I N u hu hL2 k hk.le
  have hlocal : ∀ᵐ t ∂volume.restrict I, MemLp (fun x => v (t, x)) 2 (volume.restrict N) :=
    sections.mono fun _ ht => ht.2.2
  have hpositive := positive_level_trace_of_shifted_sections I E eta (fun x => (hrange x).1)
    u k hlevel hshift
  have hd := positiveLevel_cutoff_timeDerivative_le_mass a 0 hab.le E N hEN eta hrange
    u k hlevel hcont hpositive hlocal hmass zeta hzeta hzrange Ctime (sigma - rho)
    hCtime.le hg hzderiv
  have hchiMass : IntegrableOn (fun t => chi t * mass t) I volume :=
    IntegrableOn.continuousOn_mul_of_subset (hzeta.continuous.pow 2).continuousOn hmass
      isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self
  have hmassI := (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).2 hmass
  have hchiMassI := (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).2 hchiMass
  have hnearMass : (∫ t in a..0, chi t * mass t) ≤ ∫ t in a..0, mass t :=
    intervalIntegral.integral_mono_on hab.le hchiMassI hmassI
      (fun t _ => mul_le_of_le_one_left (hmass0 t) (hchi1 t))
  have hgpowers := unit_positiveLevel_gap_powers_le (d := d) s hs1 rho sigma hhalf hrs hsigma
  have htimeCoeff : Ctime / (sigma - rho) ^ 2 ≤ Ctime * G := by
    calc
      _ = Ctime * (sigma - rho) ^ (-2 : ℝ) := by
        rw [Real.rpow_neg hg.le, Real.rpow_two, div_eq_mul_inv]
      _ ≤ _ := mul_le_mul_of_nonneg_left hgpowers.1 hCtime.le
  have hAc0 : 0 ≤ Ac := mul_nonneg (mul_nonneg hCnear.le hLambda) (Real.rpow_nonneg hg.le _)
  have htotalMass0 : 0 ≤ ∫ t in a..0, mass t := intervalIntegral.integral_nonneg hab.le (fun
    t _ => hmass0 t)
  have hd1 : ENNReal.ofReal d1 ≤ ENNReal.ofReal (Ctime * G) * Z := by
    calc
      _ ≤ ENNReal.ofReal ((Ctime / (sigma - rho) ^ 2) * (∫ t in a..0, mass t)) :=
        ENNReal.ofReal_le_ofReal hd.2
      _ ≤ ENNReal.ofReal ((Ctime * G) * (∫ t in a..0, mass t)) :=
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right htimeCoeff htotalMass0)
      _ = ENNReal.ofReal (Ctime * G) * M := by
        rw [ENNReal.ofReal_mul (mul_nonneg hCtime.le hG0), hMassEq]
      _ ≤ _ := mul_le_mul' le_rfl le_self_add
  have hd2 : ENNReal.ofReal d2 ≤ ENNReal.ofReal ((Cnear * Lambda) * G) * Z := by
    have hcoef : Ac ≤ (Cnear * Lambda) * G :=
      mul_le_mul_of_nonneg_left hgpowers.2.1 (mul_nonneg hCnear.le hLambda)
    calc
      _ ≤ ENNReal.ofReal (Ac * (∫ t in a..0, mass t)) :=
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hnearMass hAc0)
      _ ≤ ENNReal.ofReal (((Cnear * Lambda) * G) * (∫ t in a..0, mass t)) :=
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hcoef htotalMass0)
      _ = ENNReal.ofReal ((Cnear * Lambda) * G) * M := by
        rw [ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hCnear.le hLambda) hG0), hMassEq]
      _ ≤ _ := mul_le_mul' le_rfl le_self_add
  have hd10 : 0 ≤ d1 := intervalIntegral.integral_nonneg hab.le (fun t _ =>
    mul_nonneg (abs_nonneg _) (by unfold positivePartPotential; positivity))
  have hd20 : 0 ≤ d2 := mul_nonneg hAc0
    (intervalIntegral.integral_nonneg hab.le (fun t _ => mul_nonneg (hchi0 t) (hmass0 t)))
  exact ⟨hd10, hd20, hd1, hd2⟩

private theorem combinedRhs_far_integral {d : ℕ} {s rho sigma Lambda k : ℝ}
    (hsigma0 : 0 < sigma) (hg : 0 < sigma - rho) (hLambda : 0 ≤ Lambda) (hk : 0 ≤ k)
    (zeta : ℝ → ℝ) (hzeta : ContDiff ℝ 1 zeta) (hzrange : ∀ t, zeta t ∈ Icc (0 : ℝ) 1)
    (u : SpaceTime d → ℝ) :
    let a := -sigma ^ (2 * s)
    let I := Ioo a 0
    let N := Metric.ball (0 : Space d) sigma
    let chi := fun t => zeta t ^ 2
    let v := fun z => levelPositivePart k (u z)
    let radial : ℝ := (1 / 2 : ℝ) ^ (-2 * s)
    let Bc : ℝ := Lambda * (2 * sigma / (sigma - rho)) ^ ((d : ℝ) + 2 * s)
    let farTime : ℝ → ℝ := fun t => (∫ x in N, |v (t, x)|) *
      (radial * (tail s (1 / 2) (0 : Space d) u t).toReal)
    let gfar : SpaceTime d → ℝ := fun z => chi z.1 *
      (Bc * (|v z| * (radial * (tail s (1 / 2) (0 : Space d) u z.1).toReal)))
    let d3 : ℝ := Bc * (∫ t in a..0, chi t * farTime t)
    a < 0 → volume N < ∞ →
    AEStronglyMeasurable u (volume.restrict (I ×ˢ univ)) →
    MemLp v 2 (volume.restrict (I ×ˢ N)) →
    (∀ᵐ t ∂volume.restrict I, tail s (1 / 2) (0 : Space d) u t ≤ ENNReal.ofReal k) →
    0 ≤ d3 ∧ ENNReal.ofReal d3 = ∫⁻ z in I ×ˢ N, ENNReal.ofReal (gfar z) := by
  intro a I N chi v radial Bc farTime gfar d3 hab hNfin hu hvN hheight
  have hchi0 : ∀ t, 0 ≤ chi t := fun t => sq_nonneg _
  have hchi1 : ∀ t, chi t ≤ 1 := by
    intro t
    have hz := hzrange t
    nlinarith only [mul_nonneg hz.1 (sub_nonneg.mpr hz.2), hz.2]
  have hradial0 : 0 ≤ radial := Real.rpow_nonneg (by norm_num) _
  have hBc0 : 0 ≤ Bc := mul_nonneg hLambda (Real.rpow_nonneg (by positivity) _)
  have hfarTime0 : ∀ t, 0 ≤ farTime t := fun t =>
    mul_nonneg (integral_nonneg (fun x => abs_nonneg _))
      (mul_nonneg hradial0 ENNReal.toReal_nonneg)
  have htailLp := ordinaryTail_height_memLp s (1 / 2) (0 : Space d) a 0 u hu k hk hheight 2
  let : IsFiniteMeasure (volume.restrict N) := isFiniteMeasure_restrict.mpr hNfin.ne
  have hvNProd : MemLp v 2 ((volume.restrict I).prod (volume.restrict N)) := by
    rw [← spacetime_restrict_eq_prod]
    exact hvN
  have htailProd := htailLp.comp_fst (volume.restrict N)
  have hbaseProd : Integrable (fun z : SpaceTime d =>
      (tail s (1 / 2) (0 : Space d) u z.1).toReal * |v z|)
      ((volume.restrict I).prod (volume.restrict N)) := by
    have hp := hvNProd.norm.integrable_mul htailProd
    apply hp.congr
    filter_upwards [] with z
    change ‖v z‖ * (tail s (1 / 2) (0 : Space d) u z.1).toReal = _
    rw [Real.norm_eq_abs, mul_comm]
  have hbase : Integrable (fun z : SpaceTime d =>
      (tail s (1 / 2) (0 : Space d) u z.1).toReal * |v z|)
      (volume.restrict (I ×ˢ N)) := by
    rw [spacetime_restrict_eq_prod]
    exact hbaseProd
  have hchiMeas : AEStronglyMeasurable (fun z : SpaceTime d => chi z.1)
      (volume.restrict (I ×ˢ N)) :=
    (((hzeta.continuous.measurable.pow_const 2).comp measurable_fst).aestronglyMeasurable)
  have hchiBound : ∀ᵐ z ∂volume.restrict (I ×ˢ N), ‖chi z.1‖ ≤ 1 := by
    filter_upwards [] with z
    rw [Real.norm_eq_abs, abs_of_nonneg (hchi0 z.1)]
    exact hchi1 z.1
  have hgfar : Integrable gfar (volume.restrict (I ×ˢ N)) := by
    have hp := (hbase.const_mul (Bc * radial)).bdd_mul hchiMeas hchiBound
    apply hp.congr
    filter_upwards [] with z
    change chi z.1 * ((Bc * radial) *
      ((tail s (1 / 2) (0 : Space d) u z.1).toReal * |v z|)) = gfar z
    dsimp only [gfar]
    ring
  have hgfar0 : ∀ z, 0 ≤ gfar z := fun z =>
    mul_nonneg (hchi0 z.1) (mul_nonneg hBc0
      (mul_nonneg (abs_nonneg _) (mul_nonneg hradial0 ENNReal.toReal_nonneg)))
  have hfarSlice : (∫ t in a..0, ∫ x in N, gfar (t, x)) = d3 := by
    dsimp only [d3]
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t ht
    dsimp only [gfar, farTime]
    rw [integral_const_mul, integral_const_mul, integral_mul_const]
    ring
  have hd3Eq : ENNReal.ofReal d3 = ∫⁻ z in I ×ˢ N, ENNReal.ofReal (gfar z) :=
    (congrArg ENNReal.ofReal hfarSlice.symm).trans
      (nonnegative_slice_integral_ofReal_eq a 0 hab.le N gfar hgfar
        (Eventually.of_forall hgfar0))
  have hd30 : 0 ≤ d3 := mul_nonneg hBc0
    (intervalIntegral.integral_nonneg hab.le (fun t _ => mul_nonneg (hchi0 t) (hfarTime0 t)))
  exact ⟨hd30, hd3Eq⟩

private theorem combinedRhs_source {d : ℕ} {a κ V Cforce k epsilon : ℝ}
    {Q P L : ℝ≥0∞} {E N : Set (Space d)}
    (hab : a < 0) (hκ : 0 < κ) (hV : 1 ≤ V) (hCforce : 0 ≤ Cforce)
    (hQ : 2 < Q) (hQfin : Q < ∞) (hP : 2 < P) (hPfin : P < ∞) (hLfin : L < ∞)
    (hepsilon : 0 < epsilon) (hEN : E ⊆ N) (hN1 : volume N ≤ ENNReal.ofReal V)
    (eta : Space d → ℝ) (heta : Measurable eta) (zeta : ℝ → ℝ) (hzeta : ContDiff ℝ 1 zeta)
    (u f : SpaceTime d → ℝ) :
    let I := Ioo a 0
    let chi := fun t => zeta t ^ 2
    let v := fun z => levelPositivePart k (u z)
    let gain := ENNReal.ofReal (k ^ 2) *
      (mixedLpNorm Q P I N (fun z => if k < u z then (1 : ℝ) else 0)) ^ (2 * (1 + κ))
    let beta := Cforce * V ^ (2 * κ)
    let BE := volume E ^ (1 / P.toReal) * volume I ^ (1 / Q.toReal)
    let test := fun z => chi z.1 * (eta z.2 ^ 2 * v z)
    let gf := fun z => f z * test z
    let source := fun z => f z * (eta z.2 ^ 2 * v z)
    let d4 := ∫ t in a..0, |chi t * (∫ x in E, source (t, x))|
    volume I ≤ 1 →
    AEStronglyMeasurable u (volume.restrict (I ×ˢ univ)) →
    AEStronglyMeasurable f (volume.restrict (I ×ˢ E)) →
    (∀ e : ℝ, 0 < e →
      (∫⁻ z in I ×ˢ E, ‖gf z‖ₑ) ≤ ENNReal.ofReal e * L +
        ENNReal.ofReal (Cforce / e) * ENNReal.ofReal (k ^ 2) * BE ^ (2 * κ) *
          (mixedLpNorm Q P I E (fun z => if k < u z then (1 : ℝ) else 0)) ^ (2 * (1 + κ))) →
    ENNReal.ofReal d4 ≤ ENNReal.ofReal epsilon * L + ENNReal.ofReal (beta / epsilon) * gain := by
  intro I chi v gain beta BE test gf source d4 hI1 hu hf sourceData
  have hV0 : 0 ≤ V := zero_le_one.trans hV
  have hE1 := (measure_mono hEN).trans hN1
  have hIfin := hI1.trans_lt (show (1 : ℝ≥0∞) < ∞ from by norm_num)
  have hNfin := hN1.trans_lt ENNReal.ofReal_lt_top
  have hQ0 : Q ≠ 0 := ne_of_gt (zero_lt_two.trans hQ)
  have hP0 : P ≠ 0 := ne_of_gt (zero_lt_two.trans hP)
  have hindicator := combinedRhs_indicator_comparison Q P hQ0 hQfin.ne hP0 hPfin.ne
    I E N hEN hIfin hNfin u hu k
  have hgainPowFin :
      (mixedLpNorm Q P I N (fun z => if k < u z then (1 : ℝ) else 0)) ^ (2 * (1 + κ)) < ∞ :=
    ENNReal.rpow_lt_top_of_nonneg (by linarith only [hκ]) hindicator.2.ne
  have hgainFin : gain < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hgainPowFin
  have hBE : BE ≤ ENNReal.ofReal V := unit_mixed_volume_factor_le Q P
    (le_trans (by norm_num) hQ.le) (le_trans (by norm_num) hP.le) I E V hV hI1 hE1
  have hBEgain : BE ^ (2 * κ) ≤ ENNReal.ofReal (V ^ (2 * κ)) :=
    (ENNReal.rpow_le_rpow hBE (by linarith only [hκ])).trans_eq
      (ENNReal.ofReal_rpow_of_nonneg hV0 (by linarith only [hκ]))
  have hsourceNorm : ∀ e : ℝ, 0 < e →
      (∫⁻ z in I ×ˢ E, ‖gf z‖ₑ) ≤ ENNReal.ofReal e * L +
        ENNReal.ofReal (beta / e) * gain := by
    intro e he
    have hb := sourceData e he
    have hpow := ENNReal.rpow_le_rpow hindicator.1
      (show (0 : ℝ) ≤ 2 * (1 + κ) from by linarith only [hκ])
    have hsecond : ENNReal.ofReal (Cforce / e) * ENNReal.ofReal (k ^ 2) * BE ^ (2 * κ) *
        (mixedLpNorm Q P I E (fun z => if k < u z then (1 : ℝ) else 0)) ^ (2 * (1 + κ)) ≤
        ENNReal.ofReal (beta / e) * gain := by
      calc
        _ ≤ ENNReal.ofReal (Cforce / e) * ENNReal.ofReal (k ^ 2) *
            ENNReal.ofReal (V ^ (2 * κ)) *
              (mixedLpNorm Q P I N (fun z => if k < u z then (1 : ℝ) else 0)) ^ (2 * (1 + κ)) :=
          mul_le_mul' (mul_le_mul' le_rfl hBEgain) hpow
        _ = _ := by
          have hc : beta / e = (Cforce / e) * V ^ (2 * κ) := by dsimp [beta]; ring
          rw [hc, ENNReal.ofReal_mul (div_nonneg hCforce he.le)]
          dsimp only [gain]
          ac_rfl
    exact hb.trans (add_le_add le_rfl hsecond)
  have hgfFinite : (∫⁻ z in I ×ˢ E, ‖gf z‖ₑ) < ∞ :=
    (hsourceNorm 1 zero_lt_one).trans_lt (by finiteness)
  have hvMeas : AEStronglyMeasurable v (volume.restrict (I ×ˢ univ)) :=
    (levelPositivePart_lipschitz k).continuous.comp_aestronglyMeasurable hu
  have htestMeasGlobal : AEStronglyMeasurable test (volume.restrict (I ×ˢ univ)) :=
    (((hzeta.continuous.measurable.pow_const 2).comp measurable_fst).aestronglyMeasurable).mul
      ((((heta.pow_const 2).comp measurable_snd).aestronglyMeasurable).mul hvMeas)
  have htestMeas := htestMeasGlobal.mono_measure (Measure.restrict_mono
    (Set.prod_mono (Subset.refl I) (subset_univ E)) le_rfl)
  have hgf : Integrable gf (volume.restrict (I ×ˢ E)) :=
    ⟨hf.mul htestMeas, hasFiniteIntegral_iff_eNorm.mpr hgfFinite⟩
  have hweightedSource : Integrable (fun z => chi z.1 * source z)
      (volume.restrict (I ×ˢ E)) := by
    apply hgf.congr
    filter_upwards [] with z
    dsimp only [gf, test, source]
    ring
  have hsourceSlice := weighted_source_slice_abs_le_lintegral_norm a 0 hab.le E source chi
    hweightedSource
  have hnormEq : (∫⁻ z in I ×ˢ E, ‖chi z.1 * source z‖ₑ) =
      ∫⁻ z in I ×ˢ E, ‖gf z‖ₑ := by
    apply lintegral_congr_ae
    filter_upwards [] with z
    apply congrArg (fun y : ℝ => ‖y‖ₑ)
    dsimp only [gf, test, source]
    ring
  have hd4base : ENNReal.ofReal d4 ≤ ENNReal.ofReal epsilon * L +
      ENNReal.ofReal (beta / epsilon) * gain :=
    hsourceSlice.trans (hnormEq.trans_le (hsourceNorm epsilon hepsilon))
  exact hd4base

private theorem combinedRhs_sum {d1 d2 d3 d4 Ctime Near Ctail beta epsilon G : ℝ}
    {L Z : ℝ≥0∞}
    (hCtime : 0 ≤ Ctime) (hNear : 0 ≤ Near) (hCtail : 0 ≤ Ctail) (hbeta : 0 ≤ beta)
    (hepsilon : 0 < epsilon) (hG0 : 0 ≤ G)
    (hd10 : 0 ≤ d1) (hd20 : 0 ≤ d2) (hd30 : 0 ≤ d3) (hd40 : 0 ≤ d4)
    (hd1 : ENNReal.ofReal d1 ≤ ENNReal.ofReal (Ctime * G) * Z)
    (hd2 : ENNReal.ofReal d2 ≤ ENNReal.ofReal (Near * G) * Z)
    (hd3 : ENNReal.ofReal d3 ≤ ENNReal.ofReal (Ctail * G) * Z)
    (hd4 : ENNReal.ofReal d4 ≤ ENNReal.ofReal epsilon * L +
      ENNReal.ofReal ((beta / epsilon) * G) * Z) :
    let C := Ctime + Near + Ctail + beta + 1
    ENNReal.ofReal (d1 + d2 + d3 + d4) ≤ ENNReal.ofReal epsilon * L +
      ENNReal.ofReal (C * (1 + 1 / epsilon) * G) * Z := by
  intro C
  have hbetaeps : 0 ≤ beta / epsilon := div_nonneg hbeta hepsilon.le
  have hc1 : 0 ≤ Ctime * G := mul_nonneg hCtime hG0
  have hc2 : 0 ≤ Near * G := mul_nonneg hNear hG0
  have hc3 : 0 ≤ Ctail * G := mul_nonneg hCtail hG0
  have hc4 : 0 ≤ (beta / epsilon) * G := mul_nonneg hbetaeps hG0
  have hcoeff : ENNReal.ofReal (Ctime * G) + ENNReal.ofReal (Near * G) +
      ENNReal.ofReal (Ctail * G) + ENNReal.ofReal ((beta / epsilon) * G) ≤
      ENNReal.ofReal (C * (1 + 1 / epsilon) * G) := by
    rw [← ENNReal.ofReal_add hc1 hc2,
      ← ENNReal.ofReal_add (add_nonneg hc1 hc2) hc3,
      ← ENNReal.ofReal_add (add_nonneg (add_nonneg hc1 hc2) hc3) hc4]
    apply ENNReal.ofReal_le_ofReal
    exact combinedRhs_coefficient Ctime Near Ctail beta epsilon G
      hCtime hNear hCtail hbeta hepsilon hG0
  calc
    _ = ENNReal.ofReal d1 + ENNReal.ofReal d2 + ENNReal.ofReal d3 + ENNReal.ofReal d4 := by
      rw [ENNReal.ofReal_add (add_nonneg (add_nonneg hd10 hd20) hd30) hd40,
        ENNReal.ofReal_add (add_nonneg hd10 hd20) hd30, ENNReal.ofReal_add hd10 hd20]
    _ ≤ ENNReal.ofReal (Ctime * G) * Z + ENNReal.ofReal (Near * G) * Z +
        ENNReal.ofReal (Ctail * G) * Z +
          (ENNReal.ofReal epsilon * L + ENNReal.ofReal ((beta / epsilon) * G) * Z) :=
      add_le_add (add_le_add (add_le_add hd1 hd2) hd3) hd4
    _ = ENNReal.ofReal epsilon * L +
        (ENNReal.ofReal (Ctime * G) + ENNReal.ofReal (Near * G) +
          ENNReal.ofReal (Ctail * G) + ENNReal.ofReal ((beta / epsilon) * G)) * Z := by
      simp only [add_mul]
      ac_rfl
    _ ≤ _ := add_le_add le_rfl (mul_le_mul' hcoeff le_rfl)

/-- A uniform upper bound for the complete literal raw RHS. The constant
precedes the geometry, cutoff functions, source, solution, level, trace and
absorption parameter. The actual critical norm is derived by the forcing
energy helper; only natural energy-class finiteness is an input. -/
theorem unit_positiveLevel_raw_rhs_bound
    {d : ℕ} (s : ℝ) (hs0 : 0 < s) (hs1 : s < 1) (hds : 2 * s < (d : ℝ))
    (q r q' r' : ℝ≥0∞)
    [ENNReal.HolderConjugate q q'] [ENNReal.HolderConjugate r r']
    (hgap : 2 * s * invExponent q + (d : ℝ) * invExponent r < 2 * s)
    (Lambda Cnear Ctime : ℝ) (hLambda : 0 ≤ Lambda)
    (hCnear : 0 < Cnear) (hCtime : 0 < Ctime) :
    let κ := (2 * s - 2 * s * invExponent q - (d : ℝ) * invExponent r) / (d : ℝ)
    let Q := ENNReal.ofReal (2 * (1 + κ) / (1 - invExponent q))
    let P := ENNReal.ofReal (2 * (1 + κ) / (1 - invExponent r))
    ∃ C : ℝ, 0 < C ∧
      ∀ rho sigma : ℝ, 1 / 2 ≤ rho → rho < sigma → sigma ≤ 1 →
      let a := -sigma ^ (2 * s)
      let I := Ioo a 0
      let N := Metric.ball (0 : Space d) sigma
      ∀ (E : Set (Space d)), MeasurableSet E → E ⊆ N →
      ∀ (eta : Space d → ℝ), Measurable eta →
        (∀ x, eta x ∈ Icc (0 : ℝ) 1) → Function.support eta ⊆ N →
      ∀ (zeta : ℝ → ℝ), ContDiff ℝ 1 zeta →
        (∀ t, zeta t ∈ Icc (0 : ℝ) 1) →
        (∀ t, |deriv zeta t| ≤ Ctime / (sigma - rho) ^ 2) →
      ∀ (u f : SpaceTime d → ℝ),
        AEStronglyMeasurable u (volume.restrict (I ×ˢ univ)) →
        MemLp u 2 (volume.restrict (I ×ˢ N)) →
        AEStronglyMeasurable f (volume.restrict (I ×ˢ E)) →
      ∀ k : ℝ, 0 < k → mixedLpNorm q r I E f ≤ ENNReal.ofReal k →
        (∀ᵐ t ∂volume.restrict I, tail s (1 / 2) (0 : Space d) u t ≤ ENNReal.ofReal k) →
      ∀ hlevel : ℝ → Lp ℝ 2 (volume.restrict E), ContinuousOn hlevel (Icc a 0) →
        (∀ᵐ t ∂volume.restrict I,
          (hlevel t : Space d → ℝ) =ᵐ[volume.restrict E]
            (fun x => eta x * (u (t, x) - k))) →
        mixedLpNorm ∞ 2 I univ
          (fun z => zeta z.1 * (eta z.2 * levelPositivePart k (u z))) < ∞ →
        (∫⁻ t in I, fractionalEnergy s univ univ
          (fun x => zeta t * (eta x * levelPositivePart k (u (t, x))))) < ∞ →
      let D :=
        (∫ t in a..0, |deriv (fun t => zeta t ^ 2) t| * positivePartPotential (hlevel t)) +
        Cnear * Lambda * (sigma - rho) ^ (-2 * s) *
          (∫ t in a..0, zeta t ^ 2 * (∫ x in N, levelPositivePart k (u (t, x)) ^ 2)) +
        Lambda * (2 * sigma / (sigma - rho)) ^ ((d : ℝ) + 2 * s) *
          (∫ t in a..0, zeta t ^ 2 *
            ((∫ x in N, |levelPositivePart k (u (t, x))|) *
              ((1 / 2 : ℝ) ^ (-2 * s) * (tail s (1 / 2) (0 : Space d) u t).toReal))) +
        ∫ t in a..0, |zeta t ^ 2 * (∫ x in E, f (t, x) * (eta x ^ 2 * levelPositivePart k (u
          (t, x))))|
      ∀ epsilon : ℝ, 0 < epsilon →
        ENNReal.ofReal D ≤ ENNReal.ofReal epsilon *
          ((mixedLpNorm ∞ 2 I univ
              (fun z => zeta z.1 * (eta z.2 * levelPositivePart k (u z)))) ^ 2 +
            ∫⁻ t in I, fractionalEnergy s univ univ
              (fun x => zeta t * (eta x * levelPositivePart k (u (t, x))))) +
          ENNReal.ofReal (C * (1 + 1 / epsilon) * (sigma - rho) ^ (-((d : ℝ) + 2))) *
            ((∫⁻ z in I ×ˢ N, ENNReal.ofReal (levelPositivePart k (u z) ^ 2)) +
              ENNReal.ofReal (k ^ 2) *
                (mixedLpNorm Q P I N (fun z => if k < u z then (1 : ℝ) else 0)) ^
                  (2 * (1 + κ))) := by
  intro κ Q P
  have forcing := positiveLevel_cutoff_forcing_energy_absorb s ⟨hs0, hs1⟩ hds
  refine forcing.elim ?_
  intro Cforce hforce
  have tailData := unit_positiveLevel_far_rhs_bound s hs0 hs1 hds Lambda hLambda q r q' r' hgap
  refine tailData.elim ?_
  intro Ctail htail
  let V : ℝ := max 1 ((volume : Measure (Space d)) (Metric.ball (0 : Space d) 1)).toReal
  have hV : 1 ≤ V := le_max_left _ _
  have hV0 : 0 ≤ V := zero_le_one.trans hV
  let beta : ℝ := Cforce * V ^ (2 * κ)
  have hbeta : 0 ≤ beta := mul_nonneg hforce.1.le (Real.rpow_nonneg hV0 _)
  let C : ℝ := Ctime + Cnear * Lambda + Ctail + beta + 1
  have hC : 0 < C := by
    have hn := mul_nonneg hCnear.le hLambda
    dsimp [C]
    linarith only [hCtime, hn, htail.1, hbeta]
  refine ⟨C, hC, ?_⟩
  intro rho sigma hhalf hrs hsigma a I N E hE hEN eta heta hrange _hsupport
    zeta hzeta hzrange hzderiv u f hu hL2 hf k hk hfheight hheight hlevel hcont hshift hwA
      hwE D epsilon hepsilon
  have hg : 0 < sigma - rho := sub_pos.mpr hrs
  have hg1 : sigma - rho ≤ 1 := by linarith only [hhalf, hsigma]
  have hsigma0 : 0 < sigma := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2)
    (hhalf.trans hrs.le)
  have htimePow : sigma ^ (2 * s) ≤ 1 := by
    simpa only [Real.one_rpow] using
      Real.rpow_le_rpow hsigma0.le hsigma (by positivity : 0 ≤ 2 * s)
  have hab : a < 0 := by
    have hp : 0 < sigma ^ (2 * s) := Real.rpow_pos_of_pos hsigma0 _
    dsimp [a]
    linarith only [hp]
  have hI1 : volume I ≤ 1 := by
    rw [Real.volume_Ioo]
    simpa only [a, zero_sub, neg_neg, ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal htimePow
  have hN1 : volume N ≤ ENNReal.ofReal V := by
    calc
      _ ≤ volume (Metric.ball (0 : Space d) 1) := measure_mono (Metric.ball_subset_ball hsigma)
      _ = ENNReal.ofReal ((volume (Metric.ball (0 : Space d) 1)).toReal) :=
        (ENNReal.ofReal_toReal measure_ball_lt_top.ne).symm
      _ ≤ ENNReal.ofReal V := ENNReal.ofReal_le_ofReal (le_max_right _ _)
  have hIfin : volume I < ∞ := hI1.trans_lt (by norm_num)
  have hNfin : volume N < ∞ := hN1.trans_lt ENNReal.ofReal_lt_top
  have hE1 : volume E ≤ ENNReal.ofReal V := (measure_mono hEN).trans hN1
  have hEfin : volume E < ∞ := hE1.trans_lt ENNReal.ofReal_lt_top
  let chi : ℝ → ℝ := fun t => zeta t ^ 2
  let v : SpaceTime d → ℝ := fun z => levelPositivePart k (u z)
  let mass : ℝ → ℝ := fun t => ∫ x in N, v (t, x) ^ 2
  let M : ℝ≥0∞ := ∫⁻ z in I ×ˢ N, ENNReal.ofReal (v z ^ 2)
  let gain : ℝ≥0∞ := ENNReal.ofReal (k ^ 2) *
    (mixedLpNorm Q P I N (fun z => if k < u z then (1 : ℝ) else 0)) ^ (2 * (1 + κ))
  let Z := M + gain
  let L : ℝ≥0∞ := (mixedLpNorm ∞ 2 I univ
    (fun z => zeta z.1 * (eta z.2 * v z))) ^ 2 +
      ∫⁻ t in I, fractionalEnergy s univ univ (fun x => zeta t * (eta x * v (t, x)))
  let G : ℝ := (sigma - rho) ^ (-((d : ℝ) + 2))
  have hG0 : 0 ≤ G := Real.rpow_nonneg hg.le _
  have hG1 : 1 ≤ G := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hg hg1 (neg_nonpos.mpr (by
    positivity))
  have hvMeas : AEStronglyMeasurable v (volume.restrict (I ×ˢ univ)) :=
    (levelPositivePart_lipschitz k).continuous.comp_aestronglyMeasurable hu
  have hvN : MemLp v 2 (volume.restrict (I ×ˢ N)) := by
    apply MemLp.of_le_mul (c := 1) hL2
      (hvMeas.mono_measure (Measure.restrict_mono (Set.prod_mono (Subset.refl I) (subset_univ
        N)) le_rfl))
    filter_upwards [] with z
    simpa only [Real.norm_eq_abs, one_mul] using levelPositivePart_abs_le_abs k (u z) hk.le
  let d1 := ∫ t in a..0, |deriv chi t| * positivePartPotential (hlevel t)
  let Ac := Cnear * Lambda * (sigma - rho) ^ (-2 * s)
  let d2 := Ac * (∫ t in a..0, chi t * mass t)
  obtain ⟨hd10, hd20, hd1, hd2⟩ := combinedRhs_time_near hs1 hhalf hrs hsigma
    hCtime hCnear hLambda hk E eta hrange zeta hzeta hzrange hzderiv u hlevel gain
    hab hEN hu hL2 hvN hcont hshift
  let radial : ℝ := (1 / 2 : ℝ) ^ (-2 * s)
  let Bc : ℝ := Lambda * (2 * sigma / (sigma - rho)) ^ ((d : ℝ) + 2 * s)
  let farTime : ℝ → ℝ := fun t => (∫ x in N, |v (t, x)|) *
    (radial * (tail s (1 / 2) (0 : Space d) u t).toReal)
  let gfar : SpaceTime d → ℝ := fun z => chi z.1 *
    (Bc * (|v z| * (radial * (tail s (1 / 2) (0 : Space d) u z.1).toReal)))
  let d3 : ℝ := Bc * (∫ t in a..0, chi t * farTime t)
  obtain ⟨hd30, hd3Eq⟩ :=
    combinedRhs_far_integral hsigma0 hg hLambda hk.le zeta hzeta hzrange u
      hab hNfin hu hvN hheight
  have hUN := hu.mono_measure (Measure.restrict_mono
    (Set.prod_mono (Subset.refl I) (subset_univ N)) le_rfl)
  have hd3 : ENNReal.ofReal d3 ≤ ENNReal.ofReal (Ctail * G) * Z := by
    rw [hd3Eq]
    exact htail.2 rho sigma hhalf hrs hsigma u k hk.le hUN hheight zeta hzrange
  have factory := strict_mixed_iteration_holder_exponents
    (d : ℝ) s hs0 hds q r q' r' hgap
  rcases factory with ⟨hκ, _hq'fin, _hr'fin, hQ, hQfin, hP, hPfin,
    _hU, _hUfin, _hV, _hVfin, _hPcap, _hcritical, _htrQ, _htrP⟩
  have hLfin : L < ∞ := by
    dsimp only [L]
    finiteness
  have sourceData := hforce.2 q r q' r' hgap I E hIfin hEfin eta heta hrange
    zeta hzeta.continuous.measurable hzrange u f hu hf k hk hfheight hwA hwE
  let source : SpaceTime d → ℝ := fun z => f z * (eta z.2 ^ 2 * v z)
  let d4 : ℝ := ∫ t in a..0, |chi t * (∫ x in E, source (t, x))|
  have hd4base := combinedRhs_source hab hκ hV hforce.1.le hQ hQfin hP hPfin hLfin
    hepsilon hEN hN1 eta heta zeta hzeta u f hI1 hu hf sourceData.2
  have hbetaeps : 0 ≤ beta / epsilon := div_nonneg hbeta hepsilon.le
  have hd4 : ENNReal.ofReal d4 ≤ ENNReal.ofReal epsilon * L +
      ENNReal.ofReal ((beta / epsilon) * G) * Z := by
    apply hd4base.trans
    apply add_le_add le_rfl
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal
      (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hG1 hbetaeps)) le_add_self
  have hd40 : 0 ≤ d4 := intervalIntegral.integral_nonneg hab.le (fun t _ => abs_nonneg _)
  exact combinedRhs_sum hCtime.le (mul_nonneg hCnear.le hLambda) htail.1.le
    hbeta hepsilon hG0 hd10 hd20 hd30 hd40 hd1 hd2 hd3 hd4

end MathLeanDirichletHeatKernelBounds.Internal.Interior
