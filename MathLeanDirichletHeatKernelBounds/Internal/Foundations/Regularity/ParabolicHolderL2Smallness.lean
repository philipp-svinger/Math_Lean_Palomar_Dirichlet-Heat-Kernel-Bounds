/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.CylinderAverages
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.RealLpMoments
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! A quantitative replacement for the uniform-smallness conclusion in the
Hölder/compactness passage: fixed interior buffers and a pointwise parabolic
Hölder modulus turn a sufficiently small actual spacetime L² norm into a
pointwise bound. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open MeasureTheory Set Metric
open scoped ENNReal

private theorem holderSmallness_radius {s beta H tau TAU rho RHO epsilon : ℝ}
    (hs : 0 < s) (hbeta : 0 < beta) (hH : 0 ≤ H)
    (htauTAU : tau < TAU) (hrhoRHO : rho < RHO) (hepsilon : 0 < epsilon) :
    ∃ r : ℝ, 0 < r ∧ r < RHO - rho ∧ r ^ (2 * s) < TAU - tau ∧
      2 * H * r ^ beta ≤ epsilon / 2 := by
  have htimeGap : 0 < TAU - tau := by linarith
  have hspaceGap : 0 < RHO - rho := by linarith
  let timeRoot : ℝ := (TAU - tau) ^ (1 / (2 * s))
  let holderBase : ℝ := epsilon / (4 * (H + 1))
  let holderRoot : ℝ := holderBase ^ (1 / beta)
  let r : ℝ := min ((RHO - rho) / 2)
    (min (timeRoot / 2) (holderRoot / 2))
  have htimeRoot : 0 < timeRoot := by
    dsimp [timeRoot]
    exact Real.rpow_pos_of_pos htimeGap _
  have hholderBase : 0 < holderBase := by
    dsimp [holderBase]
    positivity
  have hholderRoot : 0 < holderRoot := by
    dsimp [holderRoot]
    exact Real.rpow_pos_of_pos hholderBase _
  have hr : 0 < r := by
    dsimp [r]
    positivity
  have hrspace : r < RHO - rho := by
    have hmin : r ≤ (RHO - rho) / 2 := by
      dsimp [r]
      exact min_le_left _ _
    linarith
  have hrtimeRoot : r < timeRoot := by
    have hmin₁ : r ≤ min (timeRoot / 2) (holderRoot / 2) := by
      dsimp [r]
      exact min_le_right _ _
    have hmin₂ : min (timeRoot / 2) (holderRoot / 2) ≤ timeRoot / 2 :=
      min_le_left _ _
    have hhalf : timeRoot / 2 < timeRoot := by linarith
    exact lt_of_le_of_lt (hmin₁.trans hmin₂) hhalf
  have hrholderRoot : r < holderRoot := by
    have hmin₁ : r ≤ min (timeRoot / 2) (holderRoot / 2) := by
      dsimp [r]
      exact min_le_right _ _
    have hmin₂ : min (timeRoot / 2) (holderRoot / 2) ≤ holderRoot / 2 :=
      min_le_right _ _
    have hhalf : holderRoot / 2 < holderRoot := by linarith
    exact lt_of_le_of_lt (hmin₁.trans hmin₂) hhalf
  have htwoS : 0 < 2 * s := by positivity
  have htimeRootPower : timeRoot ^ (2 * s) = TAU - tau := by
    dsimp [timeRoot]
    calc
      ((TAU - tau) ^ (1 / (2 * s))) ^ (2 * s) =
          (TAU - tau) ^ ((1 / (2 * s)) * (2 * s)) := by
            rw [← Real.rpow_mul htimeGap.le]
      _ = TAU - tau := by
        rw [one_div, inv_mul_cancel₀ (ne_of_gt htwoS), Real.rpow_one]
  have hrtime : r ^ (2 * s) < TAU - tau := by
    calc
      r ^ (2 * s) < timeRoot ^ (2 * s) :=
        Real.rpow_lt_rpow hr.le hrtimeRoot htwoS
      _ = TAU - tau := htimeRootPower
  have hbetaRootPower : holderRoot ^ beta = holderBase := by
    dsimp [holderRoot]
    calc
      (holderBase ^ (1 / beta)) ^ beta =
          holderBase ^ ((1 / beta) * beta) := by
            rw [← Real.rpow_mul hholderBase.le]
      _ = holderBase := by
        rw [one_div, inv_mul_cancel₀ hbeta.ne', Real.rpow_one]
  have hrholder : 2 * H * r ^ beta ≤ epsilon / 2 := by
    have hrpow : r ^ beta < holderRoot ^ beta :=
      Real.rpow_lt_rpow hr.le hrholderRoot hbeta
    rw [hbetaRootPower] at hrpow
    have hscaled : 2 * H * r ^ beta ≤
        2 * H * (epsilon / (4 * (H + 1))) :=
      mul_le_mul_of_nonneg_left hrpow.le (mul_nonneg (by norm_num) hH)
    have hcap : 2 * H * (epsilon / (4 * (H + 1))) ≤ epsilon / 2 := by
      have hden : 4 * (H + 1) ≠ 0 := by positivity
      field_simp [hden]
      nlinarith [hH, hepsilon]
    exact hscaled.trans hcap
  exact ⟨r, hr, hrspace, hrtime, hrholder⟩

private theorem holderSmallness_threshold {d : ℕ} (hd : 0 < d) {s r epsilon : ℝ}
    (hr : 0 < r) (hepsilon : 0 < epsilon) :
    ∃ delta : ℝ, 0 < delta ∧
      delta ^ 2 < epsilon ^ 2 / 4 *
        (r ^ (d + 2 * s) * (volume : Measure (Space d)).real (ball (0 : Space d) 1)) := by
  let delta : ℝ := epsilon * Real.sqrt
    ((r ^ (d + 2 * s)) *
      (volume : Measure (Space d)).real (ball (0 : Space d) 1)) / 4
  have hballReal :
      0 < (volume : Measure (Space d)).real (ball (0 : Space d) 1) :=
    unit_ball_volume_real_pos hd
  have hvolumeCoefficient :
      0 < r ^ (d + 2 * s) *
        (volume : Measure (Space d)).real (ball (0 : Space d) 1) :=
    mul_pos (Real.rpow_pos_of_pos hr _) hballReal
  have hdelta : 0 < delta := by
    dsimp [delta]
    positivity
  have hdeltaSq :
      delta ^ 2 < epsilon ^ 2 / 4 *
        (r ^ (d + 2 * s) *
          (volume : Measure (Space d)).real (ball (0 : Space d) 1)) := by
    have hprod : 0 < epsilon ^ 2 *
        (r ^ (d + 2 * s) *
          (volume : Measure (Space d)).real (ball (0 : Space d) 1)) :=
      mul_pos (sq_pos_of_pos hepsilon) hvolumeCoefficient
    have hrootSq :
        Real.sqrt (r ^ (d + 2 * s) *
          (volume : Measure (Space d)).real (ball (0 : Space d) 1)) ^ 2 =
          r ^ (d + 2 * s) *
            (volume : Measure (Space d)).real (ball (0 : Space d) 1) :=
      Real.sq_sqrt hvolumeCoefficient.le
    dsimp [delta]
    rw [div_pow, mul_pow, hrootSq]
    norm_num
    nlinarith [hprod]
  exact ⟨delta, hdelta, hdeltaSq⟩

private theorem holderSmallness_centered_subset {d : ℕ} {s t r tau TAU rho RHO : ℝ}
    (x : Space d) (ht : t ∈ Ioc (-tau) 0) (hx : x ∈ ball (0 : Space d) rho)
    (hrspace : r < RHO - rho) (hrtime : r ^ (2 * s) < TAU - tau) :
    centeredCylinder s (univ : Set (Space d)) t x r ⊆
      Ioc (-TAU) 0 ×ˢ ball (0 : Space d) RHO := by
  intro q hq
  change q.1 ∈ Ioo (t - r ^ (2 * s)) t ∧
    q.2 ∈ (Set.univ ∩ Metric.ball x r) at hq
  rcases hq with ⟨⟨hqleft, hqright⟩, ⟨_, hqball⟩⟩
  have hqnorm : ‖q.2 - x‖ < r := by
    calc
      ‖q.2 - x‖ = dist q.2 x := (dist_eq_norm _ _).symm
      _ < r := hqball
  have hqOuter : q.2 ∈ Metric.ball (0 : Space d) RHO := by
    rw [Metric.mem_ball]
    have htri : ‖q.2‖ ≤ ‖q.2 - x‖ + ‖x‖ := by
      calc
        ‖q.2‖ = ‖(q.2 - x) + x‖ := by
          congr 1
          abel
        _ ≤ ‖q.2 - x‖ + ‖x‖ := norm_add_le _ _
    have hrx : ‖x‖ < rho := by
      rw [Metric.mem_ball] at hx
      simpa using hx
    have hqnorm0 : ‖q.2‖ < RHO := by
      nlinarith [htri, hqnorm, hrx, hrspace]
    simpa [dist_zero_right] using hqnorm0
  have hqtimeLower : -TAU < q.1 := by
    have hcenterLower : -tau < t := ht.1
    have hbuffer : -TAU < t - r ^ (2 * s) := by
      linarith
    exact lt_trans hbuffer hqleft
  refine ⟨⟨hqtimeLower, le_of_lt (lt_of_lt_of_le hqright ht.2)⟩, hqOuter⟩

private theorem holderSmallness_local_deviation {d : ℕ} {s beta H r epsilon : ℝ}
    (hs : 0 < s) (hbeta : 0 < beta) (hH : 0 ≤ H) (hr : 0 < r)
    (hrholder : 2 * H * r ^ beta ≤ epsilon / 2)
    {A : Set (SpaceTime d)} (z₀ : {z : SpaceTime d // z ∈ A})
    (v : {z : SpaceTime d // z ∈ A} → ℝ)
    (hholder : ∀ z w : {z : SpaceTime d // z ∈ A},
      |v z - v w| ≤ H * (‖z.val.2 - w.val.2‖ ^ beta +
        |z.val.1 - w.val.1| ^ (beta / (2 * s)))) :
    let C := centeredCylinder s (univ : Set (Space d)) z₀.val.1 z₀.val.2 r
    ∀ (hCA : C ⊆ A) (q : SpaceTime d) (hq : q ∈ C),
      |v z₀ - v ⟨q, hCA hq⟩| ≤ epsilon / 2 := by
  intro C hCA
  let t := z₀.val.1
  let x := z₀.val.2
  have htwoS : 0 < 2 * s := by positivity
  intro q hq
  have hAq := hCA hq
  let q₀ : {z : SpaceTime d // z ∈ A} := ⟨q, hAq⟩
  change q.1 ∈ Ioo (t - r ^ (2 * s)) t ∧
    q.2 ∈ (Set.univ ∩ Metric.ball x r) at hq
  rcases hq with ⟨⟨hqleft, hqright⟩, ⟨_, hqball⟩⟩
  have hspaceDist : ‖x - q.2‖ < r := by
    have hqball' : ‖q.2 - x‖ < r := by
      calc
        ‖q.2 - x‖ = dist q.2 x := (dist_eq_norm _ _).symm
        _ < r := hqball
    simpa [norm_sub_rev] using hqball'
  have htimeDist : |t - q.1| < r ^ (2 * s) := by
    rw [abs_of_pos (sub_pos.mpr hqright)]
    linarith
  have hspacePower : ‖x - q.2‖ ^ beta < r ^ beta :=
    Real.rpow_lt_rpow (norm_nonneg _) hspaceDist hbeta
  have htimeExponent : 0 < beta / (2 * s) := div_pos hbeta htwoS
  have htimePower₀ :
      |t - q.1| ^ (beta / (2 * s)) <
        (r ^ (2 * s)) ^ (beta / (2 * s)) :=
    Real.rpow_lt_rpow (abs_nonneg _) htimeDist htimeExponent
  have htimePower :
      |t - q.1| ^ (beta / (2 * s)) < r ^ beta := by
    calc
      _ < (r ^ (2 * s)) ^ (beta / (2 * s)) := htimePower₀
      _ = r ^ ((2 * s) * (beta / (2 * s))) := by
        exact (Real.rpow_mul hr.le (2 * s) (beta / (2 * s))).symm
      _ = r ^ beta := by
        congr 1
        field_simp [ne_of_gt htwoS]
  have hpair := hholder z₀ q₀
  have hpair' :
      |v z₀ - v q₀| ≤
        H * (‖x - q.2‖ ^ beta +
          |t - q.1| ^ (beta / (2 * s))) := by
    simpa [q₀, t, x] using hpair
  have hdeviation' : |v z₀ - v q₀| ≤ epsilon / 2 := by
    calc
      |v z₀ - v q₀| ≤
          H * (‖x - q.2‖ ^ beta +
            |t - q.1| ^ (beta / (2 * s))) := hpair'
      _ ≤ H * r ^ beta + H * r ^ beta := by
        rw [mul_add]
        exact add_le_add
          (mul_le_mul_of_nonneg_left hspacePower.le hH)
          (mul_le_mul_of_nonneg_left htimePower.le hH)
      _ = 2 * H * r ^ beta := by ring
      _ ≤ epsilon / 2 := hrholder
  simpa [q₀] using hdeviation'

/-- Uniform smallness on a buffered closed-top cylinder follows quantitatively
from a pointwise parabolic Hölder modulus and the actual L² norm on the outer
subtype. The radius and the resulting norm threshold are fixed before the
function is chosen. -/
theorem parabolic_holder_l2_smallness
    {d : ℕ} (hd : 0 < d)
    (s beta H tau TAU rho RHO epsilon : ℝ)
    (hs : 0 < s) (hbeta : 0 < beta) (hH : 0 ≤ H)
    (_htau : 0 < tau) (_hTAU : 0 < TAU) (htauTAU : tau < TAU)
    (_hrho : 0 < rho) (_hRHO : 0 < RHO) (hrhoRHO : rho < RHO)
    (hepsilon : 0 < epsilon) :
    ∃ delta : ℝ, 0 < delta ∧
      ∀ (v : {z : SpaceTime d //
          z ∈ Ioc (-TAU) 0 ×ˢ Metric.ball (0 : Space d) RHO} → ℝ),
        Continuous v →
        (∀ z w : {z : SpaceTime d //
            z ∈ Ioc (-TAU) 0 ×ˢ Metric.ball (0 : Space d) RHO},
          |v z - v w| ≤ H *
            (‖z.val.2 - w.val.2‖ ^ beta +
              |z.val.1 - w.val.1| ^ (beta / (2 * s)))) →
        eLpNorm v (ENNReal.ofReal 2)
            ((volume : Measure (SpaceTime d)).comap
              (Subtype.val : {z : SpaceTime d //
                z ∈ Ioc (-TAU) 0 ×ˢ Metric.ball (0 : Space d) RHO} →
                SpaceTime d)) ≤ ENNReal.ofReal delta →
        ∀ (z : {z : SpaceTime d //
            z ∈ Ioc (-TAU) 0 ×ˢ Metric.ball (0 : Space d) RHO}),
          z.val ∈ Ioc (-tau) 0 ×ˢ Metric.ball (0 : Space d) rho →
          |v z| ≤ epsilon := by
  classical
  let A : Set (SpaceTime d) :=
    Ioc (-TAU) 0 ×ˢ Metric.ball (0 : Space d) RHO
  let μ : Measure {z : SpaceTime d // z ∈ A} :=
    (volume : Measure (SpaceTime d)).comap
      (Subtype.val : {z : SpaceTime d // z ∈ A} → SpaceTime d)
  have hAmeas : MeasurableSet A := by
    dsimp [A]
    exact measurableSet_Ioc.prod Metric.isOpen_ball.measurableSet
  obtain ⟨r, hr, hrspace, hrtime, hrholder⟩ :=
    holderSmallness_radius hs hbeta hH htauTAU hrhoRHO hepsilon
  obtain ⟨delta, hdelta, hdeltaSq⟩ := holderSmallness_threshold hd (s := s) hr hepsilon
  have hunitBall := ball_volume_pos_finite (0 : Space d) (by norm_num : (0 : ℝ) < 1)
  refine ⟨delta, hdelta, ?_⟩
  intro v hv hholder hnorm z hz
  rcases hz with ⟨ht, hx⟩
  let t : ℝ := z.val.1
  let x : Space d := z.val.2
  let z₀ : {z : SpaceTime d // z ∈ A} := z
  let C : Set (SpaceTime d) :=
    centeredCylinder s (Set.univ : Set (Space d)) t x r
  have hCmeas : MeasurableSet C := by
    dsimp [C, centeredCylinder, backwardInterval]
    exact measurableSet_Ioo.prod
      (MeasurableSet.univ.inter Metric.isOpen_ball.measurableSet)
  have hCA : C ⊆ A := holderSmallness_centered_subset x ht hx hrspace hrtime
  have hunitFin :
      (volume : Measure (Space d)) (ball (0 : Space d) 1) < ∞ := hunitBall.2
  have hvolumeC :
      (volume : Measure (SpaceTime d)) C =
        ENNReal.ofReal (r ^ (d + 2 * s) *
          (volume : Measure (Space d)).real (ball (0 : Space d) 1)) := by
    rw [centeredCylinder_volume hd t x r s hr]
    rw [← ENNReal.ofReal_toReal hunitFin.ne]
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _)]
    simp [Measure.real_def]
  let g : SpaceTime d → ℝ≥0∞ := fun q =>
    if hq : q ∈ A then ENNReal.ofReal (|v ⟨q, hq⟩| ^ (2 : ℝ)) else 0
  have hsubtypeIntegral :
      (∫⁻ z : {z : SpaceTime d // z ∈ A},
        ENNReal.ofReal (|v z| ^ (2 : ℝ)) ∂μ) =
      ∫⁻ q in A, g q ∂(volume : Measure (SpaceTime d)) := by
    calc
      _ = ∫⁻ z : {z : SpaceTime d // z ∈ A}, g z.val ∂μ := by
        apply lintegral_congr_ae
        filter_upwards [] with z
        simp [g]
      _ = _ := lintegral_subtype_comap hAmeas g
  have hmomentIdentity :
      eLpNorm v (ENNReal.ofReal 2) μ ^ (2 : ℝ) =
        ∫⁻ z : {z : SpaceTime d // z ∈ A},
          ENNReal.ofReal (|v z| ^ (2 : ℝ)) ∂μ := by
    simpa using eLpNorm_real_rpow_eq_lintegral μ 2
      (by norm_num) v hv.aestronglyMeasurable
  have hmomentUpper :
      (∫⁻ z : {z : SpaceTime d // z ∈ A},
        ENNReal.ofReal (|v z| ^ (2 : ℝ)) ∂μ) ≤
        ENNReal.ofReal (delta ^ (2 : ℝ)) := by
    calc
      _ = eLpNorm v (ENNReal.ofReal 2) μ ^ (2 : ℝ) := hmomentIdentity.symm
      _ ≤ (ENNReal.ofReal delta) ^ (2 : ℝ) :=
        ENNReal.rpow_le_rpow hnorm (by norm_num)
      _ = ENNReal.ofReal (delta ^ (2 : ℝ)) :=
        ENNReal.ofReal_rpow_of_nonneg hdelta.le (by norm_num)
  by_contra hnot
  have hvlarge : epsilon < |v z₀| := by
    exact lt_of_not_ge hnot
  have hdeviation :=
    holderSmallness_local_deviation hs hbeta hH hr hrholder z₀ v hholder hCA
  have hpointwise :
      ∀ q ∈ C,
        ENNReal.ofReal ((epsilon / 2) ^ (2 : ℝ)) ≤ g q := by
    intro q hq
    have hAq := hCA hq
    let q₀ : {z : SpaceTime d // z ∈ A} := ⟨q, hAq⟩
    have hdiff := hdeviation q hq
    have htriangle :
        |v z₀| ≤ |v z₀ - v q₀| + |v q₀| := by
      calc
        |v z₀| = |(v z₀ - v q₀) + v q₀| := by
            congr 1
            ring
        _ ≤ |v z₀ - v q₀| + |v q₀| := abs_add_le _ _
    have hqlarge : epsilon / 2 < |v q₀| := by
      dsimp [q₀] at htriangle hdiff ⊢
      linarith
    have hrealpow :
        (epsilon / 2) ^ (2 : ℝ) ≤ |v q₀| ^ (2 : ℝ) := by
      exact Real.rpow_le_rpow (by positivity) hqlarge.le (by norm_num)
    have henn :
        ENNReal.ofReal ((epsilon / 2) ^ (2 : ℝ)) ≤
          ENNReal.ofReal (|v q₀| ^ (2 : ℝ)) :=
      ENNReal.ofReal_le_ofReal hrealpow
    simpa [g, q₀, hAq] using henn
  have hlocalIntegral :
      ENNReal.ofReal ((epsilon / 2) ^ (2 : ℝ)) *
          (volume : Measure (SpaceTime d)) C ≤
        ∫⁻ q in C, g q ∂(volume : Measure (SpaceTime d)) := by
    rw [← setLIntegral_const]
    apply setLIntegral_mono' hCmeas
    exact hpointwise
  have hlocalTotal :
      ENNReal.ofReal ((epsilon / 2) ^ (2 : ℝ)) *
          (volume : Measure (SpaceTime d)) C ≤
        ∫⁻ z : {z : SpaceTime d // z ∈ A},
          ENNReal.ofReal (|v z| ^ (2 : ℝ)) ∂μ := by
    calc
      _ ≤ ∫⁻ q in C, g q ∂(volume : Measure (SpaceTime d)) := hlocalIntegral
      _ ≤ ∫⁻ q in A, g q ∂(volume : Measure (SpaceTime d)) :=
        lintegral_mono_set hCA
      _ = _ := hsubtypeIntegral.symm
  have hconstant :
      ENNReal.ofReal ((epsilon / 2) ^ (2 : ℝ)) *
          (volume : Measure (SpaceTime d)) C =
        ENNReal.ofReal
          (((epsilon / 2) ^ (2 : ℝ)) *
            (r ^ (d + 2 * s) *
              (volume : Measure (Space d)).real (ball (0 : Space d) 1))) := by
    rw [hvolumeC]
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _)]
  have hdeltaMoment :
      delta ^ (2 : ℝ) < (epsilon / 2) ^ (2 : ℝ) *
        (r ^ (d + 2 * s) *
          (volume : Measure (Space d)).real (ball (0 : Space d) 1)) := by
    have hdeltaSq' :
        delta ^ 2 < (epsilon / 2) ^ 2 *
          (r ^ (d + 2 * s) *
            (volume : Measure (Space d)).real (ball (0 : Space d) 1)) := by
      calc
        _ < epsilon ^ 2 / 4 *
            (r ^ (d + 2 * s) *
              (volume : Measure (Space d)).real (ball (0 : Space d) 1)) := hdeltaSq
        _ = _ := by ring
    simpa only [Real.rpow_two] using hdeltaSq'
  have hcontradiction :
      ENNReal.ofReal
          (((epsilon / 2) ^ (2 : ℝ)) *
            (r ^ (d + 2 * s) *
              (volume : Measure (Space d)).real (ball (0 : Space d) 1))) ≤
        ENNReal.ofReal (delta ^ (2 : ℝ)) := by
    calc
      _ = ENNReal.ofReal ((epsilon / 2) ^ (2 : ℝ)) *
            (volume : Measure (SpaceTime d)) C := hconstant.symm
      _ ≤ ∫⁻ z : {z : SpaceTime d // z ∈ A},
            ENNReal.ofReal (|v z| ^ (2 : ℝ)) ∂μ := hlocalTotal
      _ ≤ ENNReal.ofReal (delta ^ (2 : ℝ)) := hmomentUpper
  exact (not_le_of_gt ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg
    (Real.rpow_nonneg hdelta.le _)).mpr hdeltaMoment)) hcontradiction

end MathLeanDirichletHeatKernelBounds.Internal
