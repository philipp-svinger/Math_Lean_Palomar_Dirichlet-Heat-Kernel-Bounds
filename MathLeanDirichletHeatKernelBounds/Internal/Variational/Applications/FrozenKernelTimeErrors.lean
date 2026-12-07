/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications.FrozenKernelNearEnergy
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications.FrozenKernelMeanError
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications.FrozenKernelTailError
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications.FrozenKernelExteriorError
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.Tails
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.EnergyCutoff
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications.FrozenKernelTimePairing
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.EnergyTailScaling
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.WeakSolutionTransport
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.ConstantLift

/-! Time integration of the four actual spatial frozen-kernel error estimates.
The real `L²` norm of the centered modified tail is an explicit datum for this
finite-branch estimate. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications

open MeasureTheory Set Metric
open scoped ENNReal
open MathLeanDirichletHeatKernelBounds.Internal
open MathLeanDirichletHeatKernelBounds.Internal.Variational

variable {d : ℕ}

private theorem frozenKernel_weightedTailNorm_lt_top_of_bound
    (hd : 0 < d) {s : ℝ} (hs : 0 < s) {U : ℝ} (hU : 0 ≤ U)
    {v : Space d → ℝ}
    (hv : ∀ᵐ x ∂(volume : Measure (Space d)), |v x| ≤ U) :
    weightedTailNorm s v < ∞ := by
  have hcompare : weightedTailNorm s v ≤
      weightedTailNorm s (fun _ : Space d => U * (1 : ℝ)) := by
    unfold weightedTailNorm
    apply lintegral_mono_ae
    filter_upwards [hv] with x hx
    have hden : 0 < (1 + ‖x‖) ^ ((d : ℝ) + 2 * s) :=
      Real.rpow_pos_of_pos (by positivity) _
    apply ENNReal.ofReal_le_ofReal
    have hx' : |v x| ≤ |U * (1 : ℝ)| := by
      simpa only [mul_one, abs_of_nonneg hU] using hx
    exact div_le_div_of_nonneg_right hx' hden.le
  have hOne : weightedTailNorm s (fun _ : Space d => (1 : ℝ)) < ∞ :=
    weightedTailNorm_one_lt_top hd hs
  have hcompare' : weightedTailNorm s v ≤
      ENNReal.ofReal U * weightedTailNorm s (fun _ : Space d => (1 : ℝ)) := by
    calc
      _ ≤ weightedTailNorm s (fun _ => U * (1 : ℝ)) := hcompare
      _ = ENNReal.ofReal U * weightedTailNorm s (fun _ => (1 : ℝ)) := by
        rw [weightedTailNorm_smul, abs_of_nonneg hU]
  exact lt_of_le_of_lt hcompare'
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hOne)

private def frozenTimeKernelGap (K : Kernel d) (t₀ : ℝ) (x₀ : Space d)
    (z : ℝ × (Space d × Space d)) : ℝ :=
  (frozenKernel K t₀ x₀ z.1 z.2.1 z.2.2).toReal - (K z.1 z.2.1 z.2.2).toReal

private theorem frozenTimeKernelGap_measurable {s lower upper : ℝ} {K : Kernel d}
    (hK : IsEllipticKernel s lower upper K) (t₀ : ℝ) (x₀ : Space d) :
    Measurable (frozenTimeKernelGap K t₀ x₀) :=
  (ENNReal.measurable_toReal.comp (frozenKernel_measurable hK t₀ x₀)).sub
    (ENNReal.measurable_toReal.comp hK.1)

private def frozenTimeNearDensity (K : Kernel d) (t₀ : ℝ) (x₀ : Space d)
    (u w : SpaceTime d → ℝ) (z : ℝ × (Space d × Space d)) : ℝ :=
  |u (z.1, z.2.1) - u (z.1, z.2.2)| *
    |w (z.1, z.2.1) - w (z.1, z.2.2)| * |frozenTimeKernelGap K t₀ x₀ z|

private def frozenTimeExteriorDensity (K : Kernel d) (t₀ : ℝ) (x₀ : Space d)
    (u w : SpaceTime d → ℝ) (z : ℝ × (Space d × Space d)) : ℝ :=
  |u (z.1, z.2.1) - u (z.1, z.2.2)| * |w (z.1, z.2.1)| * |frozenTimeKernelGap K t₀ x₀ z|

private def frozenTimeMeanDensity (K : Kernel d) (t₀ : ℝ) (x₀ : Space d)
    (u w : SpaceTime d → ℝ) (m : ℝ → ℝ) (z : ℝ × (Space d × Space d)) : ℝ :=
  |u (z.1, z.2.1) - m z.1| * |w (z.1, z.2.1)| * |frozenTimeKernelGap K t₀ x₀ z|

private def frozenTimeTailDensity (K : Kernel d) (t₀ : ℝ) (x₀ : Space d)
    (u w : SpaceTime d → ℝ) (m : ℝ → ℝ) (z : ℝ × (Space d × Space d)) : ℝ :=
  |u (z.1, z.2.2) - m z.1| * |w (z.1, z.2.1)| * |frozenTimeKernelGap K t₀ x₀ z|

private theorem frozenTime_section_aemeasurable (I : Set ℝ) {u : SpaceTime d → ℝ}
    (hu : AEStronglyMeasurable u (volume.restrict (I ×ˢ univ))) :
    ∀ᵐ t ∂volume.restrict I, AEMeasurable (fun x => u (t, x)) volume := by
  have hUsec : ∀ᵐ t ∂volume.restrict I,
      (fun x => u (t, x)) =ᵐ[volume] (fun x => hu.mk u (t, x)) := by
    simpa only [Measure.restrict_univ, Filter.EventuallyEq] using
      ae_slices_of_ae_spacetime_restrict hu.ae_eq_mk
  filter_upwards [hUsec] with t ht
  exact ((hu.measurable_mk.comp
    (measurable_const.prodMk measurable_id)).aemeasurable).congr ht.symm

private theorem frozenTime_average_aestronglyMeasurable (I : Set ℝ) (B : Set (Space d))
    {u : SpaceTime d → ℝ} (hu : AEStronglyMeasurable u (volume.restrict (I ×ˢ univ))) :
    AEStronglyMeasurable (fun t => ⨍ y in B, u (t, y) ∂volume) (volume.restrict I) := by
  let V := hu.mk u
  let m : ℝ → ℝ := fun t => ⨍ y in B, u (t, y) ∂volume
  let mV : ℝ → ℝ := fun t => ⨍ y in B, V (t, y) ∂volume
  have hV_meas : Measurable V := hu.measurable_mk
  have hUsec : ∀ᵐ t ∂volume.restrict I,
      (fun x => u (t, x)) =ᵐ[volume] (fun x => V (t, x)) := by
    simpa only [Measure.restrict_univ, Filter.EventuallyEq] using
      ae_slices_of_ae_spacetime_restrict hu.ae_eq_mk
  have hmV : Measurable mV := by
    have hJ : Measurable (fun t : ℝ =>
        ∫ y, V (t, y) ∂(volume : Measure (Space d)).restrict B) := by
      have hjoint : StronglyMeasurable (fun z : ℝ × Space d => V z) :=
        hV_meas.stronglyMeasurable
      exact hjoint.integral_prod_right'.measurable
    have haverage : mV = fun t =>
        (((volume : Measure (Space d)).restrict B).real Set.univ)⁻¹ *
          ∫ y, V (t, y) ∂(volume : Measure (Space d)).restrict B := by
      funext t
      dsimp [mV]
      rw [average_eq, smul_eq_mul]
    rw [haverage]
    exact measurable_const.mul hJ
  have hmean : m =ᵐ[volume.restrict I] mV := by
    filter_upwards [hUsec] with t ht
    dsimp [m, mV]
    rw [average_eq, average_eq, smul_eq_mul, smul_eq_mul]
    congr 1
    apply integral_congr_ae
    exact ht.filter_mono (ae_mono Measure.restrict_le_self)
  exact hmV.aestronglyMeasurable.congr hmean.symm

private theorem frozenTime_interval_real {s R t₀ : ℝ} (hR : 0 < R) :
    (volume.restrict (Ioo (t₀ - R ^ (2 * s)) t₀)).real univ = R ^ (2 * s) := by
  rw [measureReal_restrict_apply_univ,
    Real.volume_real_Ioo_of_le (sub_le_self _ (Real.rpow_nonneg hR.le _))]
  ring

private theorem frozenTime_near_integral
    {s alpha lower upper : ℝ} (hs : 0 < s) (halpha : 0 ≤ alpha)
    (hlower : 0 < lower) (hupper : lower ≤ upper) {K : Kernel d}
    (hK : IsEllipticKernel s lower upper K)
    (hHolder : IsHolderKernelOn s alpha upper (cylinder s univ 1) K)
    (t₀ : ℝ) (x₀ : Space d) {R epsilon : ℝ} (hR : 0 < R) (hRsmall : R ≤ 1 / 8)
    (ht₀ : t₀ ∈ Ioo (-1 : ℝ) 0) (hx₀ : x₀ ∈ ball (0 : Space d) (1 / 2))
    (hepsilon : 0 < epsilon) (u w : SpaceTime d → ℝ) :
    let I := Ioo (t₀ - R ^ (2 * s)) t₀
    let B2 := ball x₀ (2 * R)
    let μt := volume.restrict I
    let μ1 := (volume : Measure (Space d × Space d)).restrict (B2 ×ˢ B2)
    let F1 := frozenTimeNearDensity K t₀ x₀ u w
    AEStronglyMeasurable u (volume.restrict (I ×ˢ univ)) →
    AEStronglyMeasurable w (volume.restrict (I ×ˢ univ)) →
    (∀ᵐ t ∂μt, MemLocalEnergy s B2 B2 (fun x => u (t, x))) →
    (∫⁻ t in I, fractionalEnergy s B2 B2 (fun x => u (t, x))) < ∞ →
    (∀ᵐ t ∂μt, MemHs s (fun x => w (t, x))) →
    (∫⁻ t in I, fractionalEnergy s univ univ (fun x => w (t, x))) < ∞ →
    Integrable F1 (μt.prod μ1) ∧
      (∫ z, F1 z ∂μt.prod μ1) ≤ epsilon / 4 *
        (∫⁻ t in I, fractionalEnergy s univ univ (fun x => w (t, x))).toReal +
        ((2 ^ alpha + 1) ^ 2 * upper ^ 2 / epsilon) * R ^ (2 * alpha) *
          (∫⁻ t in I, fractionalEnergy s B2 B2 (fun x => u (t, x))).toReal := by
  intro I B2 μt μ1 F1 hu hw huLocal huEnergy hwHs hwEnergy
  let Cnear : ℝ := (2 ^ alpha + 1) ^ 2
  have hLambda : 0 ≤ upper := hlower.le.trans hupper
  obtain ⟨hUx, hUy⟩ := frozenKernel_timePair_coordinates I (B2 ×ˢ B2) hu
  obtain ⟨hWx, hWy⟩ := frozenKernel_timePair_coordinates I (B2 ×ˢ B2) hw
  have hFmeas : AEStronglyMeasurable F1 (μt.prod μ1) :=
    ((continuous_abs.comp_aestronglyMeasurable (hUx.sub hUy)).mul
      (continuous_abs.comp_aestronglyMeasurable (hWx.sub hWy))).mul
      (continuous_abs.comp_aestronglyMeasurable
        (frozenTimeKernelGap_measurable hK t₀ x₀).aestronglyMeasurable)
  let Eu (t : ℝ) := (fractionalEnergy s B2 B2 (fun x => u (t, x))).toReal
  let Ew (t : ℝ) := (fractionalEnergy s univ univ (fun x => w (t, x))).toReal
  let g1 (t : ℝ) := ∫ z, F1 (t, z) ∂μ1
  let A1 (t : ℝ) := epsilon / 4 * Ew t + (Cnear * upper ^ 2 / epsilon) * R ^ (2 * alpha) * Eu t
  obtain ⟨hEuInt, hEuTotal⟩ := frozenKernel_fractionalEnergy_time_integrable s I B2 B2 u hu huEnergy
  obtain ⟨hEwInt, hEwTotal⟩ :=
    frozenKernel_fractionalEnergy_time_integrable s I univ univ w hw hwEnergy
  have hAInt : Integrable A1 μt := (hEwInt.const_mul _).add (hEuInt.const_mul _)
  have hSlice1 : ∀ᵐ t ∂μt, Integrable (fun z => F1 (t, z)) μ1 ∧
      g1 t ≤ A1 t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, huLocal, hwHs] with t ht hlocal hwhs
    have hNear := frozenKernel_nearDifference_young_integral
      hs halpha hLambda hK hHolder t₀ t x₀ R (epsilon / 4)
      hR hRsmall ht₀ hx₀ ht (by linarith) (fun x => u (t, x))
      (fun x => w (t, x)) hlocal hwhs
    have hlocalSet : energyInteraction B2 B2 = B2 ×ˢ B2 := by
      ext z
      constructor
      · exact fun hz => hz.1
      · intro hz
        exact ⟨hz, fun hc => hc.1 hz.1⟩
    have hGlocal : MemLp (gagliardoDifference s (fun x => u (t, x))) 2 μ1 := by
      simpa only [μ1, hlocalSet] using
        (memLp_gagliardo_localInteraction s B2 B2 hlocal.1 hlocal.2.2)
    have hGlocalSq : Integrable
        (fun z : Space d × Space d =>
          (gagliardoDifference s (fun x => u (t, x)) z) ^ 2) μ1 := by
      exact (memLp_two_iff_integrable_sq hGlocal.aestronglyMeasurable).mp hGlocal
    have hGglobal : MemLp (gagliardoDifference s (fun x => w (t, x))) 2
        (volume : Measure (Space d × Space d)) :=
      ((memHs_iff_memLp_gagliardo s (fun x => w (t, x))).1 hwhs).2
    have hGglobalSq : Integrable
        (fun z : Space d × Space d =>
          (gagliardoDifference s (fun x => w (t, x)) z) ^ 2)
        (volume : Measure (Space d × Space d)) := by
      exact (memLp_two_iff_integrable_sq hGglobal.aestronglyMeasurable).mp hGglobal
    have hEuSlice : Eu t = ∫ z in B2 ×ˢ B2,
        (gagliardoDifference s (fun x => u (t, x)) z) ^ 2 := by
      exact fractionalEnergy_ball_toReal_eq_integral_gagliardo_sq s x₀ (2 * R)
        (fun x => u (t, x)) hGlocalSq
    have hEwSlice : Ew t = ∫ z : Space d × Space d,
        (gagliardoDifference s (fun x => w (t, x)) z) ^ 2 := by
      exact fractionalEnergy_toReal_eq_integral_gagliardo_sq s
        (fun x => w (t, x)) hGglobalSq
    have hNearBound : g1 t ≤ A1 t := by
      have h := hNear.2
      rw [← hEwSlice, ← hEuSlice] at h
      have hcoef :
          (upper * (2 ^ alpha + 1)) ^ 2 / (4 * (epsilon / 4)) =
            Cnear * upper ^ 2 / epsilon := by
        dsimp [Cnear]
        field_simp [ne_of_gt hepsilon]
      rw [hcoef] at h
      simpa only [g1, F1, frozenTimeNearDensity, frozenTimeKernelGap,
        μ1, B2, Cnear, A1, Eu, Ew, abs_mul] using h
    refine ⟨?_, hNearBound⟩
    simpa only [F1, frozenTimeNearDensity, frozenTimeKernelGap, μ1, B2, abs_mul] using hNear.1
  obtain ⟨hInt, hTime⟩ := frozenKernel_integrable_prod_of_section_bound F1 hFmeas
    (fun _ => by dsimp [F1, frozenTimeNearDensity]; positivity) (c := 1) le_rfl
    hAInt (hSlice1.mono fun _ ht => ⟨ht.1, by simpa only [one_mul] using ht.2⟩)
  refine ⟨hInt, ?_⟩
  rw [one_mul] at hTime
  refine hTime.trans_eq ?_
  dsimp only [A1]
  rw [integral_add (hEwInt.const_mul _) (hEuInt.const_mul _),
    integral_const_mul, integral_const_mul, hEwTotal, hEuTotal]

private theorem frozenTime_mean_integral_exists
    (hd : 0 < d) {s alpha : ℝ} (hs : 0 < s) (hsone : s < 1) (halpha : 0 ≤ alpha)
    (halpha2s : alpha < 2 * s) :
    ∃ Cmean : ℝ, 0 < Cmean ∧
    ∀ {lambda Lambda : ℝ} {K : Kernel d}
    (_hlambda : 0 < lambda) (_hlambdaLambda : lambda ≤ Lambda)
    (_hK : IsEllipticKernel s lambda Lambda K)
    (_hHolder : IsHolderKernelOn s alpha Lambda (cylinder s univ 1) K)
    (t₀ : ℝ) (x₀ : Space d) {R epsilon : ℝ} (_hR : 0 < R) (_hRsmall : R ≤ 1 / 8)
    (_ht₀ : t₀ ∈ Ioo (-1 : ℝ) 0) (_hx₀ : x₀ ∈ ball (0 : Space d) (1 / 2))
    (_hepsilon : 0 < epsilon) (u w : SpaceTime d → ℝ),
    let I := Ioo (t₀ - R ^ (2 * s)) t₀
    let B := ball x₀ R
    let B2 := ball x₀ (2 * R)
    let Y := ball (0 : Space d) 1 \ B2
    let μt := volume.restrict I
    let μ := (volume : Measure (Space d × Space d)).restrict (B ×ˢ Y)
    let Fw := frozenTimeMeanDensity K t₀ x₀ u w (fun t => ⨍ y in B, u (t, y) ∂volume)
    AEStronglyMeasurable u (volume.restrict (I ×ˢ univ)) →
    AEStronglyMeasurable w (volume.restrict (I ×ˢ univ)) →
    (∀ᵐ t ∂μt, MemLocalEnergy s B2 B2 (fun x => u (t, x))) →
    (∫⁻ t in I, fractionalEnergy s B2 B2 (fun x => u (t, x))) < ∞ →
    (∀ᵐ t ∂μt, MemHs s (fun x => w (t, x))) →
    (∀ᵐ t ∂μt, (fun x => w (t, x)) =ᵐ[volume.restrict Bᶜ] 0) →
    (∫⁻ t in I, fractionalEnergy s univ univ (fun x => w (t, x))) < ∞ →
    Integrable Fw (μt.prod μ) ∧
      2 * (∫ z, Fw z ∂μt.prod μ) ≤ epsilon / 4 *
        (∫⁻ t in I, fractionalEnergy s univ univ (fun x => w (t, x))).toReal +
        (4 * Cmean * Lambda ^ 2 / epsilon) * R ^ (2 * alpha) *
          (∫⁻ t in I, fractionalEnergy s B2 B2 (fun x => u (t, x))).toReal := by
  obtain ⟨Cmean, hC, hMean⟩ := frozenKernel_meanError_young_integral hd hs hsone halpha halpha2s
  refine ⟨Cmean, hC, ?_⟩
  intro lambda Lambda K hlambda hlambdaLambda hK hHolder t₀ x₀ R epsilon hR hRsmall
    ht₀ hx₀ hepsilon u w I B B2 Y μt μ Fw hu hw huLocal huEnergy hwHs hwzero hwEnergy
  obtain ⟨hUx, hUy⟩ := frozenKernel_timePair_coordinates I (B ×ˢ Y) hu
  have hWx := (frozenKernel_timePair_coordinates I (B ×ˢ Y) hw).1
  have hm : AEStronglyMeasurable
      (fun z : ℝ × (Space d × Space d) => ⨍ y in B, u (z.1, y) ∂volume) (μt.prod μ) :=
    (frozenTime_average_aestronglyMeasurable I B hu).comp_quasiMeasurePreserving
      Measure.quasiMeasurePreserving_fst
  have hFmeas : AEStronglyMeasurable Fw (μt.prod μ) :=
    ((continuous_abs.comp_aestronglyMeasurable (hUx.sub hm)).mul
      (continuous_abs.comp_aestronglyMeasurable hWx)).mul
      (continuous_abs.comp_aestronglyMeasurable
        (frozenTimeKernelGap_measurable hK t₀ x₀).aestronglyMeasurable)
  let Ew (t : ℝ) := (fractionalEnergy s univ univ (fun x => w (t, x))).toReal
  obtain ⟨hEwInt, hEwTotal⟩ :=
    frozenKernel_fractionalEnergy_time_integrable s I univ univ w hw hwEnergy
  let g2 (t : ℝ) := ∫ z, Fw (t, z) ∂μ
  let Eu (t : ℝ) := (fractionalEnergy s B2 B2 (fun x => u (t, x))).toReal
  obtain ⟨hEuInt, hEuTotal⟩ := frozenKernel_fractionalEnergy_time_integrable s I B2 B2 u hu huEnergy
  let A2 : ℝ → ℝ := fun t => epsilon / 4 * Ew t +
    (4 * Cmean * Lambda ^ 2 / epsilon) * R ^ (2 * alpha) * Eu t
  have hAInt : Integrable A2 μt := (hEwInt.const_mul _).add (hEuInt.const_mul _)
  have hSlice2 : ∀ᵐ t ∂μt, Integrable (fun z => Fw (t, z)) μ ∧
      2 * g2 t ≤ A2 t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, huLocal, hwHs, hwzero]
      with t ht hlocal hwhs hzero
    have hMeanAt := hMean lambda Lambda K hlambda hlambdaLambda hK hHolder
      t₀ t x₀ R (epsilon / 4) ht₀ hx₀ hR hRsmall ht (by linarith)
      (fun x => u (t, x)) (fun x => w (t, x)) hlocal hwhs hzero
    rcases hMeanAt with ⟨hMeanIntegrable, hMeanBound⟩
    have hcoef : Cmean * Lambda ^ 2 / (epsilon / 4) =
        4 * Cmean * Lambda ^ 2 / epsilon := by
      field_simp [ne_of_gt hepsilon]
    have hbound' : 2 * g2 t ≤ A2 t := by
      rw [hcoef] at hMeanBound
      simpa only [g2, Fw, frozenTimeMeanDensity, frozenTimeKernelGap,
        μ, B, Y, A2, Eu, Ew, abs_mul] using hMeanBound
    refine ⟨?_, hbound'⟩
    simpa only [Fw, frozenTimeMeanDensity, frozenTimeKernelGap, μ, B, Y] using hMeanIntegrable
  obtain ⟨hInt, hTime⟩ := frozenKernel_integrable_prod_of_section_bound Fw hFmeas
    (fun _ => by dsimp [Fw, frozenTimeMeanDensity]; positivity) (by norm_num : (1 : ℝ) ≤ 2)
    hAInt hSlice2
  refine ⟨hInt, hTime.trans_eq ?_⟩
  dsimp only [A2]
  rw [integral_add (hEwInt.const_mul _) (hEuInt.const_mul _),
    integral_const_mul, integral_const_mul, hEwTotal, hEuTotal]

private theorem frozenTime_tail_integral_exists
    (hd : 0 < d) {s alpha : ℝ} (hs : 0 < s) (halpha : 0 ≤ alpha) :
    ∃ Ctail : ℝ, 0 < Ctail ∧
    ∀ {lambda Lambda : ℝ} {K : Kernel d}
    (_hlambda : 0 < lambda) (_hlambdaLambda : lambda ≤ Lambda)
    (_hK : IsEllipticKernel s lambda Lambda K)
    (_hHolder : IsHolderKernelOn s alpha Lambda (cylinder s univ 1) K)
    (t₀ : ℝ) (x₀ : Space d) {R epsilon : ℝ} (_hR : 0 < R) (_hRsmall : R ≤ 1 / 8)
    (_ht₀ : t₀ ∈ Ioo (-1 : ℝ) 0) (_hx₀ : x₀ ∈ ball (0 : Space d) (1 / 2))
    {U : ℝ} (_hU : 0 ≤ U) (_hepsilon : 0 < epsilon) (u w : SpaceTime d → ℝ),
    let I := Ioo (t₀ - R ^ (2 * s)) t₀
    let B := ball x₀ R
    let B2 := ball x₀ (2 * R)
    let Y := ball (0 : Space d) 1 \ B2
    let T (t : ℝ) := (modifiedTail s alpha (ball (0 : Space d) 1) R x₀
      (fun z => u z - ⨍ y in B, u (t, y) ∂volume) t).toReal
    let μt := volume.restrict I
    let μ := (volume : Measure (Space d × Space d)).restrict (B ×ˢ Y)
    let Fw := frozenTimeTailDensity K t₀ x₀ u w (fun t => ⨍ y in B, u (t, y) ∂volume)
    AEStronglyMeasurable u (volume.restrict (I ×ˢ univ)) →
    AEStronglyMeasurable w (volume.restrict (I ×ˢ univ)) →
    (∀ᵐ z ∂volume.restrict (I ×ˢ univ), |u z| ≤ U) →
    MemLp T 2 μt →
    (∀ᵐ t ∂μt, MemHs s (fun x => w (t, x))) →
    (∀ᵐ t ∂μt, (fun x => w (t, x)) =ᵐ[volume.restrict Bᶜ] 0) →
    (∫⁻ t in I, fractionalEnergy s univ univ (fun x => w (t, x))) < ∞ →
    Integrable Fw (μt.prod μ) ∧
      2 * (∫ z, Fw z ∂μt.prod μ) ≤ epsilon / 4 *
        (∫⁻ t in I, fractionalEnergy s univ univ (fun x => w (t, x))).toReal +
        (4 * Ctail * Lambda ^ 2 / epsilon) * R ^ ((d : ℝ) - 2 * s + 2 * alpha) *
          (∫ t in I, T t ^ 2) := by
  obtain ⟨Ctail, hC, hTail⟩ := frozenKernel_tailError_young_integral hd hs halpha
  refine ⟨Ctail, hC, ?_⟩
  intro lambda Lambda K hlambda hlambdaLambda hK hHolder t₀ x₀ R epsilon hR hRsmall
    ht₀ hx₀ U hU hepsilon u w I B B2 Y T μt μ Fw hu hw hUbound hTailL2 hwHs hwzero hwEnergy
  obtain ⟨hUx, hUy⟩ := frozenKernel_timePair_coordinates I (B ×ˢ Y) hu
  have hWx := (frozenKernel_timePair_coordinates I (B ×ˢ Y) hw).1
  have hm : AEStronglyMeasurable
      (fun z : ℝ × (Space d × Space d) => ⨍ y in B, u (z.1, y) ∂volume) (μt.prod μ) :=
    (frozenTime_average_aestronglyMeasurable I B hu).comp_quasiMeasurePreserving
      Measure.quasiMeasurePreserving_fst
  have hFmeas : AEStronglyMeasurable Fw (μt.prod μ) :=
    ((continuous_abs.comp_aestronglyMeasurable (hUy.sub hm)).mul
      (continuous_abs.comp_aestronglyMeasurable hWx)).mul
      (continuous_abs.comp_aestronglyMeasurable
        (frozenTimeKernelGap_measurable hK t₀ x₀).aestronglyMeasurable)
  let Ew (t : ℝ) := (fractionalEnergy s univ univ (fun x => w (t, x))).toReal
  obtain ⟨hEwInt, hEwTotal⟩ :=
    frozenKernel_fractionalEnergy_time_integrable s I univ univ w hw hwEnergy
  let g3 (t : ℝ) := ∫ z, Fw (t, z) ∂μ
  have humeasAE := frozenTime_section_aemeasurable I hu
  have hUboundSec : ∀ᵐ t ∂μt, ∀ᵐ x ∂(volume : Measure (Space d)), |u (t, x)| ≤ U := by
    simpa only [Measure.restrict_univ] using ae_slices_of_ae_spacetime_restrict hUbound
  have htailAE : ∀ᵐ t ∂μt, weightedTailNorm s (fun x => u (t, x)) < ∞ :=
    hUboundSec.mono fun _ ht => frozenKernel_weightedTailNorm_lt_top_of_bound hd hs hU ht
  have hTsq : Integrable (fun t => T t ^ 2) μt := by
    simpa only [Real.norm_eq_abs, sq_abs] using hTailL2.integrable_sq
  let A3 : ℝ → ℝ := fun t => epsilon / 4 * Ew t +
    (4 * Ctail * Lambda ^ 2 / epsilon) *
      R ^ (2 * alpha) * R ^ ((d : ℝ) - 2 * s) * T t ^ 2
  have hAInt : Integrable A3 μt := (hEwInt.const_mul _).add (hTsq.const_mul _)
  have hSlice3 : ∀ᵐ t ∂μt, Integrable (fun z => Fw (t, z)) μ ∧
      2 * g3 t ≤ A3 t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, humeasAE, htailAE, hwHs, hwzero]
      with t ht humeas htail hwhs hzero
    have hTailAt := hTail lambda Lambda K hlambda hlambdaLambda hK hHolder
      t₀ t x₀ R (epsilon / 4) ht₀ hx₀ hR hRsmall ht (by linarith)
      u (fun x => w (t, x)) humeas htail hwhs hzero
    rcases hTailAt with ⟨hTailIntegrable, hTailBound⟩
    have hcoef : Ctail * Lambda ^ 2 / (epsilon / 4) =
        4 * Ctail * Lambda ^ 2 / epsilon := by
      field_simp [ne_of_gt hepsilon]
    have hbound' : 2 * g3 t ≤ A3 t := by
      rw [hcoef] at hTailBound
      simpa only [g3, Fw, frozenTimeTailDensity, frozenTimeKernelGap,
        μ, B, Y, A3, Ew, T, abs_mul] using hTailBound
    refine ⟨?_, hbound'⟩
    simpa only [Fw, frozenTimeTailDensity, frozenTimeKernelGap, μ, B, Y] using hTailIntegrable
  obtain ⟨hInt, hTime⟩ := frozenKernel_integrable_prod_of_section_bound Fw hFmeas
    (fun _ => by dsimp [Fw, frozenTimeTailDensity]; positivity) (by norm_num : (1 : ℝ) ≤ 2)
    hAInt hSlice3
  refine ⟨hInt, hTime.trans_eq ?_⟩
  dsimp only [A3]
  rw [integral_add (hEwInt.const_mul _) (hTsq.const_mul _),
    integral_const_mul, integral_const_mul, hEwTotal]
  have hpowTail : R ^ (2 * alpha) * R ^ ((d : ℝ) - 2 * s) =
      R ^ ((d : ℝ) - 2 * s + 2 * alpha) := by
    rw [← Real.rpow_add hR]
    congr 1
    ring
  rw [← hpowTail]
  ring

private theorem frozenTime_exterior_integral_exists
    (hd : 0 < d) {s : ℝ} (hs : 0 < s) :
    ∃ Cexterior : ℝ, 0 < Cexterior ∧
    ∀ {lambda Lambda : ℝ} {K : Kernel d}
    (_hlambda : 0 < lambda) (_hlambdaLambda : lambda ≤ Lambda)
    (_hK : IsEllipticKernel s lambda Lambda K)
        (t₀ : ℝ) (x₀ : Space d) {R epsilon : ℝ} (_hR : 0 < R) (_hRsmall : R ≤ 1 / 8)
    (_hx₀ : x₀ ∈ ball (0 : Space d) (1 / 2))
    {U : ℝ} (_hU : 0 ≤ U) (_hepsilon : 0 < epsilon) (u w : SpaceTime d → ℝ),
    let I := Ioo (t₀ - R ^ (2 * s)) t₀
    let B := ball x₀ R
    let Y := (ball (0 : Space d) 1)ᶜ
    let μt := volume.restrict I
    let μ := (volume : Measure (Space d × Space d)).restrict (B ×ˢ Y)
    let Fw := frozenTimeExteriorDensity K t₀ x₀ u w
    AEStronglyMeasurable u (volume.restrict (I ×ˢ univ)) →
    AEStronglyMeasurable w (volume.restrict (I ×ˢ univ)) →
    (∀ᵐ z ∂volume.restrict (I ×ˢ univ), |u z| ≤ U) →
    (∀ᵐ t ∂μt, MemHs s (fun x => w (t, x))) →
    (∀ᵐ t ∂μt, (fun x => w (t, x)) =ᵐ[volume.restrict Bᶜ] 0) →
    (∫⁻ t in I, fractionalEnergy s univ univ (fun x => w (t, x))) < ∞ →
    Integrable Fw (μt.prod μ) ∧
      2 * (∫ z, Fw z ∂μt.prod μ) ≤ epsilon / 4 *
        (∫⁻ t in I, fractionalEnergy s univ univ (fun x => w (t, x))).toReal +
        (4 * Cexterior * Lambda ^ 2 / epsilon) * R ^ ((d : ℝ) + 4 * s) * U ^ 2 := by
  obtain ⟨Cexterior, hC, hExterior⟩ := frozenKernel_exteriorError_young_integral hd hs
  refine ⟨Cexterior, hC, ?_⟩
  intro lambda Lambda K hlambda hlambdaLambda hK t₀ x₀ R epsilon hR hRsmall
    hx₀ U hU hepsilon u w I B Y μt μ Fw hu hw hUbound hwHs hwzero hwEnergy
  obtain ⟨hUx, hUy⟩ := frozenKernel_timePair_coordinates I (B ×ˢ Y) hu
  have hWx := (frozenKernel_timePair_coordinates I (B ×ˢ Y) hw).1
  have hFmeas : AEStronglyMeasurable Fw (μt.prod μ) :=
    ((continuous_abs.comp_aestronglyMeasurable (hUx.sub hUy)).mul
      (continuous_abs.comp_aestronglyMeasurable hWx)).mul
      (continuous_abs.comp_aestronglyMeasurable
        (frozenTimeKernelGap_measurable hK t₀ x₀).aestronglyMeasurable)
  let Ew (t : ℝ) := (fractionalEnergy s univ univ (fun x => w (t, x))).toReal
  obtain ⟨hEwInt, hEwTotal⟩ :=
    frozenKernel_fractionalEnergy_time_integrable s I univ univ w hw hwEnergy
  let g4 (t : ℝ) := ∫ z, Fw (t, z) ∂μ
  have humeasAE := frozenTime_section_aemeasurable I hu
  have hUboundSec : ∀ᵐ t ∂μt, ∀ᵐ x ∂(volume : Measure (Space d)), |u (t, x)| ≤ U := by
    simpa only [Measure.restrict_univ] using ae_slices_of_ae_spacetime_restrict hUbound
  let : IsFiniteMeasure μt := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let A4 : ℝ → ℝ := fun t => epsilon / 4 * Ew t +
    (4 * Cexterior * Lambda ^ 2 / epsilon) *
      R ^ ((d : ℝ) + 2 * s) * U ^ 2
  have hAInt : Integrable A4 μt := (hEwInt.const_mul _).add (integrable_const _)
  have hSlice4 : ∀ᵐ t ∂μt, Integrable (fun z => Fw (t, z)) μ ∧
      2 * g4 t ≤ A4 t := by
    filter_upwards [humeasAE, hUboundSec, hwHs, hwzero] with t humeas hbound hwhs hzero
    have hExteriorAt := hExterior lambda Lambda K hlambda hlambdaLambda hK
      t₀ t x₀ R U (epsilon / 4) hx₀ hR hRsmall hU (by linarith)
      u (fun x => w (t, x)) humeas hbound hwhs hzero
    rcases hExteriorAt with ⟨hExteriorIntegrable, hExteriorBound⟩
    have hcoef : Cexterior * Lambda ^ 2 / (epsilon / 4) =
        4 * Cexterior * Lambda ^ 2 / epsilon := by
      field_simp [ne_of_gt hepsilon]
    have hbound' : 2 * g4 t ≤ A4 t := by
      rw [hcoef] at hExteriorBound
      simpa only [g4, Fw, frozenTimeExteriorDensity, frozenTimeKernelGap,
        μ, B, Y, A4, abs_mul] using hExteriorBound
    refine ⟨?_, hbound'⟩
    simpa only [Fw, frozenTimeExteriorDensity, frozenTimeKernelGap, μ, B, Y] using
      hExteriorIntegrable
  obtain ⟨hInt, hTime⟩ := frozenKernel_integrable_prod_of_section_bound Fw hFmeas
    (fun _ => by dsimp [Fw, frozenTimeExteriorDensity]; positivity) (by norm_num : (1 : ℝ) ≤ 2)
    hAInt hSlice4
  refine ⟨hInt, hTime.trans_eq ?_⟩
  dsimp only [A4]
  rw [integral_add (hEwInt.const_mul _) (integrable_const _),
    integral_const_mul, hEwTotal, integral_const, smul_eq_mul]
  have hlength : μt.real univ = R ^ (2 * s) := frozenTime_interval_real hR
  have hRadial : R ^ ((d : ℝ) + 2 * s) * R ^ (2 * s) =
      R ^ ((d : ℝ) + 4 * s) := by
    rw [← Real.rpow_add hR]
    congr 1
    ring
  rw [hlength, ← hRadial]
  ring

private theorem frozenTime_four_budget
    {a₁ a₂ a₃ a₄ epsilon E P Q S Cnear Cmean Ctail Cexterior M : ℝ}
    (hn : 0 ≤ Cnear) (hm : 0 ≤ Cmean) (ht : 0 ≤ Ctail) (he : 0 ≤ Cexterior)
    (hM : 0 ≤ M) (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hS : 0 ≤ S)
    (h₁ : a₁ ≤ epsilon / 4 * E + Cnear * M * P)
    (h₂ : a₂ ≤ epsilon / 4 * E + (4 * Cmean) * M * P)
    (h₃ : a₃ ≤ epsilon / 4 * E + (4 * Ctail) * M * Q)
    (h₄ : a₄ ≤ epsilon / 4 * E + (4 * Cexterior) * M * S) :
    a₁ + a₂ + a₃ + a₄ ≤ epsilon * E +
      (Cnear + 4 * Cmean + 4 * Ctail + 4 * Cexterior) * M * (P + Q + S) := by
  let C := Cnear + 4 * Cmean + 4 * Ctail + 4 * Cexterior
  have hnear : Cnear + 4 * Cmean ≤ C := by dsimp [C]; linarith
  have htail : 4 * Ctail ≤ C := by dsimp [C]; linarith
  have hext : 4 * Cexterior ≤ C := by dsimp [C]; linarith
  have hP' := mul_le_mul_of_nonneg_right hnear (mul_nonneg hM hP)
  have hQ' := mul_le_mul_of_nonneg_right htail (mul_nonneg hM hQ)
  have hS' := mul_le_mul_of_nonneg_right hext (mul_nonneg hM hS)
  change a₁ + a₂ + a₃ + a₄ ≤ epsilon * E + C * M * (P + Q + S)
  nlinarith only [h₁, h₂, h₃, h₄, hP', hQ', hS']

/-- The four literal frozen-kernel error integrands are jointly time/pair
integrable and satisfy the time-integrated free-`ε` estimate. The constant is
chosen using only dimension, fractional order, and Hölder exponent. -/
theorem frozenKernel_fourErrors_time_integrable_young
    (hd : 0 < d) {s alpha : ℝ}
    (hs : 0 < s) (hsone : s < 1)
    (halpha : 0 ≤ alpha) (halpha2s : alpha < 2 * s) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (lambda Lambda : ℝ) (K : Kernel d),
        0 < lambda → lambda ≤ Lambda →
        IsEllipticKernel s lambda Lambda K →
        IsHolderKernelOn s alpha Lambda (cylinder s univ 1) K →
        ∀ (t₀ : ℝ) (x₀ : Space d) (R U epsilon : ℝ),
          t₀ ∈ Ioo (-1 : ℝ) 0 →
          x₀ ∈ ball (0 : Space d) (1 / 2) →
          0 < R → R ≤ 1 / 8 → 0 ≤ U → 0 < epsilon →
          ∀ (u w : SpaceTime d → ℝ),
            AEStronglyMeasurable u
              ((volume : Measure (SpaceTime d)).restrict
                (Ioo (t₀ - R ^ (2 * s)) t₀ ×ˢ (Set.univ : Set (Space d)))) →
            AEStronglyMeasurable w
              ((volume : Measure (SpaceTime d)).restrict
                (Ioo (t₀ - R ^ (2 * s)) t₀ ×ˢ (Set.univ : Set (Space d)))) →
            (∀ᵐ t ∂(volume : Measure ℝ).restrict
                (Ioo (t₀ - R ^ (2 * s)) t₀),
              MemLocalEnergy s (ball x₀ (2 * R)) (ball x₀ (2 * R))
                (fun x => u (t, x))) →
            (∫⁻ t in Ioo (t₀ - R ^ (2 * s)) t₀,
              fractionalEnergy s (ball x₀ (2 * R)) (ball x₀ (2 * R))
                (fun x => u (t, x))) < ∞ →
            (∀ᵐ t ∂(volume : Measure ℝ).restrict
                (Ioo (t₀ - R ^ (2 * s)) t₀), MemHs s (fun x => w (t, x))) →
            (∀ᵐ t ∂(volume : Measure ℝ).restrict
                (Ioo (t₀ - R ^ (2 * s)) t₀),
              (fun x => w (t, x)) =ᵐ[
                (volume : Measure (Space d)).restrict (ball x₀ R)ᶜ]
                  (fun _ => 0)) →
            (∫⁻ t in Ioo (t₀ - R ^ (2 * s)) t₀,
              fractionalEnergy s Set.univ Set.univ (fun x => w (t, x))) < ∞ →
            (∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict
                (Ioo (t₀ - R ^ (2 * s)) t₀ ×ˢ (Set.univ : Set (Space d))),
              |u z| ≤ U) →
            MemLp
              (fun t : ℝ =>
                (modifiedTail s alpha (ball (0 : Space d) 1) R x₀
                  (fun z => u z -
                    (⨍ y in ball x₀ R, u (t, y) ∂volume)) t).toReal)
              2 ((volume : Measure ℝ).restrict
                (Ioo (t₀ - R ^ (2 * s)) t₀)) →
            Integrable
              (fun z : ℝ × (Space d × Space d) =>
                |u (z.1, z.2.1) - u (z.1, z.2.2)| *
                  |w (z.1, z.2.1) - w (z.1, z.2.2)| *
                  |(frozenKernel K t₀ x₀ z.1 z.2.1 z.2.2).toReal -
                    (K z.1 z.2.1 z.2.2).toReal|)
              (((volume : Measure ℝ).restrict
                  (Ioo (t₀ - R ^ (2 * s)) t₀)).prod
                ((volume : Measure (Space d × Space d)).restrict
                  (ball x₀ (2 * R) ×ˢ ball x₀ (2 * R)))) ∧
            Integrable
              (fun z : ℝ × (Space d × Space d) =>
                |u (z.1, z.2.1) -
                    (⨍ y in ball x₀ R, u (z.1, y) ∂volume)| *
                  |w (z.1, z.2.1)| *
                  |(frozenKernel K t₀ x₀ z.1 z.2.1 z.2.2).toReal -
                    (K z.1 z.2.1 z.2.2).toReal|)
              (((volume : Measure ℝ).restrict
                  (Ioo (t₀ - R ^ (2 * s)) t₀)).prod
                ((volume : Measure (Space d × Space d)).restrict
                  (ball x₀ R ×ˢ
                    (ball (0 : Space d) 1 \ ball x₀ (2 * R))))) ∧
            Integrable
              (fun z : ℝ × (Space d × Space d) =>
                |u (z.1, z.2.2) -
                    (⨍ y in ball x₀ R, u (z.1, y) ∂volume)| *
                  |w (z.1, z.2.1)| *
                  |(frozenKernel K t₀ x₀ z.1 z.2.1 z.2.2).toReal -
                    (K z.1 z.2.1 z.2.2).toReal|)
              (((volume : Measure ℝ).restrict
                  (Ioo (t₀ - R ^ (2 * s)) t₀)).prod
                ((volume : Measure (Space d × Space d)).restrict
                  (ball x₀ R ×ˢ
                    (ball (0 : Space d) 1 \ ball x₀ (2 * R))))) ∧
            Integrable
              (fun z : ℝ × (Space d × Space d) =>
                |u (z.1, z.2.1) - u (z.1, z.2.2)| *
                  |w (z.1, z.2.1)| *
                  |(frozenKernel K t₀ x₀ z.1 z.2.1 z.2.2).toReal -
                    (K z.1 z.2.1 z.2.2).toReal|)
              (((volume : Measure ℝ).restrict
                  (Ioo (t₀ - R ^ (2 * s)) t₀)).prod
                ((volume : Measure (Space d × Space d)).restrict
                  (ball x₀ R ×ˢ (ball (0 : Space d) 1)ᶜ))) ∧
            (∫ z : ℝ × (Space d × Space d),
              |u (z.1, z.2.1) - u (z.1, z.2.2)| *
                |w (z.1, z.2.1) - w (z.1, z.2.2)| *
                |(frozenKernel K t₀ x₀ z.1 z.2.1 z.2.2).toReal -
                  (K z.1 z.2.1 z.2.2).toReal|
              ∂((volume : Measure ℝ).restrict
                  (Ioo (t₀ - R ^ (2 * s)) t₀)).prod
                ((volume : Measure (Space d × Space d)).restrict
                  (ball x₀ (2 * R) ×ˢ ball x₀ (2 * R)))) +
              2 * (∫ z : ℝ × (Space d × Space d),
                |u (z.1, z.2.1) -
                    (⨍ y in ball x₀ R, u (z.1, y) ∂volume)| *
                  |w (z.1, z.2.1)| *
                  |(frozenKernel K t₀ x₀ z.1 z.2.1 z.2.2).toReal -
                    (K z.1 z.2.1 z.2.2).toReal|
                ∂((volume : Measure ℝ).restrict
                    (Ioo (t₀ - R ^ (2 * s)) t₀)).prod
                  ((volume : Measure (Space d × Space d)).restrict
                    (ball x₀ R ×ˢ
                      (ball (0 : Space d) 1 \ ball x₀ (2 * R))))) +
              2 * (∫ z : ℝ × (Space d × Space d),
                |u (z.1, z.2.2) -
                    (⨍ y in ball x₀ R, u (z.1, y) ∂volume)| *
                  |w (z.1, z.2.1)| *
                  |(frozenKernel K t₀ x₀ z.1 z.2.1 z.2.2).toReal -
                    (K z.1 z.2.1 z.2.2).toReal|
                ∂((volume : Measure ℝ).restrict
                    (Ioo (t₀ - R ^ (2 * s)) t₀)).prod
                  ((volume : Measure (Space d × Space d)).restrict
                    (ball x₀ R ×ˢ
                      (ball (0 : Space d) 1 \ ball x₀ (2 * R))))) +
              2 * (∫ z : ℝ × (Space d × Space d),
                |u (z.1, z.2.1) - u (z.1, z.2.2)| *
                  |w (z.1, z.2.1)| *
                  |(frozenKernel K t₀ x₀ z.1 z.2.1 z.2.2).toReal -
                    (K z.1 z.2.1 z.2.2).toReal|
                ∂((volume : Measure ℝ).restrict
                    (Ioo (t₀ - R ^ (2 * s)) t₀)).prod
                  ((volume : Measure (Space d × Space d)).restrict
                    (ball x₀ R ×ˢ (ball (0 : Space d) 1)ᶜ))) ≤
              epsilon *
                  (∫⁻ t in Ioo (t₀ - R ^ (2 * s)) t₀,
                    fractionalEnergy s Set.univ Set.univ (fun x => w (t, x))).toReal +
                (C * Lambda ^ 2 / epsilon) *
                  (R ^ (2 * alpha) *
                      (∫⁻ t in Ioo (t₀ - R ^ (2 * s)) t₀,
                        fractionalEnergy s (ball x₀ (2 * R)) (ball x₀ (2 * R))
                          (fun x => u (t, x))).toReal +
                    R ^ ((d : ℝ) - 2 * s + 2 * alpha) *
                      (∫ t in Ioo (t₀ - R ^ (2 * s)) t₀,
                        (modifiedTail s alpha (ball (0 : Space d) 1) R x₀
                          (fun z => u z -
                            (⨍ y in ball x₀ R, u (t, y) ∂volume)) t).toReal ^ 2) +
                    R ^ ((d : ℝ) + 4 * s) * U ^ 2) := by
  let Cnear : ℝ := (2 ^ alpha + 1) ^ 2
  obtain ⟨Cmean, hCmean, hMean⟩ := frozenTime_mean_integral_exists hd hs hsone halpha halpha2s
  obtain ⟨Ctail, hCtail, hTail⟩ := frozenTime_tail_integral_exists hd hs halpha
  obtain ⟨Cexterior, hCexterior, hExterior⟩ := frozenTime_exterior_integral_exists hd hs
  let C := Cnear + 4 * Cmean + 4 * Ctail + 4 * Cexterior
  have hCnear : 0 < Cnear := by dsimp [Cnear]; positivity
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro lambda Lambda K hlambda hlambdaLambda hK hHolder t₀ x₀ R U epsilon ht₀ hx₀ hR hRsmall hU
    hepsilon u w hu hw huLocal huEnergy hwHs hwzero hwEnergy hUbound hTailL2
  obtain ⟨hInear, hnear⟩ := frozenTime_near_integral hs halpha hlambda hlambdaLambda hK hHolder
    t₀ x₀ hR hRsmall ht₀ hx₀ hepsilon u w hu hw huLocal huEnergy hwHs hwEnergy
  obtain ⟨hImean, hmean⟩ := hMean hlambda hlambdaLambda hK hHolder t₀ x₀ hR hRsmall ht₀ hx₀
    hepsilon u w hu hw huLocal huEnergy hwHs hwzero hwEnergy
  obtain ⟨hItail, htail⟩ := hTail hlambda hlambdaLambda hK hHolder t₀ x₀ hR hRsmall ht₀ hx₀ hU
    hepsilon u w hu hw hUbound hTailL2 hwHs hwzero hwEnergy
  obtain ⟨hIexterior, hexterior⟩ := hExterior hlambda hlambdaLambda hK t₀ x₀ hR hRsmall hx₀ hU
    hepsilon u w hu hw hUbound hwHs hwzero hwEnergy
  refine ⟨hInear, hImean, hItail, hIexterior, ?_⟩
  let I := Ioo (t₀ - R ^ (2 * s)) t₀
  let B := ball x₀ R
  let B2 := ball x₀ (2 * R)
  let E := (∫⁻ t in I, fractionalEnergy s univ univ (fun x => w (t, x))).toReal
  let P := R ^ (2 * alpha) *
    (∫⁻ t in I, fractionalEnergy s B2 B2 (fun x => u (t, x))).toReal
  let Q := R ^ ((d : ℝ) - 2 * s + 2 * alpha) *
    (∫ t in I, (modifiedTail s alpha (ball (0 : Space d) 1) R x₀
      (fun z => u z - ⨍ y in B, u (t, y) ∂volume) t).toReal ^ 2)
  let S := R ^ ((d : ℝ) + 4 * s) * U ^ 2
  let M := Lambda ^ 2 / epsilon
  have htotal := frozenTime_four_budget hCnear.le hCmean.le hCtail.le hCexterior.le
    (M := M) (E := E) (P := P) (Q := Q) (S := S) (by dsimp [M]; positivity)
    (mul_nonneg (Real.rpow_nonneg hR.le _) ENNReal.toReal_nonneg)
    (mul_nonneg (Real.rpow_nonneg hR.le _) (integral_nonneg fun _ => sq_nonneg _))
    (mul_nonneg (Real.rpow_nonneg hR.le _) (sq_nonneg _))
    (hnear.trans_eq (by dsimp [Cnear, M, E, P, I, B2]; ring))
    (hmean.trans_eq (by dsimp [M, E, P, I, B2]; ring))
    (htail.trans_eq (by dsimp [M, E, Q, I, B]; ring))
    (hexterior.trans_eq (by dsimp [M, E, S, I]; ring))
  refine htotal.trans_eq ?_
  dsimp only [C, E, P, Q, S, M, I, B, B2]
  ring

end MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications

end
