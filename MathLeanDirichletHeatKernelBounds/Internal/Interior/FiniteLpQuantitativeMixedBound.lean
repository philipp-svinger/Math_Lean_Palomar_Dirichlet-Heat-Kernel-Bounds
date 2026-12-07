/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Interior.PhysicalL2LocalBound
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.Cylinders
public import MathLeanDirichletHeatKernelBounds.Internal.Interior.IndicatorLpSourceBound
import MathLeanDirichletHeatKernelBounds.Internal.Interior.SharpCutoffMixedNorm
import MathLeanDirichletHeatKernelBounds.Internal.Interior.L2TimeTailBound
import MathLeanDirichletHeatKernelBounds.Internal.Interior.ActualLpInterpolation
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications.IndicatorCutoffEquation
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.PublicSourceSubtraction
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.MixedSourceSubtraction
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.LocalizedMixedForcing
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.PublicRegionalData
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.WeakSolutionTransport
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.ParabolicSobolev
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Quantitative finite-tail local boundedness on the fixed third unit
cylinder.  The original unit mixed norm remains
on the right-hand side, and the final Caccioppoli reduction is separate. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open MeasureTheory Set Filter
open MathLeanDirichletHeatKernelBounds.Internal
open MathLeanDirichletHeatKernelBounds.Internal.Variational
open MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications
open scoped ENNReal Topology

/-- Convert a finite temporal essential supremum into its actual a.e. height. -/
private theorem finiteLpQuantitative_enorm_height
    (μ : Measure ℝ) (g : ℝ → ℝ≥0∞)
    (hg : eLpNorm g ∞ μ < ∞) :
    ∀ᵐ t ∂μ, g t ≤ ENNReal.ofReal (eLpNorm g ∞ μ).toReal := by
  have hm : MemLp g ∞ μ := (memLp_iff_eLpNorm_of_ne_zero (p := ∞) (by simp)).2 hg
  have hbound : ∀ᵐ t ∂μ, g t ≤ eLpNorm g ∞ μ := by
    rw [eLpNorm_exponent_top hm.aestronglyMeasurable]
    simpa only [eNorm_eq_self] using eNorm_ae_le_eLpNormEssSup g μ
  rw [ENNReal.ofReal_toReal hg.ne]
  exact hbound

/-- A family of actual spatial `L²` sections with a uniform norm
bound gives the corresponding global mixed `L∞ₜL²ₓ` bound.  The zero exterior
condition places the spatial norm on the finite section domain. -/
private theorem finiteLpQuantitative_mixed_top_two_of_sections
    {d : ℕ} {a b : ℝ}
    (E : Set (Space d)) (hEopen : IsOpen E)
    (w : SpaceTime d → ℝ)
    (hw : AEStronglyMeasurable w
      (volume.restrict (Ioo a b ×ˢ (Set.univ : Set (Space d)))))
    (hzero : w =ᵐ[volume.restrict (Ioo a b ×ˢ Eᶜ)] 0)
    (h : ℝ → Lp ℝ 2 (volume.restrict E))
    (hsections : ∀ t ∈ Icc a b,
      ∃ hm : MemLp (fun x => w (t, x)) 2 (volume.restrict E),
        hm.toLp (fun x => w (t, x)) = h t)
    {A T : ℝ} (hA : 0 ≤ A) (hT : 0 ≤ T)
    (hsectionBound : ∀ t ∈ Icc a b, ‖h t‖ ^ 2 ≤ A * T ^ 2) :
    mixedLpNorm ∞ 2 (Ioo a b) (Set.univ : Set (Space d)) w ≤
      ENNReal.ofReal (Real.sqrt A * T) := by
  let I : Set ℝ := Ioo a b
  let μI : Measure ℝ := (volume : Measure ℝ).restrict I
  let wModel : SpaceTime d → ℝ := hw.mk w
  let F : ℝ → ℝ≥0∞ := fun t =>
    eLpNorm (fun x => w (t, x)) 2 (volume.restrict E)
  let FModel : ℝ → ℝ≥0∞ := fun t =>
    eLpNorm (fun x => wModel (t, x)) 2 (volume.restrict E)
  have hwModelMeas : Measurable wModel := hw.measurable_mk
  have hwModelEq : w =ᵐ[volume.restrict (I ×ˢ (Set.univ : Set (Space d)))]
      wModel := hw.ae_eq_mk
  have hwSlices := ae_slices_of_ae_spacetime_restrict
    (I := I) (D := (Set.univ : Set (Space d))) hwModelEq
  have hFModelMeas : Measurable FModel := by
    dsimp [FModel]
    simpa only [Measure.restrict_univ] using
      measurable_spatial_eLpNorm_two E wModel hwModelMeas
  have hFModelStrong : AEStronglyMeasurable FModel μI :=
    hFModelMeas.aestronglyMeasurable.mono_measure Measure.restrict_le_self
  have hwSlicesE : ∀ᵐ t ∂μI,
      (fun x => w (t, x)) =ᵐ[volume.restrict E]
        (fun x => wModel (t, x)) := by
    filter_upwards [hwSlices] with t ht
    have ht' : (fun x => w (t, x)) =ᵐ[volume]
        (fun x => wModel (t, x)) := by
      simpa only [Measure.restrict_univ, EventuallyEq] using ht
    exact ae_restrict_of_ae ht'
  have hFcongr : F =ᵐ[μI] FModel := by
    filter_upwards [hwSlicesE] with t ht
    exact eLpNorm_congr_ae ht
  have hFStrong : AEStronglyMeasurable F μI := hFModelStrong.congr hFcongr.symm
  have hFbound : ∀ᵐ t ∂μI, F t ≤ ENNReal.ofReal (Real.sqrt A * T) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    obtain ⟨hm, hsection⟩ := hsections t ⟨ht.1.le, ht.2.le⟩
    have hnorm : ‖h t‖ = (F t).toReal := by
      calc
        ‖h t‖ = ‖hm.toLp (fun x => w (t, x))‖ :=
          congrArg norm hsection.symm
        _ = _ := Lp.norm_toLp _ hm
    have hnormEq : F t = ENNReal.ofReal ‖h t‖ := by
      calc
        F t = ENNReal.ofReal (F t).toReal :=
          (ENNReal.ofReal_toReal hm.eLpNorm_lt_top.ne).symm
        _ = _ := by rw [hnorm]
    have hrootSq : (Real.sqrt A * T) ^ 2 = A * T ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hA]
    have hnormBound : ‖h t‖ ≤ Real.sqrt A * T := by
      have hnonneg : 0 ≤ Real.sqrt A * T :=
        mul_nonneg (Real.sqrt_nonneg A) hT
      nlinarith [hsectionBound t ⟨ht.1.le, ht.2.le⟩,
        norm_nonneg (h t), hrootSq]
    rw [hnormEq]
    exact ENNReal.ofReal_le_ofReal hnormBound
  have hlocal : mixedLpNorm ∞ 2 I E w ≤
      ENNReal.ofReal (Real.sqrt A * T) := by
    change eLpNorm F ∞ μI ≤ _
    rw [eLpNorm_exponent_top hFStrong]
    apply eLpNormEssSup_le_of_ae_eNorm_bound
    filter_upwards [hFbound] with t ht
    simpa only [eNorm_eq_self] using ht
  have hglobal := mixedLpNorm_univ_eq_of_zero_exterior ∞ 2 I E
    hEopen.measurableSet w hzero
  calc
    mixedLpNorm ∞ 2 (Ioo a b) univ w = mixedLpNorm ∞ 2 I E w := by
      simpa only [I] using hglobal
    _ ≤ ENNReal.ofReal (Real.sqrt A * T) := hlocal

private theorem finiteLpQuantitative_cut_mass {d : ℕ} {I : Set ℝ}
    (Ω : Set (Space d)) (hΩ : IsOpen Ω) (u : SpaceTime d → ℝ) :
    let Iunit := Ioo (-1 : ℝ) 0
    let B1 := Metric.ball (0 : Space d) 1
    let U := Metric.ball (0 : Space d) (7 / 9 : ℝ)
    let D1 := Ω ∩ B1
    let uCut := fun z : SpaceTime d => U.indicator (fun x => u (z.1, x)) z.2
    let N := mixedLpNorm ∞ 2 Iunit B1 u
    I ⊆ Iunit →
    AEStronglyMeasurable u (volume.restrict (Iunit ×ˢ univ)) →
    mixedLpNorm ∞ 2 Iunit D1 u < ∞ →
    u =ᵐ[volume.restrict (Iunit ×ˢ (B1 \ Ω))] 0 →
    (u =ᵐ[volume.restrict (I ×ˢ (B1 \ Ω))] 0) ∧
    mixedLpNorm ∞ 2 I univ uCut ≤ N ∧ N < ∞ := by
  intro Iunit B1 U D1 uCut N hIunit hu hmix hzero
  have hB1meas : MeasurableSet B1 := Metric.isOpen_ball.measurableSet
  have hzeroI : u =ᵐ[volume.restrict (I ×ˢ (B1 \ Ω))] 0 :=
    ae_restrict_of_ae_restrict_of_subset (Set.prod_mono hIunit Subset.rfl) hzero
  have hUbadSubset : I ×ˢ (U \ Ω) ⊆ I ×ˢ (B1 \ Ω) := by
    apply Set.prod_mono (subset_rfl : I ⊆ I)
    intro x hx
    exact ⟨Metric.ball_subset_ball (by norm_num : (7 / 9 : ℝ) ≤ 1) hx.1, hx.2⟩
  have hzeroU : u =ᵐ[volume.restrict (I ×ˢ (U \ Ω))] 0 :=
    ae_restrict_of_ae_restrict_of_subset hUbadSubset hzeroI
  have hNidentity : N = mixedLpNorm ∞ 2 Iunit D1 u := by
    let cutoffUnit : SpaceTime d → ℝ := fun z =>
      B1.indicator (fun x => u (z.1, x)) z.2
    have hcutoffNorm : mixedLpNorm ∞ 2 Iunit univ cutoffUnit = N := by
      unfold mixedLpNorm
      simp only [Measure.restrict_univ]
      apply eLpNorm_congr_ae
      filter_upwards [] with t
      rw [← eLpNorm_indicator_eq_eLpNorm_restrict hB1meas.nullMeasurableSet]
    have hsharpUnit : mixedLpNorm ∞ 2 Iunit univ cutoffUnit =
        mixedLpNorm ∞ 2 Iunit D1 u := by
      simpa only [cutoffUnit, B1, D1] using
        mixedLpNorm_sharp_ball_cutoff_eq_of_zero_exterior Iunit Ω
          hΩ.measurableSet 1 0 u hzero
    exact hcutoffNorm.symm.trans hsharpUnit
  have hcutMixedLeN : mixedLpNorm ∞ 2 I (univ : Set (Space d)) uCut ≤ N := by
    let huModel : SpaceTime d → ℝ := hu.mk u
    have huModelMeas : Measurable huModel := hu.measurable_mk
    have huModelEq : u =ᵐ[volume.restrict (Iunit ×ˢ (Set.univ : Set (Space d)))]
        huModel := hu.ae_eq_mk
    have huModelSmall : u =ᵐ[volume.restrict
        (I ×ˢ (Ω ∩ U))] huModel :=
      ae_restrict_of_ae_restrict_of_subset
        (Set.prod_mono hIunit (subset_univ (Ω ∩ U))) huModelEq
    have hsmallSubset : Ω ∩ U ⊆ D1 := by
      intro x hx
      exact ⟨hx.1, Metric.ball_subset_ball (by norm_num : (7 / 9 : ℝ) ≤ 1) hx.2⟩
    have hmodelUnit : u =ᵐ[volume.restrict (Iunit ×ˢ D1)] huModel :=
      ae_restrict_of_ae_restrict_of_subset
        (Set.prod_mono (subset_rfl : Iunit ⊆ Iunit) (subset_univ D1)) huModelEq
    have hsharpSmall : mixedLpNorm ∞ 2 I univ uCut =
        mixedLpNorm ∞ 2 I (Ω ∩ U) u := by
      simpa only [uCut] using
        mixedLpNorm_sharp_ball_cutoff_eq_of_zero_exterior I Ω
          hΩ.measurableSet (7 / 9 : ℝ) 0 u hzeroU
    calc
      mixedLpNorm ∞ 2 I univ uCut = mixedLpNorm ∞ 2 I (Ω ∩ U) u := hsharpSmall
      _ = mixedLpNorm ∞ 2 I (Ω ∩ U) huModel :=
        mixedLpNorm_congr_ae ∞ 2 I (Ω ∩ U) huModelSmall
      _ ≤ mixedLpNorm ∞ 2 I D1 huModel :=
        mixedLpNorm_mono_space_two ∞ I hsmallSubset huModel huModelMeas
      _ ≤ mixedLpNorm ∞ 2 Iunit D1 huModel :=
        mixedLpNorm_mono_time ∞ 2 hIunit D1 huModel
      _ = mixedLpNorm ∞ 2 Iunit D1 u :=
        (mixedLpNorm_congr_ae ∞ 2 Iunit D1 hmodelUnit).symm
      _ = N := hNidentity.symm
  have hNfinite : N < ∞ := by
    rw [hNidentity]
    exact hmix
  exact ⟨hzeroI, hcutMixedLeN, hNfinite⟩

private theorem finiteLpQuantitative_time_restriction {s : ℝ} (hs0 : 0 < s) :
    let R := (6 / 9 : ℝ)
    let a := -(R ^ (2 * s))
    let b := (0 : ℝ)
    let I := Ioo a b
    let Iunit := Ioo (-1 : ℝ) 0
    0 < R ∧ R / 2 = (1 / 3 : ℝ) ∧ a < 0 ∧ 0 - a ≤ 1 ∧
    I ⊆ Iunit ∧ backwardInterval s 0 R = I := by
  intro R a b I Iunit
  have hR : 0 < R := by norm_num [R]
  have hRhalf : R / 2 = (1 / 3 : ℝ) := by norm_num [R]
  have hRpow : R ^ (2 * s) ≤ 1 :=
    Real.rpow_le_one hR.le (by norm_num [R]) (by positivity)
  have ha : a < 0 := by
    dsimp [a, b]
    exact neg_lt_zero.mpr (Real.rpow_pos_of_pos hR _)
  have hlength : 0 - a ≤ 1 := by
    simpa only [a, sub_neg_eq_add, zero_add] using hRpow
  have hIunit : I ⊆ Iunit := by
    intro t ht
    exact ⟨by
      have ht' : a < t := by simpa only [I, b] using ht.1
      have hminusOneLeA : -1 ≤ a := by
        dsimp [a]
        exact neg_le_neg hRpow
      exact hminusOneLeA.trans_lt ht', ht.2⟩
  have hIeq : backwardInterval s 0 R = I := by
    simp only [backwardInterval, zero_sub, I, a, b]
  exact ⟨hR, hRhalf, ha, hlength, hIunit, hIeq⟩

private theorem finiteLpQuantitative_correction_mass {d : ℕ} {s a b Cenergy Tlocal Tunit : ℝ}
    {E : Set (Space d)} (hEopen : IsOpen E) (hCenergy : 0 < Cenergy)
    (hTailLocalReal : 0 ≤ Tlocal) (hTailIReal : Tlocal ≤ Tunit)
    (w : SpaceTime d → ℝ) (h : ℝ → Lp ℝ 2 (volume.restrict E))
    (hsections : ∀ t ∈ Icc a b, ∃ hm : MemLp (fun x => w (t, x)) 2 (volume.restrict E),
      hm.toLp (fun x => w (t, x)) = h t)
    (hwPointZero : ∀ t x, x ∉ E → w (t, x) = 0) :
    let I := Ioo a b
    AEStronglyMeasurable w (volume.restrict (I ×ˢ univ)) →
    (∀ t ∈ Icc a b,
      ‖h t‖ ^ 2 + (∫⁻ τ in I, fractionalEnergy s univ univ (fun x => w (τ, x))).toReal ≤
        Cenergy * Tlocal ^ 2) →
    mixedLpNorm ∞ 2 I univ w ≤ ENNReal.ofReal (Real.sqrt Cenergy * Tunit) := by
  intro I hw hsectionEnergyBound
  let Cw := Real.sqrt Cenergy
  have hCw : 0 < Cw := Real.sqrt_pos.2 hCenergy
  have hEmeas := hEopen.measurableSet
  have hwZero : w =ᵐ[volume.restrict (I ×ˢ Eᶜ)] 0 := by
    have hmem : ∀ᵐ z ∂volume.restrict (I ×ˢ Eᶜ), z ∈ I ×ˢ Eᶜ :=
      ae_restrict_mem (measurableSet_Ioo.prod hEmeas.compl)
    filter_upwards [hmem] with z hz
    exact hwPointZero z.1 z.2 hz.2
  have hsectionBound : ∀ t ∈ Icc a b,
      ‖h t‖ ^ 2 ≤ Cenergy *
        Tlocal ^ 2 := by
    intro t ht
    have h := hsectionEnergyBound t ht
    have henergyNonneg : 0 ≤
        (∫⁻ τ in I, fractionalEnergy s univ univ (fun x => w (τ, x))).toReal :=
      ENNReal.toReal_nonneg
    linarith only [h, henergyNonneg]
  have hwMixedBoundLocal := finiteLpQuantitative_mixed_top_two_of_sections
    (a := a) (b := b) E hEopen w hw hwZero h hsections
    hCenergy.le hTailLocalReal hsectionBound
  have hwMixedBound : mixedLpNorm ∞ 2 I univ w ≤
      ENNReal.ofReal (Cw * Tunit) := by
    calc
      mixedLpNorm ∞ 2 I univ w ≤
          ENNReal.ofReal (Cw *
            Tlocal) := by
        simpa only [I, Cw] using hwMixedBoundLocal
      _ ≤ ENNReal.ofReal (Cw * Tunit) :=
        ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_left hTailIReal hCw.le)
  exact hwMixedBound

private theorem finiteLpQuantitative_residual_tail {d : ℕ} {s R Cw Ctail : ℝ}
    {I : Set ℝ} (v : SpaceTime d → ℝ) (N TailUnit : ℝ≥0∞)
    (hCw : 0 < Cw) (hCtail : 0 < Ctail) (hNfinite : N < ∞)
    (hvMixedBound' : mixedLpNorm ∞ 2 I univ v ≤ N + ENNReal.ofReal (Cw * TailUnit.toReal))
    (htailFactory : mixedLpNorm ∞ 2 I univ v < ∞ →
      tailTimeNorm ∞ I s (R / 2) 0 v ≤ ENNReal.ofReal Ctail * mixedLpNorm ∞ 2 I univ v) :
    let Tphysical := Ctail * (N.toReal + Cw * TailUnit.toReal)
    0 ≤ Tphysical ∧ mixedLpNorm ∞ 2 I univ v < ∞ ∧
    (mixedLpNorm ∞ 2 I univ v).toReal ≤ N.toReal + Cw * TailUnit.toReal ∧
    (∀ᵐ t ∂volume.restrict I, tail s (R / 2) 0 v t ≤ ENNReal.ofReal Tphysical) := by
  intro Tphysical
  have hTailNonneg : 0 ≤ TailUnit.toReal := ENNReal.toReal_nonneg
  have hvMixedFinite : mixedLpNorm ∞ 2 I univ v < ∞ := by
    apply lt_of_le_of_lt hvMixedBound'
    exact ENNReal.add_lt_top.mpr ⟨hNfinite, ENNReal.ofReal_lt_top⟩
  have hmixRightFinite :
      N + ENNReal.ofReal (Cw * TailUnit.toReal) < ∞ :=
    ENNReal.add_lt_top.mpr ⟨hNfinite, ENNReal.ofReal_lt_top⟩
  have hvMixedReal :
      (mixedLpNorm ∞ 2 I univ v).toReal ≤ N.toReal + Cw * TailUnit.toReal := by
    have h := ENNReal.toReal_mono hmixRightFinite.ne hvMixedBound'
    rw [ENNReal.toReal_add hNfinite.ne ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (mul_nonneg hCw.le hTailNonneg)] at h
    exact h
  have hvTailBound := htailFactory hvMixedFinite
  have hvTailFinite : tailTimeNorm ∞ I s (R / 2) 0 v < ∞ := by
    apply lt_of_le_of_lt hvTailBound
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hvMixedFinite
  have hTphysical : 0 ≤ Tphysical := by
    dsimp [Tphysical]
    positivity
  have hvTailReal : (tailTimeNorm ∞ I s (R / 2) 0 v).toReal ≤ Tphysical := by
    have h := ENNReal.toReal_mono
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hvMixedFinite).ne hvTailBound
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hCtail.le] at h
    dsimp [Tphysical]
    exact h.trans (mul_le_mul_of_nonneg_left hvMixedReal hCtail.le)
  have hvHeight : ∀ᵐ t ∂volume.restrict I,
      tail s (R / 2) 0 v t ≤ ENNReal.ofReal Tphysical := by
    have hheight := finiteLpQuantitative_enorm_height (volume.restrict I)
      (fun t => tail s (R / 2) 0 v t) hvTailFinite
    filter_upwards [hheight] with t ht
    exact ht.trans (ENNReal.ofReal_le_ofReal hvTailReal)
  exact ⟨hTphysical, hvMixedFinite, hvMixedReal, hvHeight⟩

private theorem finiteLpQuantitative_local_l2 {d : ℕ} {s R : ℝ} {I : Set ℝ}
    (v : SpaceTime d → ℝ) (hv : AEStronglyMeasurable v (volume.restrict (I ×ˢ univ)))
    (hRinGlobal : centeredCylinder s (univ : Set (Space d)) 0 0 R ⊆ I ×ˢ univ)
    (hIvolume : volume I ≤ 1) :
    eLpNorm v 2 (volume.restrict (centeredCylinder s univ 0 0 R)) ≤
      mixedLpNorm ∞ 2 I univ v := by
  let hvModel : SpaceTime d → ℝ := hv.mk v
  have hvModelMeas : Measurable hvModel := hv.measurable_mk
  have hvModelEq : v =ᵐ[volume.restrict (I ×ˢ (univ : Set (Space d)))]
      hvModel := hv.ae_eq_mk
  have hIfinite : volume I < ∞ := hIvolume.trans_lt (by simp)
  have htimeFactor : volume I ^ ((2 : ℝ≥0∞)⁻¹).toReal ≤ 1 :=
    ENNReal.rpow_le_one hIvolume (by positivity)
  have htimeEmbedding := mixedLpNorm_time_exponent_embedding_two
    (2 : ℝ≥0∞) (⊤ : ℝ≥0∞) (by norm_num) le_top I hIfinite
    (univ : Set (Space d)) hvModel hvModelMeas
  have htimeEmbedding' : mixedLpNorm 2 2 I univ hvModel ≤
      mixedLpNorm ∞ 2 I univ hvModel * volume I ^ ((2 : ℝ≥0∞)⁻¹).toReal := by
    simpa only [Measure.restrict_apply_univ, ENNReal.toReal_top,
      ENNReal.toReal_inv,
      ENNReal.toReal_ofNat, one_div, inv_zero, sub_zero] using htimeEmbedding
  have hvTimeL2 : mixedLpNorm 2 2 I univ hvModel ≤
      mixedLpNorm ∞ 2 I univ hvModel := by
    calc
      mixedLpNorm 2 2 I univ hvModel ≤
          mixedLpNorm ∞ 2 I univ hvModel * volume I ^ ((2 : ℝ≥0∞)⁻¹).toReal :=
        htimeEmbedding'
      _ ≤ mixedLpNorm ∞ 2 I univ hvModel := by
        exact mul_le_of_le_one_right (by positivity) htimeFactor
  have hprodL2 : eLpNorm hvModel 2
      (volume.restrict (I ×ˢ (univ : Set (Space d)))) =
      mixedLpNorm 2 2 I univ hvModel :=
    (mixedLpNorm_two_two_eq_prod I univ hvModel hvModelMeas).symm
  have hlocalL2 : eLpNorm v 2 (volume.restrict
      (centeredCylinder s univ 0 0 R)) ≤ mixedLpNorm ∞ 2 I univ v := by
    have hvModelQ : v =ᵐ[volume.restrict
        (centeredCylinder s univ 0 0 R)] hvModel :=
      ae_restrict_of_ae_restrict_of_subset hRinGlobal hvModelEq
    have hmono : eLpNorm hvModel 2 (volume.restrict
        (centeredCylinder s univ 0 0 R)) ≤
        eLpNorm hvModel 2 (volume.restrict (I ×ˢ (univ : Set (Space d)))) :=
      eLpNorm_mono_measure hvModel (Measure.restrict_mono hRinGlobal le_rfl)
    calc
      eLpNorm v 2 (volume.restrict (centeredCylinder s univ 0 0 R)) =
          eLpNorm hvModel 2 (volume.restrict (centeredCylinder s univ 0 0 R)) :=
        eLpNorm_congr_ae hvModelQ
      _ ≤ eLpNorm hvModel 2
          (volume.restrict (I ×ˢ (univ : Set (Space d)))) := hmono
      _ = mixedLpNorm 2 2 I univ hvModel := hprodL2
      _ ≤ mixedLpNorm ∞ 2 I univ hvModel := hvTimeL2
      _ = mixedLpNorm ∞ 2 I univ v :=
        mixedLpNorm_congr_ae ∞ 2 I univ hvModelEq.symm
  exact hlocalL2

private theorem finiteLpQuantitative_correction_sup {d : ℕ} {a Csource Tlocal Tunit : ℝ}
    {p : ℝ≥0∞} (hp : 2 ≤ p) (ha : a < 0) (hlength : 0 - a ≤ 1)
    (hCsource : 0 < Csource) (hTailLocalReal : 0 ≤ Tlocal)
    (hTailNonneg : 0 ≤ Tunit) (hTailIReal : Tlocal ≤ Tunit)
    (w : SpaceTime d → ℝ) (Q : Set (SpaceTime d)) :
    let I := Ioo a 0
    Q ⊆ I ×ˢ univ →
    eLpNorm w ∞ (volume.restrict (I ×ˢ univ)) ≤
      ENNReal.ofReal ((0 - a) ^ (1 - invExponent p) * Csource * Tlocal) →
    ∀ᵐ z ∂volume.restrict Q, |w z| ≤ Csource * Tunit := by
  intro I hQglobal hwSupBound
  have hsourceExponentInv : invExponent p ≤ invExponent (2 : ℝ≥0∞) := by
    unfold invExponent
    exact ENNReal.toReal_mono (by simp)
      (ENNReal.inv_le_inv.mpr hp)
  have hsourceExponent : 0 ≤ 1 - invExponent p := by
    rw [invExponent_two] at hsourceExponentInv
    linarith
  have hsourceTimeFactor : (0 - a) ^ (1 - invExponent p) ≤ 1 := by
    apply Real.rpow_le_one (sub_nonneg.mpr ha.le) _ hsourceExponent
    exact hlength
  have hsourceBoundReal :
      (0 - a) ^ (1 - invExponent p) * Csource *
        Tlocal ≤
          Csource * Tunit := by
    calc
      (0 - a) ^ (1 - invExponent p) * Csource *
          Tlocal ≤
          Csource * Tlocal := by
        have hleft : (0 - a) ^ (1 - invExponent p) * Csource ≤ Csource := by
          calc
            _ ≤ 1 * Csource :=
              mul_le_mul_of_nonneg_right hsourceTimeFactor hCsource.le
            _ = Csource := one_mul _
        exact mul_le_mul_of_nonneg_right hleft hTailLocalReal
      _ ≤ Csource * Tunit :=
        mul_le_mul_of_nonneg_left hTailIReal hCsource.le
  have hwSupBound' : eLpNorm w ∞
      (volume.restrict (I ×ˢ (univ : Set (Space d)))) ≤
        ENNReal.ofReal (Csource * Tunit) := by
    have hsourceSup' : eLpNorm w ∞
        (volume.restrict (I ×ˢ (univ : Set (Space d)))) ≤
          ENNReal.ofReal ((0 - a) ^ (1 - invExponent p) * Csource *
            Tlocal) := by
      exact hwSupBound
    exact hsourceSup'.trans (ENNReal.ofReal_le_ofReal hsourceBoundReal)
  have hwSupQ : eLpNorm w ∞ (volume.restrict Q) ≤
      ENNReal.ofReal (Csource * Tunit) := by
    have hmono : eLpNorm w ∞ (volume.restrict Q) ≤
        eLpNorm w ∞ (volume.restrict (I ×ˢ (univ : Set (Space d)))) :=
      eLpNorm_mono_measure w (Measure.restrict_mono hQglobal le_rfl)
    exact hmono.trans hwSupBound'
  have hwSupQFinite : eLpNorm w ∞ (volume.restrict Q) < ∞ :=
    lt_of_le_of_lt hwSupQ ENNReal.ofReal_lt_top
  have hwSupQReal : (eLpNorm w ∞ (volume.restrict Q)).toReal ≤
      Csource * Tunit := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hwSupQ
    simpa only [ENNReal.toReal_ofReal
      (mul_nonneg hCsource.le hTailNonneg)] using h
  have hwBound : ∀ᵐ z ∂volume.restrict Q,
      |w z| ≤ Csource * Tunit := by
    filter_upwards [ae_abs_le_eLpNorm_top_toReal
      (volume.restrict Q) w hwSupQFinite] with z hz
    exact hz.trans hwSupQReal
  exact hwBound

private theorem finiteLpQuantitative_scalar_budget
    {Cphysical Ctail Cw Csource Rl2 Rf localL2 localSource N T S : ℝ}
    (hCphysicalPos : 0 < Cphysical) (hCtail : 0 < Ctail) (hCw : 0 < Cw)
    (hCsource : 0 < Csource) (hRl2 : 0 < Rl2) (hRf : 0 < Rf)
    (hNRealNonneg : 0 ≤ N) (hTailNonneg : 0 ≤ T) (hSourceRealNonneg : 0 ≤ S)
    (hlocalL2Real : localL2 ≤ N + Cw * T) (hlocalSourceReal : localSource ≤ S) :
    let Tphysical := Ctail * (N + Cw * T)
    let BV := Cphysical * (Rl2 * localL2 + Tphysical + Rf * localSource)
    let Bfinal := BV + Csource * T
    let Cmass := Cphysical * (Rl2 + Ctail)
    let CtailBudget := Cphysical * (Rl2 * Cw + Ctail * Cw) + Csource
    let Cforce := Cphysical * Rf
    let C := Cmass + CtailBudget + Cforce
    Bfinal ≤ C * (N + T + S) := by
  intro Tphysical BV Bfinal Cmass CtailBudget Cforce C
  have hCmass : 0 < Cmass := by dsimp [Cmass]; positivity
  have hCtailBudget : 0 < CtailBudget := by dsimp [CtailBudget]; positivity
  have hCforce : 0 < Cforce := by dsimp [Cforce]; positivity
  let Bmajor : ℝ := Cphysical *
      (Rl2 * (N + Cw * T) + Tphysical +
        Rf * S) + Csource * T
  have hfinalReal : Bfinal ≤ C * (N + T + S) := by
    have hNsum : N ≤ N + T + S := by
      linarith only [hTailNonneg, hSourceRealNonneg]
    have hTsum : T ≤ N + T + S := by
      linarith only [hNRealNonneg, hSourceRealNonneg]
    have hFsum : S ≤ N + T + S := by
      linarith only [hNRealNonneg, hTailNonneg]
    have hmassNonneg : 0 ≤ Cmass := hCmass.le
    have htailBudgetNonneg : 0 ≤ CtailBudget := hCtailBudget.le
    have hforceNonneg : 0 ≤ Cforce := hCforce.le
    have hcoeffN :
        Cmass * N ≤
          Cmass * (N + T + S) :=
      mul_le_mul_of_nonneg_left hNsum hmassNonneg
    have hcoeffTail :
        CtailBudget * T ≤
          CtailBudget * (N + T + S) :=
      mul_le_mul_of_nonneg_left hTsum htailBudgetNonneg
    have hcoeffForce :
        Cforce * S ≤
          Cforce * (N + T + S) :=
      mul_le_mul_of_nonneg_left hFsum hforceNonneg
    have hBVle : BV ≤ Cphysical *
        (Rl2 * (N + Cw * T) + Tphysical +
          Rf * S) := by
      dsimp [BV]
      apply mul_le_mul_of_nonneg_left _ hCphysicalPos.le
      exact add_le_add (add_le_add
        (mul_le_mul_of_nonneg_left hlocalL2Real hRl2.le) le_rfl)
        (mul_le_mul_of_nonneg_left hlocalSourceReal hRf.le)
    have hBfinalLeMajor : Bfinal ≤ Bmajor := by
      dsimp [Bfinal, Bmajor]
      exact add_le_add hBVle le_rfl
    have hBidentity : Bmajor = Cmass * N +
        CtailBudget * T + Cforce * S := by
      dsimp [Bmajor, Tphysical, Cmass, CtailBudget, Cforce]
      ring
    have hBmajorBound : Bmajor ≤ C *
        (N + T + S) := by
      rw [hBidentity]
      change Cmass * N + CtailBudget * T +
          Cforce * S ≤
        (Cmass + CtailBudget + Cforce) *
          (N + T + S)
      calc
        Cmass * N + CtailBudget * T +
            Cforce * S ≤
          Cmass * (N + T + S) +
            CtailBudget * (N + T + S) +
            Cforce * (N + T + S) :=
          add_le_add (add_le_add hcoeffN hcoeffTail) hcoeffForce
        _ = (Cmass + CtailBudget + Cforce) *
            (N + T + S) := by ring
    exact hBfinalLeMajor.trans hBmajorBound
  exact hfinalReal

private theorem finiteLpQuantitative_join_bound {d : ℕ} {C BV Csource : ℝ}
    {N TailUnit SourceUnit : ℝ≥0∞} (hC : 0 < C) (hNfinite : N < ∞)
    (htail : TailUnit < ∞) (hf : SourceUnit < ∞)
    (Q : Set (SpaceTime d)) (u v w : SpaceTime d → ℝ)
    (huQmeas : AEStronglyMeasurable u (volume.restrict Q))
    (hvBound : ∀ᵐ z ∂volume.restrict Q, |v z| ≤ BV)
    (hwBound : ∀ᵐ z ∂volume.restrict Q, |w z| ≤ Csource * TailUnit.toReal)
    (hsumEq : (fun z => v z + w z) =ᵐ[volume.restrict Q] u)
    (hfinalReal : BV + Csource * TailUnit.toReal ≤
      C * (N.toReal + TailUnit.toReal + SourceUnit.toReal)) :
    eLpNorm u ∞ (volume.restrict Q) ≤ ENNReal.ofReal C * (N + TailUnit + SourceUnit) := by
  let Bfinal := BV + Csource * TailUnit.toReal
  have huBoundAbs : ∀ᵐ z ∂volume.restrict Q, |u z| ≤ Bfinal := by
    filter_upwards [hvBound, hwBound, hsumEq] with z hvz hwz heq
    rw [← heq]
    exact (abs_add_le _ _).trans (add_le_add hvz hwz)
  have huBoundEnorm : ∀ᵐ z ∂volume.restrict Q,
      ‖u z‖ₑ ≤ ENNReal.ofReal Bfinal := by
    filter_upwards [huBoundAbs] with z hz
    rw [Real.eNorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal hz
  have hnormFinal : eLpNorm u ∞ (volume.restrict Q) ≤ ENNReal.ofReal Bfinal := by
    rw [eLpNorm_exponent_top huQmeas]
    exact eLpNormEssSup_le_of_ae_eNorm_bound huBoundEnorm
  have hsumFinite : N + TailUnit + SourceUnit < ∞ := by
    exact ENNReal.add_lt_top.mpr
      ⟨ENNReal.add_lt_top.mpr ⟨hNfinite, htail⟩, hf⟩
  have hsumToReal : (N + TailUnit + SourceUnit).toReal =
      N.toReal + TailUnit.toReal + SourceUnit.toReal := by
    calc
      (N + TailUnit + SourceUnit).toReal =
          (N + TailUnit).toReal + SourceUnit.toReal :=
        ENNReal.toReal_add
          (ENNReal.add_lt_top.mpr ⟨hNfinite, htail⟩).ne hf.ne
      _ = N.toReal + TailUnit.toReal + SourceUnit.toReal := by
        rw [ENNReal.toReal_add hNfinite.ne htail.ne]
  have hfinalEquality : ENNReal.ofReal C * (N + TailUnit + SourceUnit) =
      ENNReal.ofReal (C * (N.toReal + TailUnit.toReal + SourceUnit.toReal)) := by
    have hsumENN : N + TailUnit + SourceUnit =
        ENNReal.ofReal ((N + TailUnit + SourceUnit).toReal) :=
      (ENNReal.ofReal_toReal hsumFinite.ne).symm
    calc
      ENNReal.ofReal C * (N + TailUnit + SourceUnit) =
          ENNReal.ofReal C * ENNReal.ofReal
            ((N + TailUnit + SourceUnit).toReal) := by
        exact congrArg (fun x : ℝ≥0∞ => ENNReal.ofReal C * x) hsumENN
      _ = ENNReal.ofReal
          (C * (N + TailUnit + SourceUnit).toReal) := by
        rw [← ENNReal.ofReal_mul hC.le]
      _ = ENNReal.ofReal
          (C * (N.toReal + TailUnit.toReal + SourceUnit.toReal)) := by
        rw [hsumToReal]
  calc
    eLpNorm u ∞ (volume.restrict Q) ≤ ENNReal.ofReal Bfinal := hnormFinal
    _ ≤ ENNReal.ofReal
        (C * (N.toReal + TailUnit.toReal + SourceUnit.toReal)) :=
      ENNReal.ofReal_le_ofReal hfinalReal
    _ = ENNReal.ofReal C * (N + TailUnit + SourceUnit) := hfinalEquality.symm

private theorem finiteLpQuantitative_residual {d : ℕ} {s : ℝ} {I : Set ℝ}
    {Ω : Set (Space d)} (hΩ : IsOpen Ω) (hImeas : MeasurableSet I)
    (K : Kernel d) (u f w : SpaceTime d → ℝ) :
    let R := (6 / 9 : ℝ)
    let U := Metric.ball (0 : Space d) (7 / 9 : ℝ)
    let B1 := Metric.ball (0 : Space d) 1
    let BR := Metric.ball (0 : Space d) R
    let E := Ω ∩ BR
    let uCut := fun z : SpaceTime d => U.indicator (fun x => u (z.1, x)) z.2
    let F1 := fun z : SpaceTime d => exteriorCutoffSource K U (fun _ => 0) u z.1 z.2
    let v := fun z => uCut z - w z
    u =ᵐ[volume.restrict (I ×ˢ (B1 \ Ω))] 0 →
    IsWeakSolution s K I E uCut (fun z => f z + F1 z) → IsWeakSolution s K I E w F1 →
    (∀ t x, x ∉ E → w (t, x) = 0) →
    IsWeakSolution s K I E v f ∧ v =ᵐ[volume.restrict (I ×ˢ (BR \ Ω))] 0 := by
  intro R U B1 BR E uCut F1 v hzeroI hcutWeak hw hwPointZero
  have hBRmeas : MeasurableSet BR := Metric.isOpen_ball.measurableSet
  have hzeroBR : u =ᵐ[volume.restrict (I ×ˢ (BR \ Ω))] 0 := by
    have hBRbadSubset : I ×ˢ (BR \ Ω) ⊆ I ×ˢ (B1 \ Ω) := by
      apply Set.prod_mono (subset_rfl : I ⊆ I)
      intro x hx
      exact ⟨Metric.ball_subset_ball (by norm_num [R]) hx.1, hx.2⟩
    exact ae_restrict_of_ae_restrict_of_subset hBRbadSubset hzeroI
  have hsub := publicWeakSolution_sub_sources hcutWeak hw
  have hsourceEq : (fun z : SpaceTime d => (f z + F1 z) - F1 z) = f := by
    funext z
    ring
  have hv : IsWeakSolution s K I E v f :=
    Eq.mp (congrArg (fun q : SpaceTime d → ℝ => IsWeakSolution s K I E v q)
      hsourceEq) hsub
  have hvZero : v =ᵐ[volume.restrict (I ×ˢ (BR \ Ω))] 0 := by
    have hmem : ∀ᵐ z ∂volume.restrict (I ×ˢ (BR \ Ω)),
        z ∈ I ×ˢ (BR \ Ω) :=
      ae_restrict_mem (hImeas.prod (hBRmeas.diff hΩ.measurableSet))
    filter_upwards [hzeroBR, hmem] with z hz hmem
    have hxU : z.2 ∈ U := Metric.ball_subset_ball (by norm_num [R]) hmem.2.1
    have hxE : z.2 ∉ E := fun hx => hmem.2.2 hx.1
    change U.indicator (fun x => u (z.1, x)) z.2 - w z = 0
    simp only [Set.indicator_of_mem hxU, hz, hwPointZero z.1 z.2 hxE,
      Pi.zero_apply, sub_self]
  exact ⟨hv, hvZero⟩

private theorem finiteLpQuantitative_source_restriction {d : ℕ}
    {I Iunit : Set ℝ} {E D1 : Set (Space d)} (q r : ℝ≥0∞) (f : SpaceTime d → ℝ)
    (hIunit : I ⊆ Iunit) (hEmeas : MeasurableSet E) (hED1 : E ⊆ D1)
    (hFmeas : AEStronglyMeasurable f (volume.restrict (I ×ˢ D1))) :
    let SourceUnit := mixedLpNorm q r Iunit D1 f
    SourceUnit < ∞ →
    mixedLpNorm q r I E f < ∞ ∧ mixedLpNorm q r I E f ≤ SourceUnit := by
  intro SourceUnit hf
  have hfI : mixedLpNorm q r I D1 f < ∞ :=
    (mixedLpNorm_mono_time q r hIunit D1 f).trans_lt hf
  have hfRestrict := mixedLpNorm_spatial_mul_restrict_le q r I
    hEmeas hED1 (fun _ : Space d => (1 : ℝ)) measurable_const
    (fun _ _ => by norm_num) f hFmeas
  have hfE : mixedLpNorm q r I E f < ∞ := by
    have hle : mixedLpNorm q r I E f ≤ mixedLpNorm q r I D1 f := by
      simpa only [one_mul] using hfRestrict.2
    exact hle.trans_lt hfI
  have hfEbound : mixedLpNorm q r I E f ≤ SourceUnit := by
    calc
      mixedLpNorm q r I E f ≤ mixedLpNorm q r I D1 f := by
        simpa only [one_mul] using hfRestrict.2
      _ ≤ mixedLpNorm q r Iunit D1 f := mixedLpNorm_mono_time q r hIunit D1 f
      _ = SourceUnit := rfl
  exact ⟨hfE, hfEbound⟩

/-- Quantitative local boundedness on the original third unit cylinder, with
the natural-class unit mixed norm, the actual finite-`Lᵖ` tail, and the original
mixed forcing norm.  The positive constant is chosen before `p`, the domain,
the kernel, and the solution/source fields. -/
theorem publicWeak_finiteLp_tail_unit_third_mixed_bound
    {d : ℕ} (hd : 0 < d) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hds : 2 * s < (d : ℝ)) (q r qprime rprime : ℝ≥0∞)
    [ENNReal.HolderConjugate q qprime] [ENNReal.HolderConjugate r rprime]
    (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hgap : 2 * s * invExponent q + (d : ℝ) * invExponent r < 2 * s)
    (lambda Lambda : ℝ) (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (p : ℝ≥0∞), (2 : ℝ≥0∞) ≤ p →
        ∀ (Ω : Set (Space d)), IsOpen Ω → ∀ (K : Kernel d),
          IsEllipticKernel s lambda Lambda K →
          ∀ (u f : SpaceTime d → ℝ),
            IsWeakSolution s K (Ioo (-1) 0)
              (Ω ∩ Metric.ball 0 (1 : ℝ)) u f →
            u =ᵐ[volume.restrict
              (Ioo (-1) 0 ×ˢ (Metric.ball (0 : Space d) 1 \ Ω))] 0 →
            mixedLpNorm q r (Ioo (-1) 0)
              (Ω ∩ Metric.ball 0 (1 : ℝ)) f < ∞ →
            tailTimeNorm p (Ioo (-1) 0) s (1 / 2 : ℝ) 0 u < ∞ →
            eLpNorm u ∞ (volume.restrict
              (centeredCylinder s (univ : Set (Space d)) 0 0 (1 / 3 : ℝ))) ≤
              ENNReal.ofReal C *
                (mixedLpNorm ∞ 2 (Ioo (-1) 0)
                    (Metric.ball (0 : Space d) 1) u +
                  tailTimeNorm p (Ioo (-1) 0) s (1 / 2 : ℝ) 0 u +
                  mixedLpNorm q r (Ioo (-1) 0)
                    (Ω ∩ Metric.ball (0 : Space d) 1) f) := by
  obtain ⟨Cenergy, hCenergy, hCenergyFamily⟩ :=
    indicatorCutoffSource_zeroData_mixedLp_bound hd hs0 hs1
      hlambda hLambda hlambda
  obtain ⟨Ctail, hCtail, hCtailFamily⟩ :=
    ordinaryTailTimeNorm_top_le_global_mixed_top_two hd hs0
      (show 0 < (1 / 3 : ℝ) by norm_num) (0 : Space d)
  obtain ⟨Cphysical, hCphysical, hCphysicalFamily⟩ :=
    publicWeak_physical_signed_L2_local_bound hd hs0 hs1 hds
      q r qprime rprime hq hr hgap lambda Lambda hlambda hLambda
  have hCphysicalPos : 0 < Cphysical :=
    lt_of_lt_of_le (by norm_num) hCphysical
  let R : ℝ := 6 / 9
  let Cw : ℝ := Real.sqrt Cenergy
  let Csource : ℝ := Lambda * (7 : ℝ) ^ ((d : ℝ) + 2 * s) *
    (2 : ℝ) ^ (2 * s)
  let gamma : ℝ := 2 * s - 2 * s * invExponent q -
    (d : ℝ) * invExponent r
  let Rl2 : ℝ := R ^ (-(d : ℝ) / 2 - s)
  let Rf : ℝ := R ^ gamma
  let Cmass : ℝ := Cphysical * (Rl2 + Ctail)
  let CtailBudget : ℝ := Cphysical * (Rl2 * Cw + Ctail * Cw) + Csource
  let Cforce : ℝ := Cphysical * Rf
  let C : ℝ := Cmass + CtailBudget + Cforce
  have hLambdaPos : 0 < Lambda := lt_of_lt_of_le hlambda hLambda
  have hCw : 0 < Cw := Real.sqrt_pos.2 hCenergy
  have hCsource : 0 < Csource := by
    dsimp [Csource]
    positivity [hLambdaPos]
  have hRl2 : 0 < Rl2 := by
    dsimp [Rl2, R]
    exact Real.rpow_pos_of_pos (by norm_num) _
  have hRf : 0 < Rf := by
    dsimp [Rf, R]
    exact Real.rpow_pos_of_pos (by norm_num) _
  have hCmass : 0 < Cmass := by
    dsimp [Cmass]
    positivity
  have hCtailBudget : 0 < CtailBudget := by
    dsimp [CtailBudget]
    positivity
  have hCforce : 0 < Cforce := by
    dsimp [Cforce]
    positivity
  have hC : 0 < C := by
    dsimp [C]
    positivity
  refine ⟨C, hC, ?_⟩
  intro p hp Ω hΩ K hK u f hu hzero hf htail
  let a : ℝ := -(R ^ (2 * s))
  let b : ℝ := 0
  let I : Set ℝ := Ioo a b
  let Iunit : Set ℝ := Ioo (-1) 0
  let B1 : Set (Space d) := Metric.ball 0 (1 : ℝ)
  let BR : Set (Space d) := Metric.ball 0 R
  let U : Set (Space d) := Metric.ball 0 (7 / 9 : ℝ)
  let D1 : Set (Space d) := Ω ∩ B1
  let E : Set (Space d) := Ω ∩ BR
  let uCut : SpaceTime d → ℝ := fun z => U.indicator (fun x => u (z.1, x)) z.2
  let F1 : SpaceTime d → ℝ := fun z =>
    exteriorCutoffSource K U (fun _ : Space d => (0 : ℝ)) u z.1 z.2
  let Q : Set (SpaceTime d) :=
    centeredCylinder s (univ : Set (Space d)) 0 0 (1 / 3 : ℝ)
  let N : ℝ≥0∞ := mixedLpNorm ∞ 2 Iunit B1 u
  let TailUnit : ℝ≥0∞ := tailTimeNorm p Iunit s (1 / 2 : ℝ) 0 u
  let SourceUnit : ℝ≥0∞ := mixedLpNorm q r Iunit D1 f
  obtain ⟨hR, hRhalf, ha, hlength, hIunit, hIeq⟩ :=
    finiteLpQuantitative_time_restriction hs0
  change R / 2 = (1 / 3 : ℝ) at hRhalf
  change backwardInterval s 0 R = I at hIeq
  change I ⊆ Iunit at hIunit
  have hEopen : IsOpen E := hΩ.inter Metric.isOpen_ball
  have hEmeas : MeasurableSet E := hEopen.measurableSet
  have hED1 : E ⊆ D1 := by
    intro x hx
    exact ⟨hx.1, Metric.ball_subset_ball (by norm_num [R]) hx.2⟩
  have huI : IsWeakSolution s K I D1 u f :=
    IsWeakSolution.restrict_time s K Iunit I D1 u f hu isOpen_Ioo hIunit
  have htailI : tailTimeNorm p I s (1 / 2 : ℝ) 0 u < ∞ := by
    apply lt_of_le_of_lt _ htail
    exact eLpNorm_mono_measure _ (Measure.restrict_mono hIunit le_rfl)
  have htailIle : tailTimeNorm p I s (1 / 2 : ℝ) 0 u ≤ TailUnit := by
    exact eLpNorm_mono_measure _ (Measure.restrict_mono hIunit le_rfl)
  have hTailIReal :
      (tailTimeNorm p I s (1 / 2 : ℝ) 0 u).toReal ≤ TailUnit.toReal :=
    ENNReal.toReal_mono htail.ne htailIle
  obtain ⟨hfE, hfEbound⟩ := finiteLpQuantitative_source_restriction q r f hIunit
    hEmeas hED1 huI.2.2.2.2.1 hf
  obtain ⟨hzeroI, hcutMixedLeN, hNfinite⟩ :=
    finiteLpQuantitative_cut_mass Ω hΩ u hIunit hu.2.2.2.1 hu.2.2.2.2.2.1 hzero
  have hTailNonneg : 0 ≤ TailUnit.toReal := ENNReal.toReal_nonneg
  have hcutWeak : IsWeakSolution s K I E uCut (fun z => f z + F1 z) :=
    IsWeakSolution.exteriorCutoff_indicator_equation hd hs0 hs1 hK hlambda hLambda
      p hp I measure_Ioo_lt_top Ω hΩ u f huI htailI
  have hsourceAux := hCenergyFamily p hp Ω hΩ a b ha hlength K hK
    Lambda hLambda K hK u f huI htailI
  obtain ⟨w, h, data⟩ := hsourceAux
  obtain ⟨hw, hwPointZero, _, _, hsections, _, _, _, hsectionEnergyBound,
      _, hwSupBound⟩ := data
  have hwMixedBound := finiteLpQuantitative_correction_mass hEopen hCenergy
    ENNReal.toReal_nonneg hTailIReal w h hsections hwPointZero hw.2.2.2.1 hsectionEnergyBound
  let v : SpaceTime d → ℝ := fun z => uCut z - w z
  obtain ⟨hv, hvZero⟩ := finiteLpQuantitative_residual hΩ measurableSet_Ioo K u f w
    hzeroI hcutWeak hw hwPointZero
  have hvMixedBound : mixedLpNorm ∞ 2 I univ v ≤
      mixedLpNorm ∞ 2 I univ uCut + mixedLpNorm ∞ 2 I univ w :=
    mixedLpNorm_sub_le ∞ 2 le_top (by norm_num) I univ
      hcutWeak.2.2.2.1 hw.2.2.2.1
  have hvMixedBound' : mixedLpNorm ∞ 2 I univ v ≤
      N + ENNReal.ofReal (Cw * TailUnit.toReal) :=
    hvMixedBound.trans (add_le_add hcutMixedLeN hwMixedBound)
  let Tphysical := Ctail * (N.toReal + Cw * TailUnit.toReal)
  obtain ⟨hTphysical, hvMixedFinite, hvMixedReal, hvHeight⟩ :=
    finiteLpQuantitative_residual_tail (R := R) v N TailUnit hCw hCtail hNfinite hvMixedBound'
      (fun hfin => by rw [hRhalf]; exact hCtailFamily I v hv.2.2.2.1 hfin)
  have hQmeas : MeasurableSet Q := by
    dsimp [Q, centeredCylinder, backwardInterval]
    exact measurableSet_Ioo.prod
      (MeasurableSet.univ.inter Metric.isOpen_ball.measurableSet)
  have hQinR : Q ⊆ centeredCylinder s (univ : Set (Space d)) 0 0 R :=
    centeredCylinder_mono hs0 (by norm_num) (by norm_num [R])
  have hRinGlobal : centeredCylinder s (univ : Set (Space d)) 0 0 R ⊆
      I ×ˢ (univ : Set (Space d)) := by
    rw [centeredCylinder, hIeq]
    exact Set.prod_mono Subset.rfl (subset_univ _)
  have hQglobal : Q ⊆ I ×ˢ (univ : Set (Space d)) := by
    exact hQinR.trans hRinGlobal
  have hQunitGlobal : Q ⊆ Iunit ×ˢ (univ : Set (Space d)) := by
    intro z hz
    have hz' := hQglobal hz
    exact ⟨hIunit hz'.1, hz'.2⟩
  have hIvolume : volume I ≤ 1 := by
    rw [show I = Ioo a 0 by rfl, Real.volume_Ioo]
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hlength
  have hlocalL2 := finiteLpQuantitative_local_l2 v hv.2.2.2.1 hRinGlobal hIvolume
  have hlocalL2Real :
      (eLpNorm v 2 (volume.restrict (centeredCylinder s univ 0 0 R))).toReal ≤
        N.toReal + Cw * TailUnit.toReal :=
    (ENNReal.toReal_mono hvMixedFinite.ne hlocalL2).trans hvMixedReal
  have hlocalSourceReal : (mixedLpNorm q r I E f).toReal ≤ SourceUnit.toReal :=
    ENNReal.toReal_mono hf.ne hfEbound
  have hbound := hCphysicalFamily Ω hΩ K hK 0 0 R hR v f
    (by rw [hIeq]; exact hv) (by rw [hIeq]; exact hvZero)
    Tphysical hTphysical (by rw [hIeq]; exact hfE)
    (by rw [hIeq]; exact hvHeight)
  let BV : ℝ := Cphysical * (Rl2 *
      (eLpNorm v 2 (volume.restrict
        (centeredCylinder s univ 0 0 R))).toReal + Tphysical +
      Rf * (mixedLpNorm q r I E f).toReal)
  have hvBound : ∀ᵐ z ∂volume.restrict Q, |v z| ≤ BV := by
    rw [hRhalf] at hbound
    simpa only [hIeq, Q, BV, Rl2, Rf, gamma, E] using hbound
  have hwBound := finiteLpQuantitative_correction_sup hp ha hlength hCsource
    ENNReal.toReal_nonneg hTailNonneg hTailIReal w Q hQglobal
    (by simpa [I, a, b, Csource] using hwSupBound.2)
  have hsumEq : (fun z => v z + w z) =ᵐ[volume.restrict Q] u := by
    filter_upwards [ae_restrict_mem hQmeas] with z hz
    have hxThird : z.2 ∈ Metric.ball (0 : Space d) (1 / 3 : ℝ) := hz.2.2
    have hxU : z.2 ∈ U := Metric.ball_subset_ball (by norm_num) hxThird
    change uCut z - w z + w z = u z
    rw [sub_add_cancel]
    exact Set.indicator_of_mem hxU _
  have hfinalReal := finiteLpQuantitative_scalar_budget hCphysicalPos hCtail hCw hCsource
    hRl2 hRf ENNReal.toReal_nonneg hTailNonneg ENNReal.toReal_nonneg hlocalL2Real hlocalSourceReal
  exact finiteLpQuantitative_join_bound hC hNfinite htail hf Q u v w
    (hu.2.2.2.1.mono_measure (Measure.restrict_mono hQunitGlobal le_rfl))
    hvBound hwBound hsumEq hfinalReal

end MathLeanDirichletHeatKernelBounds.Internal.Interior
