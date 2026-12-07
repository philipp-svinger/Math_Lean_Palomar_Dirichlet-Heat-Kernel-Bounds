/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Interior.TranslationSignedPowerQuantitativeEnergy
public import MathLeanDirichletHeatKernelBounds.Internal.Interior.CutoffSignedPowerTranslationGain
public import MathLeanDirichletHeatKernelBounds.Internal.Interior.CenteredTimeCutoff
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications.FrozenMorreyTailData
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! Actual PDE translation second-difference gain, combining the fixed-cutoff
quantitative signed-power energy with the generic spatial cutoff gain. This is
the finite-moment leaf preceding the later supremum/Besov iteration. -/

public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open MeasureTheory Set Metric Filter
open MathLeanDirichletHeatKernelBounds.Internal
open MathLeanDirichletHeatKernelBounds.Internal.Variational
open scoped ENNReal NNReal Topology

private theorem translationSecondDifference_spacetimeShiftPreserving
    {d : ℕ} (I : Set ℝ) (a : Space d) :
    MeasurePreserving (fun z : SpaceTime d => (z.1, z.2 + a))
      ((volume : Measure (SpaceTime d)).restrict (I ×ˢ Set.univ))
      ((volume : Measure (SpaceTime d)).restrict (I ×ˢ Set.univ)) := by
  rw [spacetime_restrict_eq_prod, Measure.restrict_univ]
  exact (MeasurePreserving.id (volume.restrict I)).prod
    (measurePreserving_add_right (volume : Measure (Space d)) a)

private theorem translationSecondDifference_energySection_aemeasurable
    {d : ℕ} (s : ℝ) (I : Set ℝ) (f : SpaceTime d → ℝ)
    (hf : AEStronglyMeasurable f
      ((volume : Measure (SpaceTime d)).restrict (I ×ˢ Set.univ))) :
    AEMeasurable
      (fun t => fractionalEnergy s Set.univ Set.univ (fun x => f (t, x)))
      (volume.restrict I) := by
  let fm : SpaceTime d → ℝ := hf.mk f
  have hfm : Measurable fm := hf.measurable_mk
  have hsections : ∀ᵐ t ∂volume.restrict I,
      (fun x => f (t, x)) =ᵐ[volume] (fun x => fm (t, x)) := by
    simpa only [Measure.restrict_univ, Filter.EventuallyEq] using
      ae_slices_of_ae_spacetime_restrict (D := Set.univ) hf.ae_eq_mk
  have hmodel : Measurable (fun t =>
      fractionalEnergy s Set.univ Set.univ (fun x => fm (t, x))) := by
    unfold fractionalEnergy
    have hintegrand : Measurable
        (fun z : ℝ × Space d × Space d =>
          ENNReal.ofReal ((fm (z.1, z.2.1) - fm (z.1, z.2.2)) ^ 2 /
            ‖z.2.1 - z.2.2‖ ^ ((d : ℝ) + 2 * s))) := by
      fun_prop
    exact hintegrand.lintegral_prod_right
  apply hmodel.aemeasurable.congr
  filter_upwards [hsections] with t ht
  exact fractionalEnergy_congr_ae s Set.univ Set.univ ht.symm

private theorem translationSecondDifference_realMoment_eq_normPower
    {α : Type*} [MeasurableSpace α] (μ : Measure α) (q : ℝ) (hq : 0 < q)
    (f : α → ℝ) (hf : AEStronglyMeasurable f μ) :
    (eLpNorm f (ENNReal.ofReal q) μ) ^ q =
      ∫⁻ x, ENNReal.ofReal (|f x| ^ q) ∂μ := by
  let qNN : NNReal := ⟨q, hq.le⟩
  have hqNN : qNN ≠ 0 := by
    change (⟨q, hq.le⟩ : NNReal) ≠ 0
    simp [hq.ne']
  have hqReal : (qNN : ℝ) = q := rfl
  rw [ENNReal.ofReal_eq_coe_nnreal hq.le]
  have h := eLpNorm_nnreal_pow_eq_lintegral (p := qNN) hqNN hf
  convert h using 1
  · rw [hqReal]
    rfl
  · apply lintegral_congr
    intro x
    simp only [Real.eNorm_eq_ofReal_abs,
      show (qNN : ℝ) = q from rfl,
      ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq.le]

private theorem translation_energy_on_plateau_le
    {J I : Set ℝ} (hJ : MeasurableSet J) (hJI : J ⊆ I)
    {ζ : ℝ → ℝ} (hζ : ∀ t ∈ J, ζ t = 1)
    {F : ℝ → ℝ≥0∞} (hF : ∀ᵐ t ∂volume.restrict I, F t < ∞) :
    (∫⁻ t in J, ENNReal.ofReal (F t).toReal) ≤
      ∫⁻ t in I, ENNReal.ofReal (ζ t ^ 2) * F t := by
  calc
    _ = ∫⁻ t in J, ENNReal.ofReal (ζ t ^ 2) * F t := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hJI hF, ae_restrict_mem hJ]
        with t ht hmem
      rw [ENNReal.ofReal_toReal ht.ne, hζ t hmem]
      simp
    _ ≤ _ := lintegral_mono_set hJI

private theorem translation_joint_moment_le
    {d : ℕ} {I : Set ℝ} {B : Set (Space d)} {g : SpaceTime d → ℝ≥0∞}
    (hg : AEMeasurable g (volume.restrict (I ×ˢ B)))
    {F : ℝ → ℝ≥0∞} {c : ℝ} (hc : 0 ≤ c)
    (hsection : ∀ᵐ t ∂volume.restrict I,
      (∫⁻ x in B, g (t, x)) ≤ ENNReal.ofReal (c * (F t).toReal)) :
    (∫⁻ z in I ×ˢ B, g z) ≤ ENNReal.ofReal c * (∫⁻ t in I, ENNReal.ofReal (F t).toReal) := by
  rw [spacetime_restrict_eq_prod I B] at hg ⊢
  rw [lintegral_prod _ hg]
  calc
    _ ≤ ∫⁻ t in I, ENNReal.ofReal (c * (F t).toReal) := lintegral_mono_ae hsection
    _ = _ := by
      simp_rw [ENNReal.ofReal_mul hc]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

/-- The original normalized weak solution produces a finite actual joint
`L^(p+1)` spatial second difference. For each `p`, its constant is selected
before the kernel, solution, or shifts. -/
theorem publicWeak_translation_second_difference_gain
    {d : ℕ} (hd : 0 < d) {s lambda Lambda : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hlambda : 0 < lambda)
    (hLambda : lambda ≤ Lambda) :
    ∀ (p : ℝ), 2 ≤ p →
    ∃ C : ℝ, 0 < C ∧
      ∀ {K : Kernel d}, IsEllipticKernel s lambda Lambda K →
      ∀ {u : SpaceTime d → ℝ},
        IsWeakSolution s K (Ioo (-1 : ℝ) 0) (ball 0 2) u 0 →
        (∀ (t : ℝ) (x y a : Space d), K t (x + a) (y + a) = K t x y) →
        tailTimeNorm ∞ (Ioo (-1 : ℝ) 0) s 1 0 u < ∞ →
        (∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict
          (Ioo (-1 : ℝ) 0 ×ˢ ball (0 : Space d) 2), |u z| ≤ 1) →
        ∀ (h : Space d), ‖h‖ ≤ (1 : ℝ) / 8 →
        ∀ (ξ : Space d), ‖ξ‖ ≤ (1 : ℝ) / 16 →
        let I : Set ℝ := Ioo (-1 : ℝ) 0
        let Iinner : Set ℝ := Ioo (-(1 / 2 : ℝ)) 0
        let B : Set (Space d) := ball (0 : Space d) (1 / 16 : ℝ)
        let w : SpaceTime d → ℝ := fun z => u (z.1, z.2 + h) - u z
        let D : SpaceTime d → ℝ := fun z => w (z.1, z.2 + ξ) - w z
        MemLp D (ENNReal.ofReal (p + 1))
          ((volume : Measure (SpaceTime d)).restrict (Iinner ×ˢ B)) ∧
        (eLpNorm D (ENNReal.ofReal (p + 1))
          ((volume : Measure (SpaceTime d)).restrict (Iinner ×ˢ B))) ^ (p + 1) ≤
          ENNReal.ofReal (C * ‖ξ‖ ^ (2 * s) *
            (1 + (tailTimeNorm ∞ I s 1 0 u).toReal) *
            (∫ t in I, ∫ x in ball (0 : Space d) (1 / 2), |w (t, x)| ^ p)) := by
  obtain ⟨Ccut, hCcut, hcutoff⟩ := exists_centered_time_cutoff
  obtain ⟨CE, hCE, henergy⟩ :=
    publicWeak_translation_signed_power_quantitative_energy hd hs0 hs1 hlambda hLambda
  intro p hp
  obtain ⟨CT, hCT, htranslation⟩ :=
    cutoff_signed_power_translation_gain_exists hd hs0 hs1 p (by linarith only [hp])
  let L : ℝ := 4 * Ccut
  let C : ℝ := CE * CT * (p + 1) * (1 + L)
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro K hK u hu htrans htail hlocal h hh ξ hξ
  let I : Set ℝ := Ioo (-1 : ℝ) 0
  let Iinner : Set ℝ := Ioo (-(1 / 2 : ℝ)) 0
  let B : Set (Space d) := ball (0 : Space d) (1 / 16 : ℝ)
  let w : SpaceTime d → ℝ := fun z => u (z.1, z.2 + h) - u z
  let D : SpaceTime d → ℝ := fun z => w (z.1, z.2 + ξ) - w z
  let eta : Space d → ℝ := ballCutoff (0 : Space d) (1 / 4) (by norm_num)
  let f : SpaceTime d → ℝ := fun z =>
    eta z.2 * (|w z| ^ ((p - 1) / 2) * w z)
  let F : ℝ → ℝ≥0∞ := fun t =>
    fractionalEnergy s Set.univ Set.univ (fun x => f (t, x))
  let ν : Measure ℝ := volume.restrict I
  let μx : Measure (Space d) := volume.restrict B
  let μtarget : Measure (SpaceTime d) := volume.restrict (Iinner ×ˢ B)
  obtain ⟨ζ, hζsmooth, hζrange, hζone, hζzero, hζderiv⟩ :=
    hcutoff 0 (1 / 2) (3 / 4) (by norm_num) (by norm_num)
  have hζC1 : ContDiff ℝ 1 ζ := hζsmooth.of_le (by norm_num)
  have hζstart : ζ (-1) = 0 := hζzero _ (by norm_num)
  have hζdI (t : ℝ) (_ht : t ∈ Icc (-1 : ℝ) 0) : |deriv ζ t| ≤ L := by
    have hscale : Ccut / ((3 / 4 : ℝ) - 1 / 2) = L := by dsimp [L]; ring
    exact hscale ▸ hζderiv t
  have hζplateau (t : ℝ) (ht : t ∈ Iinner) : ζ t = 1 := by
    apply hζone
    simpa only [zero_sub, zero_add] using
      (show t ∈ Icc (-(1 / 2 : ℝ)) (1 / 2) from ⟨ht.1.le, ht.2.le.trans (by norm_num)⟩)
  obtain ⟨hfL2, hFHs, hFfinite, hWFfinite, _hFInt, _hWFInt,
      _hMInt, _henergyReal, henergyENN⟩ :=
    henergy hK hu htrans htail hlocal h hh p hp ζ hζC1 hζstart (fun t _ => hζrange t) L hL hζdI
  have hWeakAESM : AEStronglyMeasurable w
      ((volume : Measure (SpaceTime d)).restrict (I ×ˢ Set.univ)) := by
    have huAESM := hu.2.2.2.1
    exact (huAESM.comp_measurePreserving
      (translationSecondDifference_spacetimeShiftPreserving I h)).sub huAESM
  have hDAESM : AEStronglyMeasurable D
      ((volume : Measure (SpaceTime d)).restrict (I ×ˢ Set.univ)) := by
    exact (hWeakAESM.comp_measurePreserving
      (translationSecondDifference_spacetimeShiftPreserving I ξ)).sub hWeakAESM
  have hWsectionAESM :=
    (Variational.Applications.ae_aemeasurable_spatial_section I w hWeakAESM).mono
      fun _ ht => ht.aestronglyMeasurable
  have hFmeas : AEMeasurable F ν := by
    exact translationSecondDifference_energySection_aemeasurable s I f
      hfL2.aestronglyMeasurable
  have hFfiniteAE : ∀ᵐ t ∂ν, F t < ∞ := ae_lt_top' hFmeas hFfinite.ne
  have hinnerSub : Iinner ⊆ I := Ioo_subset_Ioo (by norm_num) le_rfl
  have hFinner := (translation_energy_on_plateau_le measurableSet_Ioo hinnerSub
    hζplateau hFfiniteAE).trans henergyENN
  let q : ℝ := p + 1
  have hq : 0 < q := by dsimp [q]; linarith only [hp]
  have hmomentSections : ∀ᵐ t ∂ν,
      (∫⁻ x in B, ENNReal.ofReal (|D (t, x)| ^ q)) ≤
        ENNReal.ofReal (CT * ‖ξ‖ ^ (2 * s) * (F t).toReal) := by
    filter_upwards [hWsectionAESM, hFHs] with t htW htHs
    have hVpHs : MemHs s (fun x => eta x *
        (|w (t, x)| ^ ((p - 1) / 2) * w (t, x))) := by
      simpa only [f, eta, w] using htHs
    obtain ⟨hdeltaLp, hdeltaBound⟩ :=
      htranslation (fun x => w (t, x)) htW hVpHs ξ hξ
    have hdeltaAESM : AEStronglyMeasurable
        (fun x => w (t, x + ξ) - w (t, x)) μx :=
      hdeltaLp.aestronglyMeasurable
    have hdeltaMoment := translationSecondDifference_realMoment_eq_normPower
      μx q hq (fun x => w (t, x + ξ) - w (t, x)) hdeltaAESM
    calc
      _ = (eLpNorm (fun x => w (t, x + ξ) - w (t, x))
          (ENNReal.ofReal (p + 1)) μx) ^ (p + 1) := by
        simpa only [q, μx, D] using hdeltaMoment.symm
      _ ≤ ENNReal.ofReal (CT * ‖ξ‖ ^ (2 * s) * (F t).toReal) := by
        simpa only [q, μx, D] using hdeltaBound
  have hmomentSectionsInner : ∀ᵐ t ∂(volume : Measure ℝ).restrict Iinner,
      (∫⁻ x in B, ENNReal.ofReal (|D (t, x)| ^ q)) ≤
        ENNReal.ofReal (CT * ‖ξ‖ ^ (2 * s) * (F t).toReal) :=
    ae_restrict_of_ae_restrict_of_subset hinnerSub hmomentSections
  have hDlocal : AEStronglyMeasurable D μtarget := hDAESM.mono_measure
    (Measure.restrict_mono (Set.prod_mono hinnerSub (subset_univ B)) le_rfl)
  have hmomentAEM : AEMeasurable (fun z : SpaceTime d => ENNReal.ofReal (|D z| ^ q)) μtarget :=
    ((continuous_abs.rpow_const (fun _ => Or.inr hq.le)).measurable.comp_aemeasurable
      hDlocal.aemeasurable).ennreal_ofReal
  let cξ : ℝ := CT * ‖ξ‖ ^ (2 * s)
  have hcξ : 0 ≤ cξ := mul_nonneg hCT.le (Real.rpow_nonneg (norm_nonneg _) _)
  have hproductMoment := translation_joint_moment_le hmomentAEM hcξ hmomentSectionsInner
  have hfinal :
      (∫⁻ z in Iinner ×ˢ B, ENNReal.ofReal (|D z| ^ q)) ≤
        ENNReal.ofReal (C * ‖ξ‖ ^ (2 * s) *
          (1 + (tailTimeNorm ∞ I s 1 0 u).toReal) *
          (∫ t in I, ∫ x in ball (0 : Space d) (1 / 2),
            |w (t, x)| ^ p)) := by
    calc
      _ ≤ ENNReal.ofReal cξ * (∫⁻ t in Iinner, ENNReal.ofReal (F t).toReal) := hproductMoment
      _ ≤ ENNReal.ofReal cξ * ENNReal.ofReal
          (CE * (p + 1) *
            (1 + (tailTimeNorm ∞ I s 1 0 u).toReal) * (1 + L) *
            (∫ t in I, ∫ x in ball (0 : Space d) (1 / 2),
              |w (t, x)| ^ p)) :=
        mul_le_mul_of_nonneg_left hFinner bot_le
      _ = ENNReal.ofReal (cξ *
          (CE * (p + 1) *
            (1 + (tailTimeNorm ∞ I s 1 0 u).toReal) * (1 + L) *
            (∫ t in I, ∫ x in ball (0 : Space d) (1 / 2),
              |w (t, x)| ^ p))) := (ENNReal.ofReal_mul hcξ).symm
      _ = _ := by
        dsimp [cξ, C, L]
        ring_nf
  have hjointMomentFinite :
      (∫⁻ z in Iinner ×ˢ B, ENNReal.ofReal (|D z| ^ q)) < ∞ := by
    exact lt_of_le_of_lt hfinal ENNReal.ofReal_lt_top
  have hqZero : ENNReal.ofReal q ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hq
  have hqTop : ENNReal.ofReal q ≠ ∞ := ENNReal.ofReal_ne_top
  have hDnormTop : eLpNorm D (ENNReal.ofReal q) μtarget < ∞ := by
    apply (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top
      (p := ENNReal.ofReal q) (μ := μtarget) hqZero hqTop hDlocal).2
    rw [ENNReal.toReal_ofReal hq.le]
    have hmomentEq :
        (∫⁻ z in Iinner ×ˢ B, ‖D z‖ₑ ^ q) =
          ∫⁻ z in Iinner ×ˢ B, ENNReal.ofReal (|D z| ^ q) := by
      apply lintegral_congr
      intro z
      simp only [Real.eNorm_eq_ofReal_abs,
        ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq.le]
    rw [hmomentEq]
    exact hjointMomentFinite
  have hDmem : MemLp D (ENNReal.ofReal q) μtarget :=
      (memLp_iff_eLpNorm_of_ne_zero (ENNReal.ofReal_ne_zero_iff.mpr hq)).2 hDnormTop
  have hDnormPower := translationSecondDifference_realMoment_eq_normPower
    μtarget q hq D hDlocal
  refine ⟨hDmem, ?_⟩
  rw [hDnormPower]
  simpa only [q, μtarget] using hfinal

end MathLeanDirichletHeatKernelBounds.Internal.Interior
