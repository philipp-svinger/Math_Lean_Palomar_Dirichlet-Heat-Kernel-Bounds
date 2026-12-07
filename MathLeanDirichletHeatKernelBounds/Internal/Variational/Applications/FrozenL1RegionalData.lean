/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications.FrozenLocalL1Height
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Estimates.BallCutoffCaccioppoliTimeTail
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications.InteriorShiftedData
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.WeakSolutionTransport
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.ParabolicChangeOfVariables

import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.MixedNormRestriction

/-! The two near-field inputs in the physical frozen-correction estimate
are derived from the original (L^1) data at radius (8R). -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications

open MeasureTheory Set Metric Filter
open scoped ENNReal

/-- Restricted mixed source norms decrease on both factors. The source
itself only needs a.e. strong measurability on the larger cylinder. -/
theorem frozen_mixed_source_norm_mono
    {d : ℕ} (q r : ℝ≥0∞) {I J : Set ℝ} {D E : Set (Space d)}
    (hIJ : I ⊆ J) (hDE : D ⊆ E) {f : SpaceTime d → ℝ}
    (hf : AEStronglyMeasurable f (volume.restrict (J ×ˢ E))) :
    mixedLpNorm q r I D f ≤ mixedLpNorm q r J E f :=
  mixedLpNorm_mono_of_aestronglyMeasurable q r hIJ hDE hf

private theorem frozen_ballCylinder_l2_of_local_height
    {d : ℕ} (hd : 0 < d) (s t₀ : ℝ) (x₀ : Space d) {R H : ℝ}
    (hR : 0 < R) (u : SpaceTime d → ℝ)
    (hu : AEStronglyMeasurable u (volume.restrict (backwardInterval s t₀ R ×ˢ ball x₀ R)))
    (huH : ∀ᵐ z ∂volume.restrict (backwardInterval s t₀ R ×ˢ ball x₀ R), |u z| ≤ H) :
    eLpNorm u 2 (volume.restrict (backwardInterval s t₀ R ×ˢ ball x₀ R)) ≤
      ENNReal.ofReal (((volume : Measure (Space d)).real (ball 0 1)) ^ (1 / 2 : ℝ) *
        R ^ ((d : ℝ) / 2 + s) * H) := by
  let V := (volume : Measure (Space d)).real (ball 0 1)
  let μ : Measure (SpaceTime d) := volume.restrict (backwardInterval s t₀ R ×ˢ ball x₀ R)
  have hV : 0 < V := unit_ball_volume_real_pos hd
  have hQ : μ univ = ENNReal.ofReal (R ^ ((d : ℝ) + 2 * s) * V) := by
    dsimp only [μ]
    rw [Measure.restrict_apply_univ, ← (show centeredCylinder s (univ : Set (Space d)) t₀ x₀ R =
      backwardInterval s t₀ R ×ˢ ball x₀ R by simp [centeredCylinder]),
      centeredCylinder_volume hd t₀ x₀ R s hR,
      ← ENNReal.ofReal_toReal (measure_ball_lt_top (μ := (volume : Measure (Space d)))
        (x := 0) (r := 1)).ne, ← ENNReal.ofReal_mul (Real.rpow_nonneg hR.le _)]
    rfl
  refine (eLpNorm_le_of_ae_bound (p := 2) hu
    (by simpa only [Real.norm_eq_abs] using huH)).trans_eq ?_
  rw [hQ, show (2 : ℝ≥0∞).toReal⁻¹ = (1 / 2 : ℝ) by norm_num,
    ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (Real.rpow_nonneg hR.le _) hV.le) (by norm_num),
    ← ENNReal.ofReal_mul (Real.rpow_nonneg (mul_nonneg (Real.rpow_nonneg hR.le _) hV.le) _)]
  congr 1
  rw [Real.mul_rpow (Real.rpow_nonneg hR.le _) hV.le, ← Real.rpow_mul hR.le]
  have hexp : ((d : ℝ) + 2 * s) * (1 / 2) = (d : ℝ) / 2 + s := by ring
  rw [hexp]
  ring

private theorem frozen_l1_regional_scale_budget {R s m k V H B X F : ℝ}
    (hR : 0 < R) (hfX : R ^ (2 * s - k) * F ≤ X) :
    let W := (4 : ℝ) ^ (m / 2) * (V ^ (1 / 2 : ℝ) * H + B) +
      (4 : ℝ) ^ (m / 2 + 2 * s - k)
    (4 * R) ^ (-s) * (V ^ (1 / 2 : ℝ) * (4 * R) ^ (m / 2 + s) * (H * X)) +
      (4 * R) ^ (m / 2) * (B * X) +
      (4 * R) ^ (m / 2 + 2 * s - k) * F ≤ W * R ^ (m / 2) * X := by
  intro W
  have hscale : (4 * R) ^ (-s) * (4 * R) ^ (m / 2 + s) = (4 * R) ^ (m / 2) := by
    rw [← Real.rpow_add (show 0 < 4 * R by positivity)]
    congr 1
    ring
  have hscale' : R ^ (m / 2 + 2 * s - k) =
      R ^ (m / 2) * R ^ (2 * s - k) := by
    rw [← Real.rpow_add hR]
    congr 1
    ring
  have hp₄ : 0 ≤ (4 : ℝ) ^ (m / 2 + 2 * s - k) := by positivity
  calc
    _ = (4 * R) ^ (m / 2) * ((V ^ (1 / 2 : ℝ) * H + B) * X) +
        (4 * R) ^ (m / 2 + 2 * s - k) * F := by
      nlinarith only [congrArg (fun a => a * (V ^ (1 / 2 : ℝ) * H * X)) hscale]
    _ ≤ _ := by
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) hR.le,
        Real.mul_rpow (z := m / 2 + 2 * s - k) (by norm_num : (0 : ℝ) ≤ 4) hR.le, hscale']
      dsimp only [W]
      nlinarith only [mul_le_mul_of_nonneg_left hfX
        (mul_nonneg hp₄ (Real.rpow_nonneg hR.le (m / 2)))]

/-- Local boundedness at (4R) and Caccioppoli at (2R) give the original
regional energy and the moving-mean modified tail at radius (R).
The constants precede the solution, source and cylinder. -/
theorem frozen_l1_regional_data_exists
    {d : ℕ} (hd : 0 < d) {s σ lambda Lambda : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hσ : 0 ≤ σ) (hσs : σ < 2 * s) (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda)
    {q r : ℝ≥0∞} (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hgap : 2 * s * invExponent q + (d : ℝ) * invExponent r < 2 * s) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (Ω : Set (Space d)), IsOpen Ω →
      ∀ K : Kernel d, IsEllipticKernel s lambda Lambda K →
      ∀ (t₀ : ℝ) (x₀ : Space d), x₀ ∈ ball (0 : Space d) (1 / 2) →
      ∀ (R : ℝ), 0 < R →
      ∀ (u f : SpaceTime d → ℝ) (T S : ℝ), 0 ≤ T → 0 ≤ S →
      let I₈ := backwardInterval s t₀ (8 * R)
      let I := backwardInterval s t₀ R
      let B₈ := ball x₀ (8 * R)
      let B₂ := ball x₀ (2 * R)
      let D₈ := Ω ∩ B₈
      let F := (mixedLpNorm q r I₈ D₈ f).toReal
      let M := (eLpNorm u 1 (volume.restrict (I₈ ×ˢ B₈))).toReal
      let k := (d : ℝ) * invExponent r + 2 * s * invExponent q
      let X := R ^ (-(d : ℝ) - 2 * s) * M + T + R ^ (2 * s) * S + R ^ (2 * s - k) * F
      IsWeakSolution s K I₈ D₈ u f →
      u =ᵐ[volume.restrict (I₈ ×ˢ (B₈ \ Ω))] 0 →
      mixedLpNorm q r I₈ D₈ f < ∞ →
      (∀ᵐ t ∂volume.restrict I₈, modifiedTail s σ (ball 0 1) (4 * R) x₀ u t ≤ ENNReal.ofReal T) →
      (∀ᵐ t ∂volume.restrict I₈, tail s 1 0 u t ≤ ENNReal.ofReal S) →
        (∫⁻ t in I, fractionalEnergy s B₂ B₂ (fun x => u (t, x))) ^ (1 / 2 : ℝ) ≤
          ENNReal.ofReal (C * R ^ ((d : ℝ) / 2) * X) ∧
        (∀ᵐ t ∂volume.restrict I, modifiedTail s σ (ball 0 1) R x₀
          (fun z => u z - (⨍ y in ball x₀ R, u (z.1, y) ∂volume)) t ≤ ENNReal.ofReal (C * X)) ∧
        (∫ t in I, (modifiedTail s σ (ball 0 1) R x₀
          (fun z => u z - (⨍ y in ball x₀ R, u (z.1, y) ∂volume)) t).toReal ^ 2) ≤
          R ^ (2 * s) * (C * X) ^ 2 := by
  obtain ⟨H, hH, hHeight⟩ := frozen_parent_local_l1_height_exists
    hd hs hs₁ hds hσ hlambda hLambda hq hr hgap
  obtain ⟨C₀, hC₀, hCacc⟩ := Variational.publicWeak_mixed_ballCutoff_caccioppoli_inftyTail
    hd hs hs₁ hds lambda Lambda hlambda hLambda hq hr hgap
  let k := (d : ℝ) * invExponent r + 2 * s * invExponent q
  let V := (volume : Measure (Space d)).real (ball 0 1)
  let Cm := (4 : ℝ) ^ d * V + (d : ℝ) * V / (2 * (s - σ / 2))
  let Ct := (4 : ℝ) ^ (2 * s) * (2 : ℝ) ^ ((d : ℝ) + 2 * s)
  let B := 1 + Ct + (2 : ℝ) ^ d * V * H
  let W := (4 : ℝ) ^ ((d : ℝ) / 2) * (V ^ (1 / 2 : ℝ) * H + B) +
    (4 : ℝ) ^ ((d : ℝ) / 2 + 2 * s - k)
  let C := 1 + Cm * H + C₀ * W
  have hsσ : 0 < s - σ / 2 := by linarith
  have hV : 0 < V := unit_ball_volume_real_pos hd
  have hCm : 0 ≤ Cm := by dsimp only [Cm]; positivity
  have hCt : 0 ≤ Ct := by dsimp only [Ct]; positivity
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hW : 0 ≤ W := by dsimp only [W]; positivity
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro Ω hΩ K hK t₀ x₀ hx₀ R hR u f T S hT hS I₈ I B₈ B₂ D₈ F M k' X
    hweak hzero hsource hmodified horigin
  let I₄ := backwardInterval s t₀ (4 * R)
  let I₂ := backwardInterval s t₀ (2 * R)
  let B₄ := ball x₀ (4 * R)
  let D₄ := Ω ∩ B₄
  let J₄ := volume.restrict (I₄ ×ˢ B₄)
  have hI48 : I₄ ⊆ I₈ := backwardInterval_subset
    (sub_le_sub_left (radius_two_mul_s_mono hs (by positivity) (by linarith : 4 * R ≤ 8 * R)) t₀)
    le_rfl
  have hIR4 : I ⊆ I₄ := backwardInterval_subset
    (sub_le_sub_left (radius_two_mul_s_mono hs hR (by linarith : R ≤ 4 * R)) t₀) le_rfl
  have hIR2 : I ⊆ I₂ := backwardInterval_subset
    (sub_le_sub_left (radius_two_mul_s_mono hs hR (by linarith : R ≤ 2 * R)) t₀) le_rfl
  have hB48 : B₄ ⊆ B₈ := ball_subset_ball (by linarith)
  have hD48 : D₄ ⊆ D₈ := inter_subset_inter_right _ hB48
  have hu8 : AEStronglyMeasurable u (volume.restrict (I₈ ×ˢ univ)) := hweak.2.2.2.1
  have hf8 : AEStronglyMeasurable f (volume.restrict (I₈ ×ˢ D₈)) := hweak.2.2.2.2.1
  have hu4 : AEStronglyMeasurable u J₄ :=
    hu8.mono_measure (Measure.restrict_mono_set _ (prod_mono hI48 (subset_univ _)))
  obtain ⟨hTail₄, hHt⟩ := hHeight Ω hΩ K hK t₀ x₀ hx₀ R hR u f T S hT hS
    hweak hzero hsource hmodified horigin
  have hF : 0 ≤ F := ENNReal.toReal_nonneg
  have hM : 0 ≤ M := ENNReal.toReal_nonneg
  have hX : 0 ≤ X := by dsimp only [X]; positivity
  have hHX : 0 ≤ H * X := mul_nonneg hH.le hX
  have hU2 := frozen_ballCylinder_l2_of_local_height hd s t₀ x₀
    (show 0 < 4 * R by positivity) u hu4 hHt
  have hSlices : ∀ᵐ t ∂volume.restrict I₄,
      ∀ᵐ x ∂volume.restrict B₄, |u (t, x)| ≤ H * X :=
    ae_slices_of_ae_spacetime_restrict hHt
  have htail4 : ∀ᵐ t ∂volume.restrict I₄, tail s (4 * R) x₀ u t ≤
      ENNReal.ofReal (T + Ct * R ^ (2 * s) * S) :=
    ae_restrict_of_ae_restrict_of_subset hI48 hTail₄
  have htail2 : ∀ᵐ t ∂volume.restrict I₄, tail s (2 * R) x₀ u t ≤ ENNReal.ofReal (B * X) := by
    filter_upwards [hSlices, htail4] with t ht hfar
    have h := tail_le_parent_tail_add_local_height hd hs
      (show 0 < 2 * R by positivity) (show 0 < 4 * R by positivity)
      (show 2 * R ≤ 4 * R by linarith) x₀ u t (H * X) hHX ht
    rw [show 4 * R / (2 * R) = 2 by field_simp [hR.ne']; norm_num] at h
    refine h.trans ((add_le_add hfar le_rfl).trans ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hXT : T ≤ X := by
      dsimp only [X]
      linarith [show 0 ≤ R ^ (-(d : ℝ) - 2 * s) * M by positivity,
        show 0 ≤ R ^ (2 * s) * S by positivity, show 0 ≤ R ^ (2 * s - k') * F by positivity]
    have hXS : R ^ (2 * s) * S ≤ X := by
      dsimp only [X]
      linarith [show 0 ≤ R ^ (-(d : ℝ) - 2 * s) * M by positivity,
        show 0 ≤ R ^ (2 * s - k') * F by positivity]
    dsimp only [B]
    nlinarith only [hXT, mul_le_mul_of_nonneg_left hXS hCt]
  have hweak4 : IsWeakSolution s K I₄ D₄ u f :=
    IsWeakSolution.restrict s K I₈ I₄ D₈ D₄ u f hweak isOpen_Ioo hI48
      (hΩ.inter isOpen_ball) hD48
  have hz4 : u =ᵐ[volume.restrict (I₄ ×ˢ (B₄ \ Ω))] 0 :=
    ae_restrict_of_ae_restrict_of_subset (prod_mono hI48 (sdiff_subset_sdiff_left hB48)) hzero
  have hF4 : mixedLpNorm q r I₄ D₄ f ≤ ENNReal.ofReal F := by
    rw [ENNReal.ofReal_toReal hsource.ne]
    exact frozen_mixed_source_norm_mono q r hI48 hD48 hf8
  let v := hu8.mk u
  have hRep : ∀ᵐ t ∂volume.restrict I₈, (fun x => u (t, x)) =ᵐ[volume] (fun x => v (t, x)) := by
    simpa only [Measure.restrict_univ, Filter.EventuallyEq] using
      ae_slices_of_ae_spacetime_restrict hu8.ae_eq_mk
  have hTailNorm := ordinaryTailTimeNorm_top_le_of_ae s (2 * R) I₄ x₀ u
    (hu8.mono_measure (Measure.restrict_mono_set _ (prod_mono_left hI48))) _ htail2
  have hreg : (∫⁻ t in I, fractionalEnergy s B₂ B₂ (fun x => u (t, x))) ^ (1 / 2 : ℝ) ≤
      ENNReal.ofReal (C * R ^ ((d : ℝ) / 2) * X) := by
    have hbase := hCacc t₀ x₀ (4 * R) (by positivity) Ω hΩ K hK u f hweak4 hz4
    have hnormBase : (∫⁻ t in I₂, fractionalEnergy s B₂ B₂ (fun x => u (t, x))) ^ (1 / 2 : ℝ) ≤
        ENNReal.ofReal C₀ *
          (ENNReal.ofReal ((4 * R) ^ (-s)) * eLpNorm u 2 J₄ +
            ENNReal.ofReal ((4 * R) ^ ((d : ℝ) / 2)) * tailTimeNorm ∞ I₄ s (2 * R) x₀ u +
            ENNReal.ofReal ((4 * R) ^ ((d : ℝ) / 2 + 2 * s - k)) * mixedLpNorm q r I₄ D₄ f) := by
      calc
        _ ≤ mixedLpNorm ∞ 2 I₂ B₂ u +
            ENNReal.rpow (∫⁻ t in I₂, fractionalEnergy s B₂ B₂ (fun x => u (t, x))) (1 / 2) :=
          le_add_of_nonneg_left bot_le
        _ ≤ _ := by
          simpa only [show 4 * R / 2 = 2 * R by ring, I₂, B₂, I₄, B₄, D₄, J₄, backwardInterval, k,
            sub_add_eq_sub_sub] using hbase
    have hlocalTime : (∫⁻ t in I, fractionalEnergy s B₂ B₂ (fun x => u (t, x))) ^
        (1 / 2 : ℝ) ≤ (∫⁻ t in I₂, fractionalEnergy s B₂ B₂ (fun x => u (t, x))) ^
        (1 / 2 : ℝ) :=
      ENNReal.rpow_le_rpow (lintegral_mono_set hIR2) (by norm_num)
    refine hlocalTime.trans (hnormBase.trans ?_)
    refine (mul_le_mul_of_nonneg_left (add_le_add (add_le_add
      (mul_le_mul_of_nonneg_left hU2 bot_le) (mul_le_mul_of_nonneg_left hTailNorm bot_le))
      (mul_le_mul_of_nonneg_left hF4 bot_le)) bot_le).trans ?_
    rw [← ENNReal.ofReal_mul (show 0 ≤ (4 * R) ^ (-s) by positivity),
      ← ENNReal.ofReal_mul (show 0 ≤ (4 * R) ^ ((d : ℝ) / 2) by positivity),
      ← ENNReal.ofReal_mul (show 0 ≤ (4 * R) ^ ((d : ℝ) / 2 + 2 * s - k) by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity)
        (by positivity),
      ← ENNReal.ofReal_mul hC₀.le]
    apply ENNReal.ofReal_le_ofReal
    have hfX : R ^ (2 * s - k) * F ≤ X := by
      dsimp only [X]
      linarith [show 0 ≤ R ^ (-(d : ℝ) - 2 * s) * M by positivity,
        show 0 ≤ R ^ (2 * s) * S by positivity]
    have hlin := frozen_l1_regional_scale_budget (m := (d : ℝ)) (V := V)
      (H := H) (B := B) hR hfX
    have hCW : C₀ * W ≤ C := le_add_of_nonneg_left
      (add_nonneg zero_le_one (mul_nonneg hCm hH.le))
    exact (mul_le_mul_of_nonneg_left hlin hC₀.le).trans (by
      have h := mul_le_mul_of_nonneg_right hCW
        (mul_nonneg (Real.rpow_nonneg hR.le ((d : ℝ) / 2)) hX)
      nlinarith only [h])
  refine ⟨hreg, ?_⟩
  let G : ℝ → ℝ≥0∞ := fun t => modifiedTail s σ (ball 0 1) R x₀
    (fun z => u z - (⨍ y in ball x₀ R, u (z.1, y) ∂volume)) t
  have hMtail : ∀ᵐ t ∂volume.restrict I, G t ≤ ENNReal.ofReal (C * X) := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hIR4 hSlices,
      ae_restrict_of_ae_restrict_of_subset (hIR4.trans hI48) hRep,
      ae_restrict_of_ae_restrict_of_subset (hIR4.trans hI48) hmodified] with t ht htu hmt
    have hmeas : AEMeasurable (fun x => u (t, x)) volume :=
      ((hu8.measurable_mk.comp (Measurable.prodMk measurable_const
        measurable_id)).aemeasurable).congr
        htu.symm
    have h := modifiedTail_moving_ball_mean_le_parent_tail_add_height hd hσs hR
      (show 0 < 4 * R by positivity) (show R ≤ 4 * R by linarith) x₀ (ball 0 1)
      measurableSet_ball u t (H * X) hHX hmeas ht
    rw [show 4 * R / R = 4 by field_simp [hR.ne']] at h
    refine h.trans ((add_le_add hmt le_rfl).trans ?_)
    rw [← ENNReal.ofReal_add hT (mul_nonneg hCm hHX)]
    apply ENNReal.ofReal_le_ofReal
    have hXT : T ≤ X := by
      dsimp only [X]
      linarith [show 0 ≤ R ^ (-(d : ℝ) - 2 * s) * M by positivity,
        show 0 ≤ R ^ (2 * s) * S by positivity, show 0 ≤ R ^ (2 * s - k') * F by positivity]
    dsimp only [C]
    nlinarith only [hXT, show 0 ≤ C₀ * W * X by positivity]
  refine ⟨hMtail, ?_⟩
  have hb : ∀ᵐ t ∂volume.restrict I, (G t).toReal ^ 2 ≤ (C * X) ^ 2 := by
    filter_upwards [hMtail] with t ht
    have htR := ENNReal.toReal_mono ENNReal.ofReal_ne_top ht
    rw [ENNReal.toReal_ofReal (mul_nonneg hC.le hX)] at htR
    exact pow_le_pow_left₀ ENNReal.toReal_nonneg htR _
  have hInt := integral_mono_of_nonneg (μ := volume.restrict I)
    (Eventually.of_forall fun t : ℝ => sq_nonneg (G t).toReal)
    (integrableOn_const (measure_Ioo_lt_top.ne : (volume : Measure ℝ) I ≠ ∞)) hb
  refine hInt.trans_eq ?_
  rw [integral_const, smul_eq_mul, measureReal_restrict_apply_univ, Measure.real_def]
  dsimp only [I, backwardInterval]
  rw [Real.volume_Ioo, show t₀ - (t₀ - R ^ (2 * s)) = R ^ (2 * s) by ring,
    ENNReal.toReal_ofReal (Real.rpow_nonneg hR.le _)]

end MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications
