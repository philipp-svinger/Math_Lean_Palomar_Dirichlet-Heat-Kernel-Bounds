/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.KernelScaling
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.WeakSolutionTransport
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.BufferedTailSplit
public import MathLeanDirichletHeatKernelBounds.Internal.Interior.AffineTailAE
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Actual original-PDE producer for the normalized half-radius extended
tail, with the constants fixed before the solution and kernel. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open MeasureTheory Metric Set
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ENNReal

/-- The original normalized weak equation, original local joint AE bound, and
finite original extended infinity tail produce the actual extended half-tail.
The constant depends only on `d` and `s`, and is selected before `K` and `u`.
-/
theorem publicWeak_normalized_half_tail
    {d : ℕ} (_hd : 0 < d) {s : ℝ} (hs : 0 < s) (hs1 : s < 1) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {K : Kernel d} {u : SpaceTime d → ℝ},
        IsWeakSolution s K (Ioo (-1 : ℝ) 0)
          (ball (0 : Space d) 2) u (fun _ => 0) →
        tailTimeNorm ∞ (Ioo (-1 : ℝ) 0) s 1 (0 : Space d) u < ∞ →
        (∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict
          (Ioo (-1 : ℝ) 0 ×ˢ ball (0 : Space d) 2), |u z| ≤ 1) →
        tailTimeNorm ∞ (Ioo (-1 : ℝ) 0) s (1 / 2) (0 : Space d) u ≤
            ENNReal.ofReal
              (C * (1 +
                (tailTimeNorm ∞ (Ioo (-1 : ℝ) 0) s 1
                  (0 : Space d) u).toReal)) ∧
          tailTimeNorm ∞ (Ioo (-1 : ℝ) 0) s (1 / 2) (0 : Space d) u < ∞ := by
  let I : Set ℝ := Ioo (-1 : ℝ) 0
  let B : Set (Space d) := ball (0 : Space d) 1
  let μI : Measure ℝ := volume.restrict I
  let mENN : ℝ≥0∞ := (volume : Measure (Space d)) B
  let A0 : ℝ := (1 / 2 : ℝ) ^ (-(d : ℝ))
  let C : ℝ := 1 + A0 * mENN.toReal + (1 / 2 : ℝ) ^ (2 * s)
  have hmfin : mENN < ∞ := by
    dsimp [mENN, B]
    exact measure_ball_lt_top
  have hmReal : ENNReal.ofReal mENN.toReal = mENN :=
    ENNReal.ofReal_toReal hmfin.ne
  have hA0 : 0 < A0 := by
    dsimp [A0]
    exact Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 2) _
  have hmRealNonneg : 0 ≤ mENN.toReal := ENNReal.toReal_nonneg
  have hFarReal : 0 < (1 / 2 : ℝ) ^ (2 * s) :=
    Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 2) _
  have hNearReal : 0 ≤ A0 * mENN.toReal := mul_nonneg hA0.le hmRealNonneg
  have hC : 0 < C := by
    dsimp [C]
    linarith [hNearReal, hFarReal]
  refine ⟨C, hC, ?_⟩
  intro K u hu htail hlocal
  let Sorig : ℝ≥0∞ := tailTimeNorm ∞ I s 1 (0 : Space d) u
  let Acoef : ℝ≥0∞ := ENNReal.ofReal A0
  let B0 : ℝ :=
    (1 / 2 : ℝ) ^ (2 * s) *
      (((1 : ℝ) - 0) / 1) ^ (-((d : ℝ) + 2 * s)) *
      (1 : ℝ) ^ (-2 * s)
  let Bcoef : ℝ≥0∞ := ENNReal.ofReal B0
  let cNear : ℝ := A0 * mENN.toReal
  let cFar : ℝ := (1 / 2 : ℝ) ^ (2 * s)
  have hB0 : B0 = cFar := by
    simp [B0, cFar]
  have hB0nonneg : 0 ≤ B0 := by
    rw [hB0]
    exact hFarReal.le
  have hcNear : 0 ≤ cNear := hNearReal
  have hcFar : 0 ≤ cFar := hFarReal.le
  have hCform : C = 1 + cNear + cFar := by
    dsimp [C, cNear, cFar]
  have huMeas : AEStronglyMeasurable u
      ((volume : Measure (SpaceTime d)).restrict
        (I ×ˢ (Set.univ : Set (Space d)))) :=
    hu.2.2.2.1
  let uModel : SpaceTime d → ℝ := huMeas.mk u
  have huModelMeas : Measurable uModel := huMeas.measurable_mk
  have huModelEq :
      u =ᵐ[(volume : Measure (SpaceTime d)).restrict
        (I ×ˢ (Set.univ : Set (Space d)))] uModel :=
    huMeas.ae_eq_mk
  have hlocalB :
      ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict (I ×ˢ B),
        |u z| ≤ 1 :=
    ae_restrict_of_ae_restrict_of_subset
      (Set.prod_mono (Subset.rfl : I ⊆ I)
        (ball_subset_ball (by norm_num : (1 : ℝ) ≤ 2))) hlocal
  have huModelB :
      u =ᵐ[(volume : Measure (SpaceTime d)).restrict (I ×ˢ B)] uModel :=
    ae_restrict_of_ae_restrict_of_subset
      (Set.prod_mono (Subset.rfl : I ⊆ I) (Set.subset_univ B)) huModelEq
  have hlocalModel :
      ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict (I ×ˢ B),
        |uModel z| ≤ 1 := by
    filter_upwards [hlocalB, huModelB] with z hz heq
    rw [← heq]
    exact hz
  have hlocalProd :
      ∀ᵐ z ∂((volume : Measure ℝ).restrict I).prod
        ((volume : Measure (Space d)).restrict B), |uModel z| ≤ 1 := by
    rw [← spacetime_restrict_eq_prod I B]
    exact hlocalModel
  let : IsFiniteMeasure ((volume : Measure ℝ).restrict I) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure ((volume : Measure (Space d)).restrict B) :=
    isFiniteMeasure_restrict.mpr hmfin.ne
  have hlocalSlices := Measure.ae_ae_of_ae_prod hlocalProd
  let M : ℝ → ℝ≥0∞ := fun t =>
    ∫⁻ y in B, ENNReal.ofReal |uModel (t, y)|
  have hMbound : ∀ᵐ t ∂μI, M t ≤ mENN := by
    filter_upwards [hlocalSlices] with t hsec
    calc
      M t ≤ ∫⁻ y in B, (1 : ℝ≥0∞) := by
        apply lintegral_mono_ae
        filter_upwards [hsec] with y hy
        simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hy
      _ = mENN := by simp [mENN, B]
  have huSlices := ae_slices_of_ae_spacetime_restrict
    (I := I) (D := (Set.univ : Set (Space d))) huModelEq
  have huSliceEq : ∀ᵐ t ∂μI,
      (fun y : Space d => u (t, y)) =ᵐ[volume]
        (fun y : Space d => uModel (t, y)) := by
    filter_upwards [huSlices] with t ht
    simpa only [Measure.restrict_univ, Filter.EventuallyEq] using ht
  let Tsmall : ℝ → ℝ≥0∞ := fun t => tail s (1 / 2) 0 uModel t
  let Tlarge : ℝ → ℝ≥0∞ := fun t => tail s 1 0 uModel t
  have hsmallAE :
      (fun t => tail s (1 / 2) 0 u t) =ᵐ[μI] Tsmall := by
    filter_upwards [huSliceEq] with t ht
    exact tail_congr_ae s (1 / 2) 0 t ht
  have hlargeAE :
      (fun t => tail s 1 0 u t) =ᵐ[μI] Tlarge := by
    filter_upwards [huSliceEq] with t ht
    exact tail_congr_ae s 1 0 t ht
  have hlargeNorm : eLpNorm Tlarge ∞ μI = Sorig := by
    change eLpNorm Tlarge ∞ μI =
      eLpNorm (fun t => tail s 1 0 u t) ∞ μI
    exact (eLpNorm_congr_ae hlargeAE).symm
  have hTsmallMeas : Measurable Tsmall :=
    measurable_tail_time s (1 / 2) 0 huModelMeas
  have hTlargeMeas : Measurable Tlarge :=
    measurable_tail_time s 1 0 huModelMeas
  have hTsmallStrong : AEStronglyMeasurable Tsmall μI :=
    hTsmallMeas.aestronglyMeasurable
  have hTlargeStrong : AEStronglyMeasurable Tlarge μI :=
    hTlargeMeas.aestronglyMeasurable
  have hsmallStrong : AEStronglyMeasurable
      (fun t => tail s (1 / 2) 0 u t) μI :=
    hTsmallStrong.congr hsmallAE.symm
  have hlargeEssSup : eLpNormEssSup Tlarge μI = Sorig := by
    calc
      eLpNormEssSup Tlarge μI = eLpNorm Tlarge ∞ μI :=
        (eLpNorm_exponent_top hTlargeStrong).symm
      _ = Sorig := hlargeNorm
  have hTlargeBound : ∀ᵐ t ∂μI, Tlarge t ≤ Sorig := by
    filter_upwards [ae_le_eLpNormEssSup (f := Tlarge) (μ := μI)] with t ht
    rw [hlargeEssSup] at ht
    simpa only [eNorm_eq_self] using ht
  have hsplit (t : ℝ) :
      Tsmall t ≤ Acoef * M t + Bcoef * Tlarge t := by
    simpa only [Tsmall, Tlarge, M, Acoef, Bcoef, A0, B0] using
      (tail_le_buffered_center_split_add_ball_mass
        s (1 / 2) 1 0 1 hs
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num)
        (0 : Space d) 0 (by norm_num)
        uModel t)
  let G : ℝ≥0∞ := Acoef * mENN + Bcoef * Sorig
  have hpoint : ∀ᵐ t ∂μI, Tsmall t ≤ G := by
    filter_upwards [hMbound, hTlargeBound] with t hM hlarge
    exact (hsplit t).trans
      (add_le_add (mul_le_mul_right hM Acoef)
        (mul_le_mul_right hlarge Bcoef))
  have hpointActual : ∀ᵐ t ∂μI, tail s (1 / 2) 0 u t ≤ G := by
    filter_upwards [hsmallAE, hpoint] with t heq hbound
    rw [heq]
    exact hbound
  have hnormSmall : eLpNorm (fun t => tail s (1 / 2) 0 u t) ∞ μI ≤ G := by
    rw [eLpNorm_exponent_top hsmallStrong]
    apply eLpNormEssSup_le_of_ae_eNorm_bound
    simpa only [eNorm_eq_self] using hpointActual
  have hAvol : Acoef * mENN = ENNReal.ofReal cNear := by
    change ENNReal.ofReal A0 * mENN = ENNReal.ofReal (A0 * mENN.toReal)
    rw [ENNReal.ofReal_mul hA0.le]
    exact congrArg (fun z => ENNReal.ofReal A0 * z) hmReal.symm
  have hBtail :
      Bcoef * Sorig = ENNReal.ofReal (cFar * Sorig.toReal) := by
    change ENNReal.ofReal B0 * Sorig =
      ENNReal.ofReal (cFar * Sorig.toReal)
    rw [hB0]
    rw [ENNReal.ofReal_mul hcFar, ENNReal.ofReal_toReal htail.ne]
  have hGeq :
      G = ENNReal.ofReal (cNear + cFar * Sorig.toReal) := by
    dsimp [G]
    rw [hAvol, hBtail,
      ← ENNReal.ofReal_add hcNear (mul_nonneg hcFar ENNReal.toReal_nonneg)]
  have hSnonneg : 0 ≤ Sorig.toReal := ENNReal.toReal_nonneg
  have hreal :
      cNear + cFar * Sorig.toReal ≤ C * (1 + Sorig.toReal) := by
    rw [hCform]
    nlinarith only [hcNear, hcFar, hSnonneg, mul_nonneg hcNear hSnonneg]
  have hGbound : G ≤ ENNReal.ofReal (C * (1 + Sorig.toReal)) := by
    rw [hGeq]
    exact ENNReal.ofReal_le_ofReal hreal
  have hsmallBound :
      tailTimeNorm ∞ I s (1 / 2) 0 u ≤
        ENNReal.ofReal (C * (1 + Sorig.toReal)) := by
    change eLpNorm (fun t => tail s (1 / 2) 0 u t) ∞ μI ≤ _
    exact hnormSmall.trans hGbound
  have hsmallFinite : tailTimeNorm ∞ I s (1 / 2) 0 u < ∞ :=
    hsmallBound.trans_lt ENNReal.ofReal_lt_top
  constructor
  · simpa only [I, Sorig] using hsmallBound
  · simpa only [I, Sorig] using hsmallFinite

end MathLeanDirichletHeatKernelBounds.Internal.Interior
