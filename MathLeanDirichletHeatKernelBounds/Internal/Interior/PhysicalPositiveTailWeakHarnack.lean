/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Interior.UnitPositiveTailWeakHarnack
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.KernelScaling
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.NormScaling
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.WeakSolutionTransport
import MathLeanDirichletHeatKernelBounds.Internal.Interior.AffineTailAE
import MathLeanDirichletHeatKernelBounds.Internal.Interior.PublicTailRelocation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Actual physical transport of the original positive-tail component.
The time-L1 tail carries exactly the parabolic time factor R^(2s). -/

public section
noncomputable section
namespace MathLeanDirichletHeatKernelBounds.Internal.Interior
open MeasureTheory Set Metric
open MathLeanDirichletHeatKernelBounds.Internal
open MathLeanDirichletHeatKernelBounds.Internal.Variational
open scoped ENNReal

private theorem extended_one_norm_eq_real_integral
    {X : Type*} [MeasurableSpace X] (μ : Measure X) (F : X → ℝ≥0∞)
    (hF : eLpNorm F 1 μ < ∞) :
    Integrable (fun x => (F x).toReal) μ ∧
      eLpNorm F 1 μ = ENNReal.ofReal (∫ x, (F x).toReal ∂μ) := by
  have hr : eLpNorm (fun x => (F x).toReal) 1 μ = eLpNorm F 1 μ :=
    eLpNorm_toReal_of_lt_top μ 1 (by norm_num) F hF
  have hmem : MemLp (fun x => (F x).toReal) 1 μ := by
    rw [memLp_iff_eLpNorm_of_ne_zero (p := 1) (by norm_num)]
    rw [hr]
    exact hF
  have hi : Integrable (fun x => (F x).toReal) μ := memLp_one_iff_integrable.mp hmem
  refine ⟨hi, ?_⟩
  rw [← hr]
  calc
    _ = ENNReal.ofReal ((eLpNorm (fun x => (F x).toReal) 1 μ).toReal) :=
      (ENNReal.ofReal_toReal hmem.eLpNorm_ne_top).symm
    _ = ENNReal.ofReal (∫ x, (F x).toReal ∂μ) := by
      congr 1
      rw [toReal_eLpNorm, lpNorm_one_eq_integral_norm hi.aestronglyMeasurable]
      apply integral_congr_ae
      filter_upwards [] with x
      rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]

/-- The positive original time-L1 tail on a physical buffered past interval
is bounded by almost every later value. The constant precedes all physical
geometry, kernels, solutions and original extended tail exponents. -/
theorem publicWeak_physical_positive_tail_weak_harnack_exists
    {d : ℕ} (hd : 0 < d) {s lambda Lambda : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1)
    (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (t₀ : ℝ) (x₀ : Space d) (R : ℝ), 0 < R →
      ∀ K : Kernel d, IsEllipticKernel s lambda Lambda K →
      ∀ u : SpaceTime d → ℝ,
      IsWeakSolution s K (Ioo (t₀ - R ^ (2 * s)) (t₀ + R ^ (2 * s)))
        (ball x₀ (16 * R / 7)) u 0 →
      ∀ pTail : ℝ≥0∞, 2 ≤ pTail →
      tailTimeNorm pTail (Ioo (t₀ - R ^ (2 * s)) (t₀ + R ^ (2 * s)))
        s (8 * R / 7) x₀ u < ∞ →
      (∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict
        (Ioo (t₀ - R ^ (2 * s)) (t₀ + R ^ (2 * s)) ×ˢ univ), 0 ≤ u z) →
      let J := Ioo (t₀ + R ^ (2 * s) * (-11 / 16))
        (t₀ + R ^ (2 * s) * (-5 / 16))
      let Q := Ioo (t₀ + R ^ (2 * s) * (3 / 8))
        (t₀ + R ^ (2 * s) * (5 / 8)) ×ˢ ball x₀ (R / 8)
      tailTimeNorm 1 J s (R / 8) x₀ u < ∞ ∧
      ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict Q,
        tailTimeNorm 1 J s (R / 8) x₀ u ≤
          ENNReal.ofReal (C * R ^ (2 * s) * u z) := by
  obtain ⟨C, hC, hunit⟩ :=
    publicWeak_unit_positive_tail_weak_harnack_exists hd hs0 hs1 hlambda hLambda
  refine ⟨C, hC, ?_⟩
  intro t₀ x₀ R hR K hK u hu pTail hpTail htail hu0
  dsimp only
  let Rpow : ℝ := R ^ (2 * s)
  let I : Set ℝ := Ioo (t₀ - Rpow) (t₀ + Rpow)
  let B : Set (Space d) := ball x₀ (16 * R / 7)
  let Iunit : Set ℝ := Ioo (-1) 1
  let Bunit : Set (Space d) := ball 0 (16 / 7)
  let Junit : Set ℝ := Ioo (-11 / 16) (-5 / 16)
  let Qunit : Set (SpaceTime d) := Ioo (3 / 8) (5 / 8) ×ˢ ball 0 (1 / 8)
  let Jphysical : Set ℝ := Ioo (t₀ + Rpow * (-11 / 16)) (t₀ + Rpow * (-5 / 16))
  let Qphysical : Set (SpaceTime d) :=
    Ioo (t₀ + Rpow * (3 / 8)) (t₀ + Rpow * (5 / 8)) ×ˢ ball x₀ (R / 8)
  let O : Space d ≃ₗᵢ[ℝ] Space d := LinearIsometryEquiv.refl ℝ (Space d)
  let T := timeAffine t₀ R s hR
  let S := spatialAffine x₀ R hR O
  let P := spacetimeAffine t₀ x₀ R s hR O
  let uUnit : SpaceTime d → ℝ := fun z => u (P z)
  let fZero : SpaceTime d → ℝ := fun _ => 0
  have hRpow : 0 < Rpow := Real.rpow_pos_of_pos hR _
  have htime (a b : ℝ) :
      T ⁻¹' Ioo (t₀ + Rpow * a) (t₀ + Rpow * b) = Ioo a b := by
    change timeAffine t₀ R s hR ⁻¹' _ = _
    rw [timeAffine_preimage_Ioo]
    have heq (c : ℝ) : (timeAffine t₀ R s hR).symm (t₀ + Rpow * c) = c := by
      rw [timeAffine_symm_apply]
      dsimp only [Rpow]
      field_simp [hRpow.ne']
      ring
    rw [heq, heq]
  have hIpre : T ⁻¹' I = Iunit := by
    have heq : I = Ioo (t₀ + Rpow * (-1)) (t₀ + Rpow * 1) := by
      simp only [I, mul_neg_one, mul_one, sub_eq_add_neg]
    rw [heq]
    exact htime (-1) 1
  have hJpre : T ⁻¹' Jphysical = Junit := htime _ _
  have hcenter : spatialAffine x₀ R hR O (0 : Space d) = x₀ := by
    simp [O, spatialAffine_apply]
  have hball (r : ℝ) : S ⁻¹' ball x₀ (R * r) = ball (0 : Space d) r := by
    have h := spatialAffine_preimage_ball x₀ R hR O (0 : Space d) r
    rw [hcenter] at h
    exact h
  have hBpre : S ⁻¹' B = Bunit := by
    simpa only [B, Bunit, show R * (16 / 7) = 16 * R / 7 by ring] using hball (16 / 7)
  have hpreProd (J : Set ℝ) (D : Set (Space d)) :
      P ⁻¹' (J ×ˢ D) = (T ⁻¹' J) ×ˢ (S ⁻¹' D) := by
    ext z
    rfl
  have hpreParent : P ⁻¹' (I ×ˢ (univ : Set (Space d))) = Iunit ×ˢ univ := by
    rw [hpreProd, hIpre]
    simp
  have hQpre : P ⁻¹' Qphysical = Qunit := by
    change P ⁻¹' (Ioo (t₀ + Rpow * (3 / 8)) (t₀ + Rpow * (5 / 8)) ×ˢ ball x₀ (R / 8)) = _
    rw [hpreProd, htime]
    have hb : S ⁻¹' ball x₀ (R / 8) = ball (0 : Space d) (1 / 8) := by
      simpa only [mul_one_div] using hball (1 / 8)
    rw [hb]
  have hrescaled := IsWeakSolution.rescale hd s hs0 K I B u fZero hu
    t₀ x₀ R 1 hR (by norm_num) O
  have hUnitWeak : IsWeakSolution s (rescaleKernel K s t₀ x₀ R hR O)
      Iunit Bunit uUnit (fun _ => 0) := by
    change IsWeakSolution s (rescaleKernel K s t₀ x₀ R hR O)
      (T ⁻¹' I) (S ⁻¹' B) (fun z => (1 : ℝ)⁻¹ * u (P z))
      (fun z => (R ^ (2 * s) / 1) * fZero (P z)) at hrescaled
    rw [hIpre, hBpre] at hrescaled
    simpa only [uUnit, fZero, inv_one, one_mul, div_one, Pi.zero_apply, mul_zero] using hrescaled
  have hKunit := IsEllipticKernel.rescale hK t₀ x₀ R hR O
  have hum : AEStronglyMeasurable u (volume.restrict (I ×ˢ (univ : Set (Space d)))) :=
    hu.2.2.2.1
  let um := hum.mk u
  have humMeas : Measurable um := hum.measurable_mk
  have huAe : u =ᵐ[volume.restrict (I ×ˢ (univ : Set (Space d)))] um := hum.ae_eq_mk
  have htailScale := (tailTimeNorm_spacetimeAffine_of_ae_eq_measurable
    hd hs0 pTail I measurableSet_Ioo u um huAe humMeas t₀ x₀ R hR O 0 (8 / 7)
      (by norm_num)).2
  have htailUnitEq : tailTimeNorm pTail Iunit s (8 / 7) 0 uUnit =
      ENNReal.ofReal (R ^ (-(2 * s) * invExponent pTail)) *
        tailTimeNorm pTail I s (8 * R / 7) x₀ u := by
    change tailTimeNorm pTail (T ⁻¹' I) s (8 / 7) 0 uUnit = _ at htailScale
    rw [hIpre] at htailScale
    simpa only [hcenter, show R * (8 / 7) = 8 * R / 7 by ring] using htailScale
  have htailUnit : tailTimeNorm pTail Iunit s (8 / 7) 0 uUnit < ∞ := by
    rw [htailUnitEq]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top htail
  have hnonnegUnit : ∀ᵐ z ∂volume.restrict (Iunit ×ˢ (univ : Set (Space d))), 0 ≤ uUnit z := by
    have h := spacetimeAffine_ae_pull t₀ x₀ R s hR O (I ×ˢ (univ : Set (Space d))) hu0
    rw [hpreParent] at h
    exact h
  obtain ⟨hunitInt, hunitBound⟩ := hunit _ hKunit uUnit hUnitWeak pTail hpTail htailUnit hnonnegUnit
  have hp1 : (1 : ℝ≥0∞) ≤ pTail := (by norm_num : (1 : ℝ≥0∞) ≤ 2).trans hpTail
  have hunitRelocated : tailTimeNorm pTail Iunit s (1 / 8) 0 uUnit < ∞ := by
    apply publicWeak_physical_ordinaryTailTimeNorm_lt_top hd hs0 (0 : Space d)
      (16 / 7) (by norm_num) _ uUnit 0 hUnitWeak pTail hp1
      (by simpa only [show (16 / 7 : ℝ) / 2 = 8 / 7 by norm_num] using htailUnit)
      0 (1 / 8) (by norm_num)
  let : IsFiniteMeasure (volume.restrict Iunit) := isFiniteMeasure_restrict.mpr
    measure_Ioo_lt_top.ne
  have hunitLp : MemLp (fun t => tail s (1 / 8) 0 uUnit t) pTail (volume.restrict Iunit) :=
    (memLp_iff_eLpNorm_of_ne_zero (zero_lt_one.trans_le hp1).ne').2 hunitRelocated
  have hJI : Junit ⊆ Iunit := by
    intro t ht
    constructor <;> dsimp only [Junit, Iunit] at * <;> linarith only [ht.1, ht.2]
  have hunitOne : tailTimeNorm 1 Junit s (1 / 8) 0 uUnit < ∞ :=
    ((hunitLp.mono_exponent hp1).mono_measure (Measure.restrict_mono hJI le_rfl)).eLpNorm_lt_top
  have hnormInt : tailTimeNorm 1 Junit s (1 / 8) 0 uUnit =
      ENNReal.ofReal (∫ t in Junit, (tail s (1 / 8) 0 uUnit t).toReal) :=
    (extended_one_norm_eq_real_integral _ _ hunitOne).2
  have hJphysI : Jphysical ⊆ I := by
    intro t ht
    have hleft : t₀ - Rpow < t₀ + Rpow * (-11 / 16) := by nlinarith only [hRpow]
    have hright : t₀ + Rpow * (-5 / 16) < t₀ + Rpow := by nlinarith only [hRpow]
    exact ⟨hleft.trans ht.1, ht.2.trans hright⟩
  have huAeJ : u =ᵐ[volume.restrict (Jphysical ×ˢ (univ : Set (Space d)))] um :=
    ae_restrict_of_ae_restrict_of_subset (Set.prod_mono hJphysI Subset.rfl) huAe
  have htailOneScale := (tailTimeNorm_spacetimeAffine_of_ae_eq_measurable
    hd hs0 1 Jphysical measurableSet_Ioo u um huAeJ humMeas t₀ x₀ R hR O
      0 (1 / 8) (by norm_num)).2
  have hscale : tailTimeNorm 1 Junit s (1 / 8) 0 uUnit =
      ENNReal.ofReal (R ^ (-2 * s)) * tailTimeNorm 1 Jphysical s (R / 8) x₀ u := by
    change tailTimeNorm 1 (T ⁻¹' Jphysical) s (1 / 8) 0 uUnit = _ at htailOneScale
    rw [hJpre] at htailOneScale
    simpa only [hcenter, show R * (1 / 8) = R / 8 by ring,
      show invExponent 1 = (1 : ℝ) by norm_num [invExponent], mul_one,
      show -(2 * s) = -2 * s by ring] using htailOneScale
  have hcancel : ENNReal.ofReal Rpow * ENNReal.ofReal (R ^ (-2 * s)) = 1 := by
    rw [← ENNReal.ofReal_mul hRpow.le]
    change ENNReal.ofReal (R ^ (2 * s) * R ^ (-2 * s)) = 1
    rw [← Real.rpow_add hR]
    norm_num
  have hback : tailTimeNorm 1 Jphysical s (R / 8) x₀ u =
      ENNReal.ofReal Rpow * tailTimeNorm 1 Junit s (1 / 8) 0 uUnit := by
    rw [hscale, ← mul_assoc, hcancel, one_mul]
  refine ⟨?_, ?_⟩
  · rw [hback]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hunitOne
  · have hpreBound : ∀ᵐ w ∂volume.restrict (P ⁻¹' Qphysical),
        tailTimeNorm 1 Junit s (1 / 8) 0 uUnit ≤ ENNReal.ofReal (C * uUnit w) := by
      rw [hQpre]
      filter_upwards [hunitBound] with w hw
      rw [hnormInt]
      exact ENNReal.ofReal_le_ofReal hw
    have hpush := spacetimeAffine_ae_push t₀ x₀ R s hR O Qphysical hpreBound
    filter_upwards [hpush] with z hz
    have hzUnit : tailTimeNorm 1 Junit s (1 / 8) 0 uUnit ≤ ENNReal.ofReal (C * u z) := by
      simpa only [uUnit, P, Homeomorph.apply_symm_apply] using hz
    rw [hback]
    calc
      ENNReal.ofReal Rpow * tailTimeNorm 1 Junit s (1 / 8) 0 uUnit ≤
          ENNReal.ofReal Rpow * ENNReal.ofReal (C * u z) :=
        mul_le_mul_of_nonneg_left hzUnit (show 0 ≤ ENNReal.ofReal Rpow from bot_le)
      _ = ENNReal.ofReal (C * R ^ (2 * s) * u z) := by
        rw [← ENNReal.ofReal_mul hRpow.le]
        congr 1
        dsimp only [Rpow]
        ring

end MathLeanDirichletHeatKernelBounds.Internal.Interior
