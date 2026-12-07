/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.StationaryMassTailExcess
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.Cylinders
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.FixedDomainStationaryAlmostS
import MathLeanDirichletHeatKernelBounds.Internal.Interior.ActualLpInterpolation
import MathLeanDirichletHeatKernelBounds.Internal.Interior.PhysicalL1LocalBound

/-! Signed stationary interior boundedness for the original measurable
weak profile, including profiles shifted by constants. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Metric Set
open scoped ENNReal

/-- A stationary L¹ norm on a space-time product is exactly its spatial
L¹ mass times the duration. -/
theorem stationary_spacetime_l1_toReal
    {d : ℕ} (I : Set ℝ) (D : Set (Space d)) (hI : (volume : Measure ℝ) I < ∞)
    (u : Space d → ℝ) (hu : IntegrableOn u D volume) :
    (eLpNorm (fun z : SpaceTime d => u z.2) 1 (volume.restrict (I ×ˢ D))).toReal =
      (volume : Measure ℝ).real I * ∫ x in D, |u x| := by
  let μ : Measure ℝ := volume.restrict I
  let ν : Measure (Space d) := volume.restrict D
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hI.ne
  have hInt : Integrable (fun z : SpaceTime d => u z.2) (μ.prod ν) := hu.comp_snd μ
  rw [spacetime_restrict_eq_prod]
  change (eLpNorm (fun z : SpaceTime d => u z.2) 1 (μ.prod ν)).toReal = _
  rw [eLpNorm_one_eq_lintegral_eNorm hInt.aestronglyMeasurable]
  simp_rw [Real.eNorm_eq_ofReal_abs]
  rw [← ofReal_integral_eq_lintegral_ofReal hInt.abs (Eventually.of_forall fun _ => abs_nonneg _),
    ENNReal.toReal_ofReal (integral_nonneg fun _ => abs_nonneg _), integral_prod _ hInt.abs]
  change (∫ _ : ℝ, (∫ x, |u x| ∂ν) ∂μ) = _
  rw [integral_const, smul_eq_mul, measureReal_restrict_apply_univ]

/-- At a fixed fraction of the original radius, the signed stationary tail
is controlled by the exact mass-tail excess of the original data. -/
theorem stationary_tail_fraction_le_mass_tail
    {d : ℕ} (hd : 0 < d) {s : ℝ} (hs : 0 < s)
    (u : Space d → ℝ) (hu : AEMeasurable u volume) (hW : weightedTailNorm s u < ∞)
    (x₀ : Space d) {R θ : ℝ} (hR : 0 < R) (hθ : 0 < θ) (hθ₁ : θ ≤ 1) :
    (tail s (θ * R) x₀ (fun z : SpaceTime d => u z.2) 0).toReal ≤
      (θ ^ d)⁻¹ * (R ^ d)⁻¹ * stationaryMassTail s u x₀ R := by
  have hScale := stationary_volume_tail_le_larger_mass_tail hd hs u hu hW x₀ (mul_pos hθ hR)
    (mul_le_of_le_one_left hR.le hθ₁)
  have hθd : 0 < θ ^ d := pow_pos hθ _
  have hRd : 0 < R ^ d := pow_pos hR _
  rw [mul_pow, mul_comm (θ ^ d * R ^ d)] at hScale
  calc
    _ ≤ stationaryMassTail s u x₀ R / (θ ^ d * R ^ d) :=
      (le_div_iff₀ (mul_pos hθd hRd)).2 hScale
    _ = _ := by
      rw [div_eq_mul_inv, mul_inv_rev]
      ring

/-- The local signed estimate of a stationary weak solution on a physical
interior ball is linear in its actual mass-tail excess. The profile may
differ from a global-energy function by a constant. -/
theorem stationary_publicWeak_homogeneous_physical_l1_bound_exists
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hlower : 0 < lower) (hupper : lower ≤ upper) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (K : Space d → Space d → ℝ≥0∞),
        IsEllipticKernel s lower upper (fun _ : ℝ => K) →
      ∀ (x₀ : Space d) (R : ℝ), 0 < R →
      ∀ u : Space d → ℝ, AEMeasurable u volume → weightedTailNorm s u < ∞ →
        IsWeakSolution s (fun _ => K) (backwardInterval s 0 R) (ball x₀ R) (fun z => u z.2) 0 →
        ∀ᵐ x ∂volume.restrict (ball x₀ (R / 2)),
          |u x| ≤ C * (R ^ d)⁻¹ * stationaryMassTail s u x₀ R := by
  have hGap : 2 * s * invExponent ∞ + (d : ℝ) * invExponent ∞ < 2 * s := by
    simpa only [invExponent_top, mul_zero, add_zero] using (mul_pos (by norm_num : (0 : ℝ) < 2) hs)
  obtain ⟨P, hP, hLocal⟩ := Interior.publicWeak_physical_L1_local_bound hd hs hs₁ hds
    ∞ ∞ 1 1 (by simp) (by simp) hGap lower upper hlower hupper
  let a : ℝ := ((1 / 2 : ℝ) ^ d)⁻¹
  have ha : 0 ≤ a := inv_nonneg.mpr (pow_nonneg (by norm_num) _)
  have hC : 0 < P * (1 + a) := mul_pos (one_pos.trans_le hP) (by positivity)
  refine ⟨P * (1 + a), hC, ?_⟩
  intro K hK x₀ R hR u hu hW hWeak
  let I := backwardInterval s 0 R
  let J := backwardInterval s 0 (R / 2)
  let B := ball x₀ R
  let S := ball x₀ (R / 2)
  let U := fun z : SpaceTime d => u z.2
  let T := (tail s (R / 2) x₀ U 0).toReal
  have hT : 0 ≤ T := ENNReal.toReal_nonneg
  have hTailFin := tail_lt_top_of_weightedTailNorm_lt_top hd s hs hW x₀ (R / 2) (by positivity)
  have hTail : ∀ᵐ t ∂volume.restrict I, tail s (R / 2) x₀ U t ≤ ENNReal.ofReal T :=
    Eventually.of_forall fun _ => le_of_eq (ENNReal.ofReal_toReal hTailFin.ne).symm
  have hWeak' : IsWeakSolution s (fun _ => K) I (univ ∩ B) U (0 : SpaceTime d → ℝ) := by
    rw [univ_inter]
    exact hWeak
  have hZero : U =ᵐ[volume.restrict (I ×ˢ (B \ (univ : Set (Space d))))] 0 := by
    simp only [sdiff_univ, prod_empty, Measure.restrict_empty, ae_zero, Filter.EventuallyEq,
      Filter.eventually_bot]
  have hf : mixedLpNorm ∞ ∞ I (univ ∩ B) (0 : SpaceTime d → ℝ) < ∞ := by
    simp [mixedLpNorm]
  have hEst := hLocal univ isOpen_univ (fun _ => K) hK 0 x₀ R hR U 0
    hWeak' hZero T hT hf hTail
  have hf₀ : mixedLpNorm ∞ ∞ (backwardInterval s 0 R) (univ ∩ ball x₀ R)
      (0 : SpaceTime d → ℝ) = 0 := by simp [mixedLpNorm]
  rw [hf₀] at hEst
  simp only [centeredCylinder, univ_inter, ENNReal.toReal_zero, mul_zero, add_zero] at hEst
  change eLpNorm U ∞ (volume.restrict (J ×ˢ S)) ≤
    ENNReal.ofReal (P * (R ^ (-(d : ℝ) - 2 * s) * (eLpNorm U 1 (volume.restrict (I ×ˢ B))).toReal
      + T))
    at hEst
  have hI : (volume : Measure ℝ) I = ENNReal.ofReal (R ^ (2 * s)) := by
    simp [I, backwardInterval, Real.volume_Ioo]
  have hDuration : (volume : Measure ℝ).real I = R ^ (2 * s) := by
    rw [Measure.real, hI, ENNReal.toReal_ofReal (Real.rpow_nonneg hR.le _)]
  have hInt : IntegrableOn u B volume := weightedTailNorm_integrableOn_ball hd s hs hu hW x₀ R hR
  have hNorm := stationary_spacetime_l1_toReal I B (hI.trans_lt ENNReal.ofReal_lt_top) u hInt
  change (eLpNorm U 1 (volume.restrict (I ×ˢ B))).toReal = _ at hNorm
  have hClock : R ^ (-(d : ℝ) - 2 * s) * R ^ (2 * s) = (R ^ d)⁻¹ := by
    rw [← Real.rpow_add hR, show -(d : ℝ) - 2 * s + 2 * s = -(d : ℝ) by ring,
      Real.rpow_neg hR.le, Real.rpow_natCast]
  rw [hNorm, hDuration, ← mul_assoc, hClock] at hEst
  let m := ∫ x in B, |u x|
  let W := stationaryMassTail s u x₀ R
  have hM : 0 ≤ m := setIntegral_nonneg measurableSet_ball fun _ _ => abs_nonneg _
  have hmW : m ≤ W :=
    le_add_of_nonneg_right (mul_nonneg (pow_nonneg hR.le _) ENNReal.toReal_nonneg)
  have hTBound : T ≤ a * (R ^ d)⁻¹ * W := by
    have h := stationary_tail_fraction_le_mass_tail hd hs u hu hW x₀ hR
      (θ := 1 / 2) (by norm_num) (by norm_num)
    simpa only [show (1 / 2 : ℝ) * R = R / 2 by ring] using h
  have hBudget : P * ((R ^ d)⁻¹ * m + T) ≤ P * (1 + a) * (R ^ d)⁻¹ * W := by
    calc
      _ ≤ P * ((R ^ d)⁻¹ * W + a * (R ^ d)⁻¹ * W) :=
        mul_le_mul_of_nonneg_left (add_le_add
          (mul_le_mul_of_nonneg_left hmW (inv_nonneg.mpr (pow_nonneg hR.le _))) hTBound)
          (zero_le_one.trans hP)
      _ = _ := by ring
  have hBudget0 : 0 ≤ P * (1 + a) * (R ^ d)⁻¹ * W :=
    mul_nonneg (mul_nonneg hC.le (inv_nonneg.mpr (pow_nonneg hR.le _)))
      (stationaryMassTail_nonneg s u x₀ hR.le)
  have hNormBound := hEst.trans (ENNReal.ofReal_le_ofReal hBudget)
  have hFin := hNormBound.trans_lt ENNReal.ofReal_lt_top
  have hReal := (ENNReal.toReal_le_toReal hFin.ne ENNReal.ofReal_ne_top).mpr hNormBound
  rw [ENNReal.toReal_ofReal hBudget0] at hReal
  have hAE := (Interior.ae_abs_le_eLpNorm_top_toReal _ U hFin).mono fun _ hx => hx.trans hReal
  have hJ : (0 : ℝ) - (R / 2) ^ (2 * s) < 0 := sub_neg.mpr (Real.rpow_pos_of_pos (by positivity) _)
  exact ae_spatial_of_stationary_ae_on_cylinder hJ _
    (p := fun x => |u x| ≤ P * (1 + a) * (R ^ d)⁻¹ * W) hAE

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic
