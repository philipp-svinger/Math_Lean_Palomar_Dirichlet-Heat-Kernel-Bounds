/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.PhysicalForcedHolder
public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.HalflineDoubleRadius
public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.HalflineSourceInterval
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The arbitrary-radius half-line estimate in the normalization of the cited full pairing. -/

public section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open MeasureTheory Metric Set Filter
open scoped ENNReal

private theorem scale_halfline_budget {s R A B W N F C : ℝ} (hR : 0 < R)
    (hB : 0 < B) (hC : 0 ≤ C) (hW : 0 ≤ W) (hF : 0 ≤ F)
    (hN : N ≤ A * W) {F' : ℝ} (hF' : F' ≤ F) (hB' : B = (2 : ℝ) ^ (2 * s)) :
    C * (2 * R) ^ (-s) * (N + (2 * R) ^ (2 * s) * F') ≤
      (C * (2 : ℝ) ^ (-s) * max A B) * R ^ (-s) * (W + R ^ (2 * s) * F) := by
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hR.le,
      Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hR.le, ← hB']
  have hRF : 0 ≤ R ^ (2 * s) * F := mul_nonneg (Real.rpow_nonneg hR.le _) hF
  have hbudget : N + (B * R ^ (2 * s)) * F' ≤ max A B * (W + R ^ (2 * s) * F) := by
    rw [mul_add, mul_assoc]
    exact add_le_add (hN.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hW))
      ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hF' (Real.rpow_nonneg hR.le _))
        hB.le).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hRF))
  exact (mul_le_mul_of_nonneg_left hbudget (by positivity)).trans_eq (by ring)

/-- Scalar data on the positive interval of radius `2R` control every point pair on
`(0,R)`. The source uses the full symmetric pairing (twice the project energy).
The profile is the continuous representative on the natural local energy carrier. -/
theorem forced_halfline_interval_holder_exists {s lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hlower : 0 < lower) (hupper : lower ≤ upper) :
    ∃ C : ℝ, 0 < C ∧ ∀ (K₀ : Space 1 → Space 1 → ℝ≥0∞),
      IsEllipticKernel s lower upper (fun _ : ℝ => K₀) →
      (∀ x y a, K₀ (x + a) (y + a) = K₀ x y) →
      ∀ R : ℝ, 0 < R → ∀ v g : ℝ → ℝ, Continuous v →
      (∀ r : ℝ, 0 < r → MemLp v 2 (volume.restrict (Ioo (-r) r)) ∧
        (∫⁻ z in Ioo (-r) r ×ˢ Ioo (-r) r,
          ENNReal.ofReal ((v z.1 - v z.2) ^ 2 / |z.1 - z.2| ^ (1 + 2 * s))) < ⊤) →
      (∫⁻ t : ℝ, ENNReal.ofReal (|v t| / (1 + |t|) ^ (1 + 2 * s))) < ⊤ →
      v =ᵐ[volume.restrict (Iic 0)] 0 → MemLp g ⊤ (volume.restrict (Ioo 0 (2 * R))) →
      (∀ p : HsZero 1 s ({z : Space 1 | 0 < z 0} ∩ ball 0 (2 * R)),
        2 * energyForm (fun _ : ℝ => K₀) 0 (fun z => v (z 0)) (Hs.toL2 s (p : Hs 1 s)) =
          ∫ t in Ioo 0 (2 * R), g t * (Hs.toL2 s (p : Hs 1 s)) (PiLp.single 2 (0 : Fin 1) t)) →
      ∀ x ∈ Ioo 0 R, ∀ y ∈ Ioo 0 R, |v x - v y| ≤
        C * R ^ (-s) * (R⁻¹ * (∫ t in Ioo 0 R, |v t|) +
          R ^ (2 * s) * (∫ t in Ici R, |v t| / |t| ^ (1 + 2 * s)) +
          R ^ (2 * s) * (eLpNorm g ⊤ (volume.restrict (Ioo 0 (2 * R)))).toReal) * |x - y| ^ s := by
  obtain ⟨C, hC, hHolder⟩ := forced_halfline_physical_holder_exists hs hs₁ hlower hupper
  let A := (2 : ℝ)⁻¹ * (3 : ℝ) ^ (1 + 2 * s)
  let B := (2 : ℝ) ^ (2 * s)
  have hA : 0 < A := by dsimp only [A]; positivity
  have hB : 0 < B := by dsimp only [B]; positivity
  refine ⟨C * (2 : ℝ) ^ (-s) * max A B, mul_pos (by positivity) (hA.trans_le (le_max_left _ _)), ?_⟩
  intro K₀ hK ht R hR v g hv hlocal htail hz hg hform x hx y hy
  let H := {z : Space 1 | 0 < z 0}
  let D := H ∩ ball (0 : Space 1) (2 * R)
  let J := Ioo 0 (2 * R)
  let u (z : Space 1) := v (z 0)
  let f (z : Space 1) := (2 : ℝ)⁻¹ * g (z 0)
  have hu : Continuous u := hv.comp (PiLp.continuous_apply 2 (fun _ : Fin 1 => ℝ) 0)
  have hlocal' (r : ℝ) (hr : 0 < r) : MemLocalEnergy s (ball (0 : Space 1) r) (ball 0 r) u := by
    apply (one_dimensional_memLocalEnergy_iff_scalar s r u).mpr
    simpa only [u, PiLp.single_eq_same] using hlocal r hr
  have htail' : weightedTailNorm s u < ⊤ := by
    rw [one_dimensional_weightedTailNorm_eq_scalar]
    simpa only [u, PiLp.single_eq_same] using htail
  have hz' : EqOn v 0 (Iic (0:ℝ)) := Measure.eqOn_of_ae_eq hz hv.continuousOn continuousOn_const
    (by rw [interior_Iic, closure_Iio])
  have hzero (z : Space 1) (hz : z 0 ≤ 0) : u z = 0 := hz' hz
  have hfScalar : MemLp (fun t : ℝ => (2:ℝ)⁻¹ * g t) ⊤ (volume.restrict J) :=
    hg.const_smul (2:ℝ)⁻¹
  obtain ⟨hmem, hnorm⟩ := halfline_cap_source_norm (2 * R) ⊤ f
  have hf : MemLp f ⊤ (volume.restrict D) := hmem.mpr (by
    simpa only [f, PiLp.single_eq_same] using hfScalar)
  have hF : (eLpNorm f ⊤ (volume.restrict D)).toReal ≤ (eLpNorm g ⊤ (volume.restrict J)).toReal :=
    by
    rw [hnorm]
    simp only [f, PiLp.single_eq_same]
    change (eLpNorm ((2 : ℝ)⁻¹ • g) ⊤ (volume.restrict J)).toReal ≤ _
    rw [eLpNorm_const_smul, ENNReal.toReal_mul, Real.eNorm_eq_ofReal (by norm_num),
      ENNReal.toReal_ofReal (by norm_num)]
    linarith [ENNReal.toReal_nonneg (a := eLpNorm g ⊤ (volume.restrict J))]
  have hEq (p : HsZero 1 s D) :
      energyForm (fun _ : ℝ => K₀) 0 u (Hs.toL2 s (p : Hs 1 s)) =
        ∫ z in D, f z * (Hs.toL2 s (p : Hs 1 s)) z := by
    let w : Space 1 → ℝ := Hs.toL2 s (p : Hs 1 s)
    change energyForm (fun _ : ℝ => K₀) 0 u w = ∫ z in D, f z * w z
    rw [halfline_source_test_integral]
    simp only [f, PiLp.single_eq_same, mul_assoc, integral_const_mul]
    have h : 2 * energyForm (fun _ : ℝ => K₀) 0 u w =
        ∫ t in Ioo 0 (2 * R), g t * w (PiLp.single 2 (0 : Fin 1) t) := hform p
    linarith only [h]
  have h := hHolder K₀ hK ht (2 * R) (by positivity)
  dsimp only at h
  rw [inter_comm (ball (0 : Space 1) (2 * R)) H] at h
  have hpair := h u hu hlocal' htail' (fun z hz => hzero z (le_of_not_gt hz.2)) f hf hEq
  let e (t : ℝ) := (PiLp.single 2 (0 : Fin 1) t : Space 1)
  have hball (t : ℝ) (ht : t ∈ Ioo 0 R) : e t ∈ ball 0 (2 * R * (3 / 5)) := by
    dsimp only [e]
    rw [mem_ball, dist_zero_right, PiLp.norm_single, Real.norm_eq_abs, abs_of_pos ht.1]
    linarith [ht.2]
  have hp := hpair _ (hball x hx) _ (hball y hy)
  have hnormxy : ‖e x - e y‖ = |x - y| := by
    dsimp only [e]
    rw [← PiLp.single_sub, PiLp.norm_single, Real.norm_eq_abs]
  simp only [hnormxy, u, e, PiLp.single_eq_same] at hp
  have hN := halfline_double_radius_weightedTailNorm_le hs hR u hu htail' (Eventually.of_forall
    hzero)
  simp only [u, PiLp.single_eq_same] at hN
  let W := R⁻¹ * (∫ t in Ioo 0 R, |v t|) +
    R ^ (2 * s) * (∫ t in Ici R, |v t| / |t| ^ (1 + 2 * s))
  have hW : 0 ≤ W := by dsimp only [W]; positivity
  have hcoef := scale_halfline_budget (s := s) (A := A) (B := B) hR hB hC.le hW
    ENNReal.toReal_nonneg hN hF rfl
  exact hp.trans (mul_le_mul_of_nonneg_right hcoef (Real.rpow_nonneg (abs_nonneg _) _))

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic
