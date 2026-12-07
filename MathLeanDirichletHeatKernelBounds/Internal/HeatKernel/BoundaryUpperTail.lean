/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.BoundaryDonorProfile
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.CutoffRadialIntegrals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A scalar exterior-convolution estimate at one time section. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

open MeasureTheory Metric Set
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ENNReal

/-- A structural coefficient for the scalar boundary-section tail. -/
def boundaryUpperTailCoefficient (d : ℕ) (s Λ η : ℝ) : ℝ :=
  let q := (d : ℝ) + 2 * s
  let κ := (d : ℝ) * (volume : Measure (Space d)).real (ball 0 1) / (2 * s)
  1 + Λ * ((1 / 2 : ℝ) ^ (-q) * 4 ^ q / η ^ (d : ℝ) +
    (5 / 16 : ℝ) ^ (-q) + κ * (1 / 2 : ℝ) ^ (-q) * (1 / 2 : ℝ) ^ (-2 * s))

private theorem wholeSpaceHeatKernelProfile_le_distance_tail
    {d : ℕ} {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (x y : Space d)
    (hxy : x ≠ y) :
    wholeSpaceHeatKernelProfile s t x y ≤
      t / dist x y ^ ((d : ℝ) + 2 * s) := by
  let q : ℝ := (d : ℝ) + 2 * s
  have hq : 0 < q :=
    add_pos_of_nonneg_of_pos (Nat.cast_nonneg d) (mul_pos (by norm_num) hs)
  have hxy' : 0 < dist x y := dist_pos.mpr hxy
  rw [wholeSpaceHeatKernelProfile_eq_div_max hs ht]
  rw [← dist_eq_norm x y]
  change t / max (t ^ (1 / (2 * s))) (dist x y) ^ q ≤ t / dist x y ^ q
  have hmax : dist x y ≤ max (t ^ (1 / (2 * s))) (dist x y) := le_max_right _ _
  have hpow : dist x y ^ q ≤ max (t ^ (1 / (2 * s))) (dist x y) ^ q :=
    Real.rpow_le_rpow hxy'.le hmax hq.le
  exact div_le_div_of_nonneg_left ht.le (Real.rpow_pos_of_pos hxy' q) hpow

private theorem boundary_upper_tail_integrable
    {d : ℕ} {E : Set (Space d)} {u : Space d → ℝ} {K : Kernel d}
    {t : ℝ} {x : Space d} {M : ℝ}
    (hE : MeasurableSet E) (hu : Measurable u)
    (hK : Measurable (fun w => K t x w)) (huInt : Integrable u volume)
    (hBound : ∀ w ∈ E, |(K t x w).toReal| ≤ M) :
    IntegrableOn (fun w => u w * (K t x w).toReal) E volume := by
  change Integrable (fun w => u w * (K t x w).toReal) (volume.restrict E)
  have hMajor : Integrable (fun w => M * |u w|) (volume.restrict E) := by
    exact (huInt.norm.mono_measure Measure.restrict_le_self).const_mul M
  have hMeas : AEStronglyMeasurable (fun w => u w * (K t x w).toReal)
      (volume.restrict E) :=
    ((hu.mul hK.ennreal_toReal).aestronglyMeasurable).mono_measure Measure.restrict_le_self
  apply Integrable.mono' hMajor hMeas
  apply (ae_restrict_iff' hE).2
  filter_upwards [] with w hw
  rw [Real.norm_eq_abs, abs_mul, mul_comm M |u w|]
  exact mul_le_mul_of_nonneg_left (hBound w hw) (abs_nonneg _)

private theorem boundaryUpperTail_halfScale (b a : ℝ) (hb : 0 ≤ b) :
    (b / 2) ^ a = (1 / 2 : ℝ) ^ a * b ^ a := by
  rw [show b / 2 = (1 / 2 : ℝ) * b by ring, Real.mul_rpow (by norm_num) hb]

private theorem boundaryUpperTail_coefficient_split (d : ℕ) (s Λ η : ℝ) :
    let q := (d : ℝ) + 2 * s
    let κ := (d : ℝ) * (volume : Measure (Space d)).real (ball 0 1) / (2 * s)
    boundaryUpperTailCoefficient d s Λ η =
      1 + (Λ * ((1 / 2 : ℝ) ^ (-q) * 4 ^ q / η ^ (d : ℝ)) +
        Λ * (5 / 16 : ℝ) ^ (-q) +
        Λ * κ * (1 / 2 : ℝ) ^ (-q) * (1 / 2 : ℝ) ^ (-2 * s)) := by
  intro q κ
  change 1 + Λ * ((1 / 2 : ℝ) ^ (-q) * 4 ^ q / η ^ (d : ℝ) +
    (5 / 16 : ℝ) ^ (-q) + κ * (1 / 2 : ℝ) ^ (-q) * (1 / 2 : ℝ) ^ (-2 * s)) = _
  ring

private theorem boundaryUpperTail_near_scale (d : ℕ)
    {s Λ η ℓ L R : ℝ} (hη : 0 < η) (hℓ : 0 < ℓ) (hLpos : 0 < L)
    (hRpos : 0 < R) (hR : R = η * L) (hLpow : L ^ (2 * s) = ℓ) :
    let q := (d : ℝ) + 2 * s
    Λ * (R / 2) ^ (-q) ≤
      (Λ * ((1 / 2 : ℝ) ^ (-q) * 4 ^ q / η ^ (d : ℝ))) *
        R ^ (-2 * s) * (ℓ / (4 * L) ^ q) := by
  intro q
  have hqEq : -(d : ℝ) - 2 * s = -q := by dsimp only [q]; ring
  have hNegOrder : -(2 * s) = -2 * s := by ring
  have hLq : L ^ q = L ^ (d : ℝ) * ℓ := by
    change L ^ ((d : ℝ) + 2 * s) = _
    rw [Real.rpow_add hLpos, hLpow]
  have hRsplit : R ^ (-q) = R ^ (-(d : ℝ)) * R ^ (-2 * s) := by
    calc
      R ^ (-q) = R ^ (-(d : ℝ) + (-2 * s)) := by
        rw [← hqEq, ← hNegOrder, sub_eq_add_neg]
      _ = _ := Real.rpow_add hRpos _ _
  have hRd : R ^ (-(d : ℝ)) = (η ^ (d : ℝ))⁻¹ * (L ^ (d : ℝ))⁻¹ := by
    rw [hR, Real.mul_rpow hη.le hLpos.le,
      Real.rpow_neg hη.le (d : ℝ), Real.rpow_neg hLpos.le (d : ℝ)]
  rw [boundaryUpperTail_halfScale R (-q) hRpos.le, hRsplit, hRd,
    Real.mul_rpow (show (0 : ℝ) ≤ 4 by norm_num) hLpos.le, hLq]
  apply le_of_eq
  field_simp [ne_of_gt (Real.rpow_pos_of_pos hη (d : ℝ)),
    ne_of_gt (Real.rpow_pos_of_pos hLpos (d : ℝ)),
    ne_of_gt (Real.rpow_pos_of_pos (show (0 : ℝ) < 4 by norm_num) q), hℓ.ne']

private theorem boundaryUpperTail_far_bound
    {d : ℕ} {s η Λ ℓ L R A t : ℝ}
    (hs : 0 < s ∧ s < 1) (hη : 0 < η) (hη₁ : η ≤ 1) (hΛ : 0 ≤ Λ)
    (hℓ : 0 < ℓ) (hLpos : 0 < L) (hRpos : 0 < R) (hRleL : R ≤ L)
    (hR : R = η * L) (hLpow : L ^ (2 * s) = ℓ) (hA : 0 ≤ A)
    (hTime : ℓ / 2 ≤ t ∧ t ≤ ℓ)
    {x₀ y z x : Space d} (hx₀z : dist x₀ z ≤ R / 4) (hxz : dist x z < R / 2)
    (E : Set (Space d)) (hEmeas : MeasurableSet E) (K : Kernel d) (u : Space d → ℝ)
    (hOuterNe : ∀ w ∈ E, x ≠ w)
    (hKq : ∀ w, x ≠ w → (K t x w).toReal ≤ Λ * ‖x - w‖ ^ (-((d : ℝ) + 2 * s)))
    (hTailInt : IntegrableOn (fun w => u w * (K t x w).toReal) E volume)
    (hUon : IntegrableOn u E volume) (hMassE : (∫ w in E, u w) ≤ A)
    (huNonneg : 0 ≤ᵐ[volume] u)
    (huProfile : ∀ᵐ w ∂volume, u w ≤ A * wholeSpaceHeatKernelProfile s t w y)
    (hRadialE : IntegrableOn (fun w => ‖w - x‖ ^ (-(d : ℝ) - 2 * s)) E volume)
    (hRadialEbound : (∫ w in E, ‖w - x‖ ^ (-(d : ℝ) - 2 * s)) ≤
      ((d : ℝ) * (volume : Measure (Space d)).real (ball 0 1) / (2 * s)) *
        (R / 2) ^ (-2 * s))
    (hProfileEq : wholeSpaceHeatKernelProfile s ℓ x₀ y =
      ℓ / max L (dist x₀ y) ^ ((d : ℝ) + 2 * s))
    (hDfar : 4 * L ≤ dist x₀ y) :
    (∫ w in E, u w * (K t x w).toReal) ≤
      boundaryUpperTailCoefficient d s Λ η * A * R ^ (-2 * s) *
        wholeSpaceHeatKernelProfile s ℓ x₀ y := by
  let q : ℝ := (d : ℝ) + 2 * s
  let κ : ℝ := (d : ℝ) * (volume : Measure (Space d)).real (ball 0 1) / (2 * s)
  have hs₂ : 0 < 2 * s := mul_pos (by norm_num) hs.1
  have hq : 0 < q := add_pos_of_nonneg_of_pos (Nat.cast_nonneg d) hs₂
  have hqNeg : -q ≤ 0 := neg_nonpos.mpr hq.le
  have hqEq : -(d : ℝ) - 2 * s = -q := by dsimp only [q]; ring
  have hNegOrder : -(2 * s) = -2 * s := by ring
  have htpos : 0 < t := (half_pos hℓ).trans_le hTime.1
  have hCnear : 0 ≤ Λ * ((1 / 2 : ℝ) ^ (-q) * 4 ^ q / η ^ (d : ℝ)) := by positivity
  have hCfar1 : 0 ≤ Λ * (5 / 16 : ℝ) ^ (-q) := by positivity
  have hCoeffEq := boundaryUpperTail_coefficient_split d s Λ η
  have hRadiusPowerNonneg : 0 ≤ R ^ (-2 * s) := Real.rpow_nonneg hRpos.le _
  have hProfileNonneg : 0 ≤ wholeSpaceHeatKernelProfile s ℓ x₀ y := by
    rw [hProfileEq]
    positivity
  let D : ℝ := dist x₀ y
  let C₁ : ℝ := Λ * (5 / 16 : ℝ) ^ (-q)
  let C₂ : ℝ := A * (ℓ / (D / 2) ^ q) * Λ
  let g : Space d → ℝ := fun w =>
    C₁ * D ^ (-q) * u w + C₂ * ‖w - x‖ ^ (-(d : ℝ) - 2 * s)
  have hDpos : 0 < D := lt_of_lt_of_le (mul_pos (by norm_num) hLpos) hDfar
  have hX0 : dist x x₀ ≤ 3 * D / 16 := by
    have hdist : dist x x₀ ≤ dist x z + dist z x₀ := dist_triangle x z x₀
    have hDfour : 4 * L ≤ D := hDfar
    have hx₀z' : dist z x₀ ≤ R / 4 := by
      simpa only [dist_comm z x₀] using hx₀z
    linarith only [hdist, hxz, hx₀z', hRleL, hDfour]
  have hC₁D : 0 ≤ C₁ * D ^ (-q) := mul_nonneg hCfar1 (Real.rpow_nonneg hDpos.le _)
  have hC₂ : 0 ≤ C₂ :=
    mul_nonneg (mul_nonneg hA (div_nonneg hℓ.le (Real.rpow_nonneg (half_pos hDpos).le _))) hΛ
  have hfarKernel (w : Space d) (hxw : x ≠ w) (hw : D / 2 ≤ dist x₀ w) :
      (K t x w).toReal ≤ C₁ * D ^ (-q) := by
    have htri := dist_triangle w x x₀
    rw [dist_comm w x, dist_comm w x₀, dist_eq_norm x w] at htri
    have hnorm : 5 * D / 16 ≤ ‖x - w‖ := by
      linarith only [htri, hw, hX0]
    have hscale : (5 * D / 16) ^ (-q) = (5 / 16 : ℝ) ^ (-q) * D ^ (-q) := by
      rw [show 5 * D / 16 = (5 / 16 : ℝ) * D by ring,
        Real.mul_rpow (by norm_num) hDpos.le]
    calc
      _ ≤ Λ * ‖x - w‖ ^ (-q) := hKq w hxw
      _ ≤ Λ * (5 * D / 16) ^ (-q) := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos (by positivity) hnorm hqNeg) hΛ
      _ = C₁ * D ^ (-q) := by
        rw [hscale]
        exact (mul_assoc _ _ _).symm
  have hnearU (w : Space d) (hProf : u w ≤ A * wholeSpaceHeatKernelProfile s t w y)
      (hw : dist x₀ w < D / 2) : u w ≤ A * (ℓ / (D / 2) ^ q) := by
    have htri : D ≤ dist x₀ w + dist w y := dist_triangle x₀ w y
    have hwy : D / 2 < dist w y := by linarith only [htri, hw]
    have hdistPos : 0 < dist w y := (half_pos hDpos).trans hwy
    have hprof := wholeSpaceHeatKernelProfile_le_distance_tail hs.1 htpos w y
      (dist_pos.mp hdistPos)
    change wholeSpaceHeatKernelProfile s t w y ≤ t / dist w y ^ q at hprof
    have hbase : t / dist w y ^ q ≤ ℓ / (D / 2) ^ q := by
      calc
        _ ≤ ℓ / dist w y ^ q :=
          div_le_div_of_nonneg_right hTime.2 (Real.rpow_nonneg hdistPos.le _)
        _ ≤ ℓ / (D / 2) ^ q :=
          div_le_div_of_nonneg_left hℓ.le (Real.rpow_pos_of_pos (half_pos hDpos) q)
            (Real.rpow_le_rpow (half_pos hDpos).le hwy.le hq.le)
    exact hProf.trans (mul_le_mul_of_nonneg_left (hprof.trans hbase) hA)
  have hFarPoint : ∀ᵐ w ∂volume.restrict E, u w * (K t x w).toReal ≤ g w := by
    apply (ae_restrict_iff' hEmeas).2
    filter_upwards [huNonneg, huProfile] with w huw hProf hwE
    change 0 ≤ u w at huw
    change u w * (K t x w).toReal ≤
      C₁ * D ^ (-q) * u w + C₂ * ‖w - x‖ ^ (-(d : ℝ) - 2 * s)
    have hxw := hOuterNe w hwE
    by_cases hwfar : D / 2 ≤ dist x₀ w
    · calc
        u w * (K t x w).toReal ≤ u w * (C₁ * D ^ (-q)) :=
          mul_le_mul_of_nonneg_left (hfarKernel w hxw hwfar) huw
        _ = C₁ * D ^ (-q) * u w := mul_comm _ _
        _ ≤ _ := le_add_of_nonneg_right
          (mul_nonneg hC₂ (Real.rpow_nonneg (norm_nonneg _) _))
    · have huPoint := hnearU w hProf (lt_of_not_ge hwfar)
      have hKnonneg : 0 ≤ Λ * ‖x - w‖ ^ (-q) :=
        mul_nonneg hΛ (Real.rpow_nonneg (norm_nonneg _) _)
      calc
        u w * (K t x w).toReal ≤ u w * (Λ * ‖x - w‖ ^ (-q)) :=
          mul_le_mul_of_nonneg_left (hKq w hxw) huw
        _ ≤ (A * (ℓ / (D / 2) ^ q)) * (Λ * ‖x - w‖ ^ (-q)) :=
          mul_le_mul_of_nonneg_right huPoint hKnonneg
        _ = C₂ * ‖w - x‖ ^ (-(d : ℝ) - 2 * s) := by
          rw [hqEq, norm_sub_rev w x]
          exact (mul_assoc _ _ _).symm
        _ ≤ _ := le_add_of_nonneg_left (mul_nonneg hC₁D huw)
  have hGInt : IntegrableOn g E volume := by
    dsimp only [g]
    exact (hUon.const_mul (C₁ * D ^ (-q))).add (hRadialE.const_mul C₂)
  have hFarInt := integral_mono_ae hTailInt.integrable hGInt.integrable hFarPoint
  have hFarBound :
      (∫ w in E, u w * (K t x w).toReal) ≤
        C₁ * D ^ (-q) * A + C₂ * (κ * (R / 2) ^ (-2 * s)) := by
    calc
      _ ≤ ∫ w in E, g w := hFarInt
      _ = C₁ * D ^ (-q) * (∫ w in E, u w) + C₂ *
          (∫ w in E, ‖w - x‖ ^ (-(d : ℝ) - 2 * s)) := by
        dsimp only [g]
        rw [integral_add (hUon.const_mul (C₁ * D ^ (-q)))
          (hRadialE.const_mul C₂), integral_const_mul, integral_const_mul]
      _ ≤ C₁ * D ^ (-q) * A + C₂ * (κ * (R / 2) ^ (-2 * s)) :=
        add_le_add (mul_le_mul_of_nonneg_left hMassE hC₁D)
          (mul_le_mul_of_nonneg_left hRadialEbound hC₂)
  have hProfileFar : wholeSpaceHeatKernelProfile s ℓ x₀ y = ℓ / D ^ q := by
    have hLD : L ≤ D := (show L ≤ 4 * L by linarith only [hLpos]).trans hDfar
    rw [hProfileEq]
    change ℓ / max L D ^ q = ℓ / D ^ q
    rw [max_eq_right hLD]
  have hScaleRle : R ^ (2 * s) ≤ ℓ := by
    rw [hR, Real.mul_rpow hη.le hLpos.le, hLpow]
    exact mul_le_of_le_one_left hℓ.le (Real.rpow_le_one hη.le hη₁ hs₂.le)
  have hScaleMass : 1 ≤ ℓ * R ^ (-2 * s) := by
    rw [← hNegOrder, Real.rpow_neg hRpos.le (2 * s), ← div_eq_mul_inv]
    exact (one_le_div (Real.rpow_pos_of_pos hRpos (2 * s))).2 hScaleRle
  have hFarScaleOne : D ^ (-q) ≤ R ^ (-2 * s) * (ℓ / D ^ q) := by
    calc
      D ^ (-q) = 1 * D ^ (-q) := (one_mul _).symm
      _ ≤ (ℓ * R ^ (-2 * s)) * D ^ (-q) :=
        mul_le_mul_of_nonneg_right hScaleMass (Real.rpow_nonneg hDpos.le _)
      _ = _ := by rw [Real.rpow_neg hDpos.le q, div_eq_mul_inv]; ring
  have hSecondScale : (ℓ / (D / 2) ^ q) * (R / 2) ^ (-2 * s) =
      (ℓ / D ^ q) * R ^ (-2 * s) *
        ((1 / 2 : ℝ) ^ (-q) * (1 / 2 : ℝ) ^ (-2 * s)) := by
    calc
      (ℓ / (D / 2) ^ q) * (R / 2) ^ (-2 * s) =
          ℓ * (D / 2) ^ (-q) * (R / 2) ^ (-2 * s) := by
        rw [Real.rpow_neg (half_pos hDpos).le q, div_eq_mul_inv]
      _ = _ := by
        have hDiff : ℓ / D ^ q = ℓ * D ^ (-q) := by
          rw [Real.rpow_neg hDpos.le q, div_eq_mul_inv]
        rw [boundaryUpperTail_halfScale D (-q) hDpos.le,
          boundaryUpperTail_halfScale R (-2 * s) hRpos.le, hDiff]
        ring
  have hFarCore :
      C₁ * D ^ (-q) * A + C₂ * (κ * (R / 2) ^ (-2 * s)) ≤
        (C₁ + Λ * κ * (1 / 2 : ℝ) ^ (-q) * (1 / 2 : ℝ) ^ (-2 * s)) *
          A * R ^ (-2 * s) * (ℓ / D ^ q) := by
    calc
      _ = C₁ * A * D ^ (-q) +
          A * Λ * κ * ((ℓ / (D / 2) ^ q) * (R / 2) ^ (-2 * s)) := by
        dsimp only [C₂]
        ring
      _ ≤ C₁ * A * (R ^ (-2 * s) * (ℓ / D ^ q)) +
          A * Λ * κ * ((ℓ / (D / 2) ^ q) * (R / 2) ^ (-2 * s)) :=
        add_le_add (mul_le_mul_of_nonneg_left hFarScaleOne (mul_nonneg hCfar1 hA)) le_rfl
      _ = _ := by rw [hSecondScale]; ring
  have hCoeffLe :
      C₁ + Λ * κ * (1 / 2 : ℝ) ^ (-q) * (1 / 2 : ℝ) ^ (-2 * s) ≤
        boundaryUpperTailCoefficient d s Λ η := by
    rw [hCoeffEq]
    dsimp only [C₁]
    linarith only [hCnear]
  calc
    _ ≤ C₁ * D ^ (-q) * A + C₂ * (κ * (R / 2) ^ (-2 * s)) := hFarBound
    _ ≤ (C₁ + Λ * κ * (1 / 2 : ℝ) ^ (-q) * (1 / 2 : ℝ) ^ (-2 * s)) *
          A * R ^ (-2 * s) * (ℓ / D ^ q) := hFarCore
    _ ≤ boundaryUpperTailCoefficient d s Λ η * A * R ^ (-2 * s) *
          wholeSpaceHeatKernelProfile s ℓ x₀ y := by
      rw [← hProfileFar]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCoeffLe hA)
          hRadiusPowerNonneg) hProfileNonneg

/-- The one-section exterior convolution has the same exact whole-space
profile scale as its donor. The kernel hypothesis is the usual real-valued
off-diagonal upper bound, written in radial-power form. -/
theorem scalar_boundary_upper_tail
    {d : ℕ} {s η Λ ℓ L R A t : ℝ}
    (hd : 0 < d) (hs : 0 < s ∧ s < 1)
    (hη : 0 < η) (hη₁ : η ≤ 1) (hΛ : 0 ≤ Λ)
    (hℓ : 0 < ℓ) (hL : L = ℓ ^ (1 / (2 * s))) (hR : R = η * L)
    (hA : 0 ≤ A) (hTime : ℓ / 2 ≤ t ∧ t ≤ ℓ)
    {x₀ y z x : Space d} (hx₀z : dist x₀ z ≤ R / 4)
    (hx : x ∈ ball z (R / 2)) (K : Kernel d) (u : Space d → ℝ)
    (hKmeas : Measurable (fun w => K t x w))
    (hK : ∀ w, x ≠ w →
      (K t x w).toReal ≤ Λ * ‖x - w‖ ^ (-(d : ℝ) - 2 * s))
    (huMeas : Measurable u) (huInt : Integrable u volume)
    (huNonneg : 0 ≤ᵐ[volume] u)
    (huMass : (∫ w, u w) ≤ A)
    (huProfile : ∀ᵐ w ∂volume,
      u w ≤ A * wholeSpaceHeatKernelProfile s t w y) :
    IntegrableOn (fun w => u w * (K t x w).toReal) (ball z R)ᶜ volume ∧
      (∫ w in (ball z R)ᶜ, u w * (K t x w).toReal) ≤
        boundaryUpperTailCoefficient d s Λ η * A * R ^ (-2 * s) *
          wholeSpaceHeatKernelProfile s ℓ x₀ y := by
  let q : ℝ := (d : ℝ) + 2 * s
  let E : Set (Space d) := (ball z R)ᶜ
  let F : Set (Space d) := (ball x (R / 2))ᶜ
  let κ : ℝ := (d : ℝ) * (volume : Measure (Space d)).real (ball 0 1) / (2 * s)
  have hs₂ : 0 < 2 * s := mul_pos (by norm_num) hs.1
  have hq : 0 < q := add_pos_of_nonneg_of_pos (Nat.cast_nonneg d) hs₂
  have hqEq : -(d : ℝ) - 2 * s = -q := by dsimp only [q]; ring
  have hqNeg : -q ≤ 0 := neg_nonpos.mpr hq.le
  have hNegOrder : -(2 * s) = -2 * s := by ring
  have hLpos : 0 < L := by rw [hL]; exact Real.rpow_pos_of_pos hℓ _
  have hRpos : 0 < R := by rw [hR]; exact mul_pos hη hLpos
  have hRleL : R ≤ L := by
    rw [hR]
    exact mul_le_of_le_one_left hLpos.le hη₁
  have hLpow : L ^ (2 * s) = ℓ := by
    rw [hL, ← Real.rpow_mul hℓ.le]
    have hexp : (1 / (2 * s)) * (2 * s) = 1 := div_mul_cancel₀ 1 hs₂.ne'
    rw [hexp, Real.rpow_one]
  have hRtwo : 0 < R / 2 := half_pos hRpos
  have hEmeas : MeasurableSet E := measurableSet_ball.compl
  have hxz : dist x z < R / 2 := Metric.mem_ball.mp hx
  have hOuterDist (w : Space d) (hw : w ∈ E) : R / 2 ≤ ‖x - w‖ := by
    change w ∉ ball z R at hw
    have hwz : R ≤ dist w z := le_of_not_gt (fun h => hw (Metric.mem_ball.mpr h))
    have hTriangle : dist w z ≤ dist w x + dist x z := dist_triangle w x z
    rw [dist_comm w x, dist_eq_norm x w] at hTriangle
    linarith only [hwz, hxz, hTriangle]
  have hOuterNe (w : Space d) (hw : w ∈ E) : x ≠ w := by
    intro hEq
    subst w
    have hsep := hOuterDist x hw
    rw [sub_self, norm_zero] at hsep
    exact (not_le_of_gt hRtwo) hsep
  have hKq (w : Space d) (hw : x ≠ w) :
      (K t x w).toReal ≤ Λ * ‖x - w‖ ^ (-q) := by
    simpa only [hqEq] using hK w hw
  have hOuterK (w : Space d) (hw : w ∈ E) :
      |(K t x w).toReal| ≤ Λ * (R / 2) ^ (-q) := by
    rw [abs_of_nonneg ENNReal.toReal_nonneg]
    exact (hKq w (hOuterNe w hw)).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hRtwo (hOuterDist w hw) hqNeg) hΛ)
  have hMouter : 0 ≤ Λ * (R / 2) ^ (-q) :=
    mul_nonneg hΛ (Real.rpow_nonneg hRtwo.le _)
  have hTailInt : IntegrableOn (fun w => u w * (K t x w).toReal) E volume :=
    boundary_upper_tail_integrable hEmeas huMeas hKmeas huInt hOuterK
  have hUon : IntegrableOn u E volume := huInt.integrableOn
  have hMassE : (∫ w in E, u w) ≤ A :=
    (setIntegral_le_integral (s := E) huInt huNonneg).trans huMass
  have hκ : 0 ≤ κ := by
    change 0 ≤ (d : ℝ) * (volume : Measure (Space d)).real (ball 0 1) / (2 * s)
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg d) measureReal_nonneg) hs₂.le
  have hRadialF : IntegrableOn
      (fun w : Space d => ‖w - x‖ ^ (-(d : ℝ) - 2 * s)) F volume := by
    change IntegrableOn _ (ball x (R / 2))ᶜ volume
    exact integrableOn_norm_rpow_compl_ball hd (sub_lt_self _ hs₂) x hRtwo
  have hEF : E ⊆ F := by
    intro w hw
    change w ∉ ball x (R / 2)
    intro hwx
    have hsep := hOuterDist w hw
    rw [← dist_eq_norm x w, dist_comm x w] at hsep
    exact (not_lt_of_ge hsep) (Metric.mem_ball.mp hwx)
  have hRadialE : IntegrableOn
      (fun w : Space d => ‖w - x‖ ^ (-(d : ℝ) - 2 * s)) E volume :=
    hRadialF.mono_set hEF
  have hRadialFormula :
      (∫ w in F, ‖w - x‖ ^ (-(d : ℝ) - 2 * s)) =
        κ * (R / 2) ^ (-2 * s) :=
    MathLeanDirichletHeatKernelBounds.Internal.RadialIntegrals.cutoff_far_integral
      hd hs x hRtwo
  have hRadialEbound :
      (∫ w in E, ‖w - x‖ ^ (-(d : ℝ) - 2 * s)) ≤ κ * (R / 2) ^ (-2 * s) := by
    calc
      _ ≤ ∫ w in F, ‖w - x‖ ^ (-(d : ℝ) - 2 * s) :=
        setIntegral_mono_set hRadialF
          (Filter.Eventually.of_forall fun w => Real.rpow_nonneg (norm_nonneg (w - x)) _)
          hEF.eventuallySubset
      _ = _ := hRadialFormula
  have hProfileEq :
      wholeSpaceHeatKernelProfile s ℓ x₀ y = ℓ / max L (dist x₀ y) ^ q := by
    change wholeSpaceHeatKernelProfile s ℓ x₀ y =
      ℓ / max L (dist x₀ y) ^ ((d : ℝ) + 2 * s)
    rw [hL, dist_eq_norm x₀ y]
    exact wholeSpaceHeatKernelProfile_eq_div_max hs.1 hℓ x₀ y
  have hMaxPos : 0 < max L (dist x₀ y) := hLpos.trans_le (le_max_left _ _)
  have hProfileNonneg : 0 ≤ wholeSpaceHeatKernelProfile s ℓ x₀ y := by
    rw [hProfileEq]
    exact div_nonneg hℓ.le (Real.rpow_nonneg hMaxPos.le _)
  have hProfileNear (hD : dist x₀ y ≤ 4 * L) :
      ℓ / (4 * L) ^ q ≤ wholeSpaceHeatKernelProfile s ℓ x₀ y := by
    have hmax : max L (dist x₀ y) ≤ 4 * L :=
      max_le (by linarith only [hLpos]) hD
    rw [hProfileEq]
    exact div_le_div_of_nonneg_left hℓ.le (Real.rpow_pos_of_pos hMaxPos q)
      (Real.rpow_le_rpow hMaxPos.le hmax hq.le)
  have hCnear : 0 ≤ Λ * ((1 / 2 : ℝ) ^ (-q) * 4 ^ q / η ^ (d : ℝ)) := by
    positivity
  have hCfar1 : 0 ≤ Λ * (5 / 16 : ℝ) ^ (-q) := by positivity
  have hCfar2 : 0 ≤ Λ * κ * (1 / 2 : ℝ) ^ (-q) * (1 / 2 : ℝ) ^ (-2 * s) := by
    positivity
  have hRadiusPowerNonneg : 0 ≤ R ^ (-2 * s) := Real.rpow_nonneg hRpos.le _
  have hCoeffEq := boundaryUpperTail_coefficient_split d s Λ η
  by_cases hD : dist x₀ y ≤ 4 * L
  · have hKernelPoint : ∀ᵐ w ∂volume.restrict E,
        u w * (K t x w).toReal ≤ Λ * (R / 2) ^ (-q) * u w := by
      apply (ae_restrict_iff' hEmeas).2
      filter_upwards [huNonneg] with w huw hw
      have hKle : (K t x w).toReal ≤ Λ * (R / 2) ^ (-q) :=
        (le_abs_self _).trans (hOuterK w hw)
      change 0 ≤ u w at huw
      calc
        u w * (K t x w).toReal ≤ u w * (Λ * (R / 2) ^ (-q)) :=
          mul_le_mul_of_nonneg_left hKle huw
        _ = _ := mul_comm _ _
    have hRightInt : IntegrableOn
        (fun w => Λ * (R / 2) ^ (-q) * u w) E volume :=
      hUon.const_mul _
    have hNearBound :
        (∫ w in E, u w * (K t x w).toReal) ≤
          (Λ * (R / 2) ^ (-q)) * A := by
      calc
        _ ≤ ∫ w in E, Λ * (R / 2) ^ (-q) * u w :=
          integral_mono_ae hTailInt.integrable hRightInt.integrable hKernelPoint
        _ = (Λ * (R / 2) ^ (-q)) * (∫ w in E, u w) := by
          rw [integral_const_mul]
        _ ≤ (Λ * (R / 2) ^ (-q)) * A :=
          mul_le_mul_of_nonneg_left hMassE hMouter
    have hNearCore := boundaryUpperTail_near_scale d (Λ := Λ) hη hℓ hLpos hRpos hR hLpow
    have hCoreTarget :
        Λ * (R / 2) ^ (-q) * A ≤
          (Λ * ((1 / 2 : ℝ) ^ (-q) * 4 ^ q / η ^ (d : ℝ))) *
            A * R ^ (-2 * s) * wholeSpaceHeatKernelProfile s ℓ x₀ y := by
      calc
        _ ≤ (Λ * ((1 / 2 : ℝ) ^ (-q) * 4 ^ q / η ^ (d : ℝ))) *
              R ^ (-2 * s) * (ℓ / (4 * L) ^ q) * A :=
          mul_le_mul_of_nonneg_right hNearCore hA
        _ = (Λ * ((1 / 2 : ℝ) ^ (-q) * 4 ^ q / η ^ (d : ℝ))) *
              A * R ^ (-2 * s) * (ℓ / (4 * L) ^ q) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (hProfileNear hD)
          (mul_nonneg (mul_nonneg hCnear hA) hRadiusPowerNonneg)
    have hCoeffLe :
        Λ * ((1 / 2 : ℝ) ^ (-q) * 4 ^ q / η ^ (d : ℝ)) ≤
          boundaryUpperTailCoefficient d s Λ η := by
      rw [hCoeffEq]
      linarith only [hCfar1, hCfar2]
    refine ⟨hTailInt, ?_⟩
    calc
      _ ≤ Λ * (R / 2) ^ (-q) * A := hNearBound
      _ ≤ (Λ * ((1 / 2 : ℝ) ^ (-q) * 4 ^ q / η ^ (d : ℝ))) *
            A * R ^ (-2 * s) * wholeSpaceHeatKernelProfile s ℓ x₀ y := hCoreTarget
      _ ≤ boundaryUpperTailCoefficient d s Λ η * A * R ^ (-2 * s) *
            wholeSpaceHeatKernelProfile s ℓ x₀ y := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCoeffLe hA)
            hRadiusPowerNonneg) hProfileNonneg
  · exact ⟨hTailInt, boundaryUpperTail_far_bound hs hη hη₁ hΛ hℓ hLpos hRpos hRleL
      hR hLpow hA hTime hx₀z hxz E hEmeas K u hOuterNe hKq hTailInt hUon hMassE
      huNonneg huProfile hRadialE hRadialEbound hProfileEq (le_of_not_ge hD)⟩

end MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

end
