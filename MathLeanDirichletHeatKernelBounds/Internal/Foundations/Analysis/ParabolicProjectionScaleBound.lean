/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.ParabolicTwoScaleProjection

import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.RadialIntegrals
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The actual geometric profile bounds give the scale factor in the
two-scale parabolic projection estimate. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open MeasureTheory Set Metric
open scoped ENNReal

/-- A localized positive mass and the sharp profile height control the
ratio between the first and second moments at the same scale. -/
theorem parabolic_projection_profile_ratio_bound_exists
    {d : ℕ} (hd : 0 < d) {s P m a : ℝ}
    (hP : 0 < P) (hm : 0 < m) (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {r : ℝ}, 0 < r →
      ∀ (ψ : Space d → ℝ),
        MemLp ψ 2 ((volume : Measure (Space d)).restrict (ball (0 : Space d) r)) →
      ∀ (A : Set (Space d)), MeasurableSet A →
        A ⊆ ball (0 : Space d) r →
        a * r ^ (d : ℝ) ≤ (volume : Measure (Space d)).real A →
        (∀ᵐ x ∂((volume : Measure (Space d)).restrict A), m * r ^ s ≤ ψ x) →
        (∀ᵐ x ∂((volume : Measure (Space d)).restrict (ball (0 : Space d) r)),
          |ψ x| ≤ P * r ^ s) →
        0 < (volume : Measure (Space d)) A ∧
        (∫ x in ball (0 : Space d) r, |ψ x|) /
          (∫ x in ball (0 : Space d) r, ψ x ^ 2) ≤ C * r ^ (-s) := by
  let V : ℝ := (volume : Measure (Space d)).real (ball (0 : Space d) 1)
  let C : ℝ := P * V / (m ^ 2 * a)
  have hV : 0 < V := unit_ball_volume_real_pos hd
  have hC : 0 < C := by
    dsimp [C]
    exact div_pos (mul_pos hP hV) (mul_pos (sq_pos_of_pos hm) ha)
  refine ⟨C, hC, ?_⟩
  intro r hr ψ hψSmall A hAmeas hAr hAreal hψlower hψupper
  let B : Set (Space d) := ball (0 : Space d) r
  let μB : Measure (Space d) := (volume : Measure (Space d)).restrict B
  let rs : ℝ := r ^ s
  let rd : ℝ := r ^ (d : ℝ)
  let mrs : ℝ := m * rs
  have hrs : 0 < rs := Real.rpow_pos_of_pos hr s
  have hrd : 0 < rd := Real.rpow_pos_of_pos hr (d : ℝ)
  have hmr : 0 < mrs := mul_pos hm hrs
  have hballFinite := (ball_volume_pos_finite (0 : Space d) hr).2
  let : IsFiniteMeasure μB := isFiniteMeasure_restrict.mpr hballFinite.ne
  have hψL1 : Integrable ψ μB := hψSmall.integrable (by norm_num)
  have hψAbs : Integrable (fun x => |ψ x|) μB := hψL1.abs
  have hconst : Integrable (fun _ : Space d => P * r ^ s) μB := integrable_const _
  have hvolB : (volume : Measure (Space d)).real B = V * rd := by
    dsimp only [B]
    rw [ball_volume_real_eq_radius_pow hd (0 : Space d) hr,
      ← Real.rpow_natCast r d]
    dsimp [V, rd]
    ring
  have hnumBound :
      (∫ x in B, |ψ x| ∂volume) ≤ (P * r ^ s) * (V * rd) := by
    calc
      _ ≤ ∫ x in B, P * r ^ s ∂volume :=
        integral_mono_ae hψAbs hconst hψupper
      _ = (P * r ^ s) * (V * rd) := by
        rw [setIntegral_const, smul_eq_mul, hvolB]
        ring
  have hAfinite : (volume : Measure (Space d)) A < ∞ :=
    (measure_mono hAr).trans_lt hballFinite
  have hApos : 0 < (volume : Measure (Space d)) A := by
    by_contra h
    have hz : (volume : Measure (Space d)) A = 0 :=
      le_antisymm (le_of_not_gt h) bot_le
    have hrealzero : (volume : Measure (Space d)).real A = 0 := by
      rw [Measure.real_def, hz]
      simp
    have hnonpos : a * rd ≤ 0 := by
      simpa only [rd, hrealzero] using hAreal
    exact (not_lt_of_ge hnonpos) (mul_pos ha hrd)
  have hψSqB : Integrable (fun x => ψ x ^ 2) μB := hψSmall.integrable_sq
  have hψSqA : Integrable (fun x => ψ x ^ 2)
      ((volume : Measure (Space d)).restrict A) :=
    hψSqB.mono_measure (Measure.restrict_mono_set _ hAr)
  let : IsFiniteMeasure ((volume : Measure (Space d)).restrict A) :=
    isFiniteMeasure_restrict.mpr hAfinite.ne
  have hconstSqA : Integrable (fun _ : Space d => mrs ^ 2)
      ((volume : Measure (Space d)).restrict A) := integrable_const _
  have hψlowerSq : ∀ᵐ x ∂((volume : Measure (Space d)).restrict A),
      mrs ^ 2 ≤ ψ x ^ 2 := by
    filter_upwards [hψlower] with x hx
    exact (sq_le_sq₀ hmr.le (hmr.le.trans hx)).2 hx
  have hconstSq :
      (∫ x in A, mrs ^ 2 ∂volume) =
        (volume : Measure (Space d)).real A * mrs ^ 2 := by
    rw [setIntegral_const, smul_eq_mul]
  have hdenA :
      (∫ x in A, mrs ^ 2 ∂volume) ≤
        ∫ x in A, ψ x ^ 2 ∂volume :=
    integral_mono_ae hconstSqA hψSqA hψlowerSq
  have hdenAtoB :
      (∫ x in A, ψ x ^ 2 ∂volume) ≤
        ∫ x in B, ψ x ^ 2 ∂volume :=
    setIntegral_mono_set hψSqB
      (Filter.Eventually.of_forall fun x => sq_nonneg (ψ x))
      (Filter.Eventually.of_forall fun x hx => hAr hx)
  have hdenLower :
      mrs ^ 2 * (a * rd) ≤ ∫ x in B, ψ x ^ 2 ∂volume := by
    calc
      mrs ^ 2 * (a * rd) ≤ mrs ^ 2 * (volume : Measure (Space d)).real A :=
        mul_le_mul_of_nonneg_left hAreal (sq_nonneg mrs)
      _ = (volume : Measure (Space d)).real A * mrs ^ 2 := by ring
      _ = ∫ x in A, mrs ^ 2 ∂volume := hconstSq.symm
      _ ≤ ∫ x in A, ψ x ^ 2 ∂volume := hdenA
      _ ≤ ∫ x in B, ψ x ^ 2 ∂volume := hdenAtoB
  have hdenLowerPos : 0 < mrs ^ 2 * (a * rd) :=
    mul_pos (sq_pos_of_pos hmr) (mul_pos ha hrd)
  have hdenPos : 0 < ∫ x in B, ψ x ^ 2 ∂volume :=
    lt_of_lt_of_le hdenLowerPos hdenLower
  have hpowCancel : r ^ (-s) * rs ^ 2 = rs := by
    dsimp [rs]
    have hinverse : r ^ (-s) * r ^ s = 1 := by
      rw [← Real.rpow_add hr]
      simp
    calc
      r ^ (-s) * (r ^ s) ^ 2 = (r ^ (-s) * r ^ s) * r ^ s := by ring
      _ = r ^ s := by rw [hinverse]; simp
  have hcoeff : C * (m ^ 2 * a) = P * V := by
    dsimp [C]
    exact div_mul_cancel₀ _ (mul_pos (sq_pos_of_pos hm) ha).ne'
  have hscaleCancel :
      C * r ^ (-s) * (mrs ^ 2 * (a * rd)) =
        (P * rs) * (V * rd) := by
    calc
      _ = (C * (m ^ 2 * a)) * (r ^ (-s) * rs ^ 2) * rd := by
        dsimp [mrs]
        ring
      _ = (P * V) * (r ^ (-s) * rs ^ 2) * rd := by rw [hcoeff]
      _ = P * V * rs * rd := by rw [hpowCancel]
      _ = (P * rs) * (V * rd) := by ring
  have hratio :
      (∫ x in B, |ψ x| ∂volume) /
          (∫ x in B, ψ x ^ 2 ∂volume) ≤ C * r ^ (-s) := by
    apply (div_le_iff₀ hdenPos).2
    calc
      _ ≤ (P * rs) * (V * rd) := by simpa [rs] using hnumBound
      _ = C * r ^ (-s) * (mrs ^ 2 * (a * rd)) := hscaleCancel.symm
      _ ≤ C * r ^ (-s) * (∫ x in B, ψ x ^ 2 ∂volume) :=
        mul_le_mul_of_nonneg_left hdenLower
          (mul_nonneg hC.le (Real.rpow_nonneg hr.le _))
  exact ⟨hApos, hratio⟩

theorem parabolic_scalar_projection_two_scale_power_bound_exists
    {d : ℕ} (hd : 0 < d) {s P m a : ℝ}
    (hs : 0 < s) (hP : 0 < P) (hm : 0 < m) (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {r R : ℝ}, 0 < r → r ≤ R →
      ∀ (u : SpaceTime d → ℝ),
        MemLp u 2
          ((volume : Measure (SpaceTime d)).restrict
            (Ioo (-(R ^ (2 * s))) 0 ×ˢ ball (0 : Space d) R)) →
      ∀ (ψ : Space d → ℝ),
        MemLp ψ 2 ((volume : Measure (Space d)).restrict (ball (0 : Space d) R)) →
      ∀ (A : Set (Space d)), MeasurableSet A →
        A ⊆ ball (0 : Space d) r →
        a * r ^ (d : ℝ) ≤ (volume : Measure (Space d)).real A →
        (∀ᵐ x ∂((volume : Measure (Space d)).restrict A),
          m * r ^ s ≤ ψ x) →
        (∀ᵐ x ∂((volume : Measure (Space d)).restrict
          (ball (0 : Space d) r)), |ψ x| ≤ P * r ^ s) →
      let qSmall : ℝ :=
        (∫ t in Ioo (-(r ^ (2 * s))) 0,
          ∫ x in ball (0 : Space d) r, u (t, x) * ψ x) /
          (r ^ (2 * s) * ∫ x in ball (0 : Space d) r, ψ x ^ 2)
      let qLarge : ℝ :=
        (∫ t in Ioo (-(R ^ (2 * s))) 0,
          ∫ x in ball (0 : Space d) R, u (t, x) * ψ x) /
          (R ^ (2 * s) * ∫ x in ball (0 : Space d) R, ψ x ^ 2)
      ∀ E : ℝ, 0 ≤ E →
        (∀ᵐ z ∂((volume : Measure (SpaceTime d)).restrict
          (Ioo (-(R ^ (2 * s))) 0 ×ˢ ball (0 : Space d) R)),
          |u z - qLarge * ψ z.2| ≤ E) →
        |qSmall - qLarge| ≤ C * E * r ^ (-s) := by
  obtain ⟨C, hC, hRatio⟩ := parabolic_projection_profile_ratio_bound_exists hd (s := s) hP hm ha
  refine ⟨C, hC, ?_⟩
  intro r R hr hrR u huR ψ hψR A hAmeas hAr hAreal hψlower hψupper
  let B := ball (0 : Space d) r
  let mrs : ℝ := m * r ^ s
  have hmr : 0 < mrs := mul_pos hm (Real.rpow_pos_of_pos hr _)
  have hψSmall : MemLp ψ 2 ((volume : Measure (Space d)).restrict B) :=
    hψR.mono_measure (Measure.restrict_mono_set _ (ball_subset_ball hrR))
  obtain ⟨hApos, hratio⟩ := hRatio hr ψ hψSmall A hAmeas hAr hAreal hψlower hψupper
  have hprojection := parabolic_scalar_projection_two_scale_bound
    hs hr hrR u huR ψ hψR A hAmeas hAr hApos mrs hmr hψlower
  dsimp only at hprojection
  rcases hprojection with ⟨_hdenSmall, _hdenLarge, hprojectionBound⟩
  dsimp only
  intro E hE hresidual
  calc
    _ ≤ E * (∫ x in B, |ψ x| ∂volume) /
        (∫ x in B, ψ x ^ 2 ∂volume) := hprojectionBound E hE hresidual
    _ = E *
        ((∫ x in B, |ψ x| ∂volume) /
          (∫ x in B, ψ x ^ 2 ∂volume)) := by ring
    _ ≤ E * (C * r ^ (-s)) := mul_le_mul_of_nonneg_left hratio hE
    _ = C * E * r ^ (-s) := by ring

end MathLeanDirichletHeatKernelBounds.Internal

end
