/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.CompactTangentIntersectionCharts
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp

/-! Small exterior values of the projected stationary tangent residual. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter Metric Set DomainClosing
open scoped InnerProductSpace Topology

/-- The strict stationary expansion exponent permits a subcritical
boundary-height exponent whose curved-to-flat error is higher order. -/
theorem exists_stationary_tangent_strip_exponent {s α ε : ℝ}
    (hs : 0 < s) (hα : 0 < α) (hε : 0 < ε) (hεα : ε < α * s) :
    ∃ β : ℝ, 0 < β ∧ β < s ∧ s + ε < (1 + α) * β := by
  have hA : 0 < 1 + α := by positivity
  have h : (s + ε) / (1 + α) < s := by
    apply (div_lt_iff₀ hA).mpr
    nlinarith only [hεα]
  obtain ⟨β, hβ, hβs⟩ := exists_between h
  exact ⟨β, (div_pos (add_pos hs hε) hA).trans hβ, hβs,
    (mul_comm β (1 + α)) ▸ (div_lt_iff₀ hA).mp hβ⟩

/-- The projection has small data outside the curved and tangent
intersection. The common strict-envelope bound on its coefficient is
divided by that same envelope in the scaled residual. -/
theorem stationary_tangent_projected_residual_exterior_le
    {d : ℕ} {s α β ε R₀ C A P Q r R T q : ℝ}
    (hs : 0 < s) (hα : 0 < α) (hβ : 0 < β) (hβs : β ≤ s)
    (hR₀ : 0 < R₀) (hC : 0 ≤ C) (hA : 0 ≤ A) (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (hr : 0 < r) (hr₁ : r ≤ 1) (hR : 1 ≤ R) (hFit : r * R ≤ R₀)
    (hT : 1 ≤ T) (hq : |q| ≤ Q * T)
    {Ω : Set (Space d)} {z : Space d} (c : TangentIntersectionChart Ω z α R₀ C)
    (u B : Space d → ℝ)
    (hHeight : ∀ x ∈ ball (0 : Space d) R₀,
      |u (z + x)| ≤ A * boundaryDistance Ω (z + x) ^ β)
    (hZero : ∀ x ∈ ball (0 : Space d) R₀, z + x ∉ Ω → u (z + x) = 0)
    (hBZero : ∀ x, inner ℝ x c.normal ≤ 0 → B x = 0)
    (hB : ∀ x, 0 < inner ℝ x c.normal → |B x| ≤ P * (inner ℝ x c.normal) ^ s) :
    ∀ x ∈ ball (0 : Space d) R, ¬ (z + r • x ∈ Ω ∧ 0 < inner ℝ x c.normal) →
      |(u (z + r • x) - q * B (r • x)) / (r ^ (s + ε) * T)| ≤
        (A * C ^ β + Q * P * C ^ s) *
          (r ^ ((1 + α) * β - (s + ε)) * R ^ ((1 + α) * s)) := by
  intro x hx hxOut
  let p := (1 + α) * β
  let p' := (1 + α) * s
  let D := r ^ p * R ^ p'
  have hp : 0 < p := mul_pos (by positivity) hβ
  have hp' : 0 < p' := mul_pos (by positivity) hs
  have hpp : p ≤ p' := mul_le_mul_of_nonneg_left hβs (by positivity)
  have hRpos : 0 < R := zero_lt_one.trans_le hR
  have hD : 0 ≤ D := mul_nonneg (Real.rpow_nonneg hr.le _) (Real.rpow_nonneg hRpos.le _)
  have hNorm : ‖r • x‖ = r * ‖x‖ := by rw [norm_smul, Real.norm_of_nonneg hr.le]
  have hNormR : ‖r • x‖ < r * R := hNorm ▸ mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hx) hr
  have hxR₀ : r • x ∈ ball (0 : Space d) R₀ := mem_ball_zero_iff.mpr (hNormR.trans_le hFit)
  have hνScale : inner ℝ (r • x) c.normal = r * inner ℝ x c.normal := real_inner_smul_left _ _ _
  have hNormP : ‖r • x‖ ^ p ≤ D := by
    calc
      ‖r • x‖ ^ p ≤ (r * R) ^ p := Real.rpow_le_rpow (norm_nonneg _) hNormR.le hp.le
      _ = r ^ p * R ^ p := Real.mul_rpow hr.le hRpos.le
      _ ≤ D := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hR hpp)
        (Real.rpow_nonneg hr.le _)
  have hNormP' : ‖r • x‖ ^ p' ≤ D := by
    calc
      ‖r • x‖ ^ p' ≤ (r * R) ^ p' := Real.rpow_le_rpow (norm_nonneg _) hNormR.le hp'.le
      _ = r ^ p' * R ^ p' := Real.mul_rpow hr.le hRpos.le
      _ ≤ D := mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_ge hr hr₁ hpp) (Real.rpow_nonneg hRpos.le _)
  have huBound : |u (z + r • x)| ≤ (A * C ^ β) * D := by
    by_cases hxΩ : z + r • x ∈ Ω
    · have hxNonpos : inner ℝ x c.normal ≤ 0 := le_of_not_gt (fun h => hxOut ⟨hxΩ, h⟩)
      have hxScaled : inner ℝ (r • x) c.normal ≤ 0 := by
        rw [hνScale]
        exact mul_nonpos_of_nonneg_of_nonpos hr.le hxNonpos
      have hDepth := (c.mismatch_bounds hR₀).2 _ hxR₀ |>.1 hxΩ hxScaled
      calc
        |u (z + r • x)| ≤ A * boundaryDistance Ω (z + r • x) ^ β := hHeight _ hxR₀
        _ ≤ A * (C * ‖r • x‖ ^ (1 + α)) ^ β := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (boundaryDistance_nonneg _ _) hDepth hβ.le) hA
        _ = (A * C ^ β) * ‖r • x‖ ^ p := by
          rw [Real.mul_rpow hC (Real.rpow_nonneg (norm_nonneg _) _),
            ← Real.rpow_mul (norm_nonneg _), mul_assoc]
        _ ≤ _ := mul_le_mul_of_nonneg_left hNormP (mul_nonneg hA (Real.rpow_nonneg hC _))
    · rw [hZero _ hxR₀ hxΩ, abs_zero]
      exact mul_nonneg (mul_nonneg hA (Real.rpow_nonneg hC _)) hD
  have hBbound : |B (r • x)| ≤ (P * C ^ s) * D := by
    by_cases hxPos : 0 < inner ℝ x c.normal
    · have hxΩ : z + r • x ∉ Ω := fun h => hxOut ⟨h, hxPos⟩
      have hxScaled : 0 < inner ℝ (r • x) c.normal := by
        rw [hνScale]
        exact mul_pos hr hxPos
      have hDepth := (c.mismatch_bounds hR₀).2 _ hxR₀ |>.2 hxΩ hxScaled.le
      calc
        |B (r • x)| ≤ P * (inner ℝ (r • x) c.normal) ^ s := hB _ hxScaled
        _ ≤ P * (C * ‖r • x‖ ^ (1 + α)) ^ s :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hxScaled.le hDepth hs.le) hP
        _ = (P * C ^ s) * ‖r • x‖ ^ p' := by
          rw [Real.mul_rpow hC (Real.rpow_nonneg (norm_nonneg _) _),
            ← Real.rpow_mul (norm_nonneg _), mul_assoc]
        _ ≤ _ := mul_le_mul_of_nonneg_left hNormP' (mul_nonneg hP (Real.rpow_nonneg hC _))
    · have hxScaled : inner ℝ (r • x) c.normal ≤ 0 := by
        rw [hνScale]
        exact mul_nonpos_of_nonneg_of_nonpos hr.le (le_of_not_gt hxPos)
      rw [hBZero _ hxScaled, abs_zero]
      exact mul_nonneg (mul_nonneg hP (Real.rpow_nonneg hC _)) hD
  have hTpos : 0 < T := zero_lt_one.trans_le hT
  have hNum : |u (z + r • x) - q * B (r • x)| ≤ (A * C ^ β + Q * P * C ^ s) * D * T := by
    calc
      _ ≤ |u (z + r • x)| + |q| * |B (r • x)| := by
        simpa only [sub_zero, zero_sub, abs_neg, abs_mul] using
          abs_sub_le (u (z + r • x)) 0 (q * B (r • x))
      _ ≤ (A * C ^ β) * D + (Q * T) * ((P * C ^ s) * D) :=
        add_le_add huBound (mul_le_mul hq hBbound (abs_nonneg _)
          (mul_nonneg hQ hTpos.le))
      _ ≤ (A * C ^ β) * D * T + (Q * T) * ((P * C ^ s) * D) :=
        add_le_add (le_mul_of_one_le_right
          (mul_nonneg (mul_nonneg hA (Real.rpow_nonneg hC _)) hD) hT) le_rfl
      _ = _ := by ring
  have hDen : 0 < r ^ (s + ε) * T := mul_pos (Real.rpow_pos_of_pos hr _) hTpos
  rw [abs_div, abs_of_pos hDen]
  apply (div_le_iff₀ hDen).mpr
  refine hNum.trans_eq ?_
  have he : r ^ p = r ^ (p - (s + ε)) * r ^ (s + ε) := by
    rw [← Real.rpow_add hr, sub_add_cancel]
  dsimp only [D]
  rw [he]
  ring

/-- For a positive exterior decay exponent, choose one diverging
comparison scale whose physical radius still tends to zero and whose
enlarged-ball exterior budget still tends to zero. -/
theorem exists_growing_stationary_tangent_strip_radii
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (r : ℕ → ℝ)
    (hr : ∀ n, 0 < r n) (hrLim : Tendsto r atTop (𝓝 0)) :
    ∃ R : ℕ → ℝ, (∀ n, 0 < R n) ∧ Tendsto R atTop atTop ∧
      Tendsto (fun n => r n * R n) atTop (𝓝 0) ∧
      Tendsto (fun n => r n ^ a * R n ^ b) atTop (𝓝 0) := by
  let δ := min (1 / 2 : ℝ) (a / (2 * b))
  have hδ : 0 < δ := lt_min (by norm_num) (div_pos ha (by positivity))
  have hδ₂ : δ ≤ 1 / 2 := min_le_left _ _
  have hδa : δ * b ≤ a / 2 := by
    have h := (le_div_iff₀ (show 0 < 2 * b by positivity)).mp (min_le_right
      (1 / 2 : ℝ) (a / (2 * b)))
    change δ * (2 * b) ≤ a at h
    linarith only [h]
  let R (n : ℕ) := (r n) ^ (-δ)
  refine ⟨R, fun n => Real.rpow_pos_of_pos (hr n) _, ?_, ?_, ?_⟩
  · have hrWithin : Tendsto r atTop (𝓝[>] (0 : ℝ)) :=
      tendsto_nhdsWithin_iff.mpr ⟨hrLim, Eventually.of_forall hr⟩
    exact (tendsto_rpow_neg_nhdsGT_zero (neg_lt_zero.mpr hδ)).comp hrWithin
  · have hExpo : 0 < 1 - δ := by linarith only [hδ₂]
    apply (hrLim.rpow_const_nhds_zero hExpo).congr'
    filter_upwards [] with n
    change (r n) ^ (1 - δ) = r n * (r n) ^ (-δ)
    rw [sub_eq_add_neg, Real.rpow_add (hr n), Real.rpow_one]
  · have hExpo : 0 < a - δ * b := by linarith only [ha, hδa]
    apply (hrLim.rpow_const_nhds_zero hExpo).congr'
    filter_upwards [] with n
    change (r n) ^ (a - δ * b) = (r n) ^ a * ((r n) ^ (-δ)) ^ b
    rw [← Real.rpow_mul (hr n).le, neg_mul, ← Real.rpow_add (hr n), sub_eq_add_neg]


end MathLeanDirichletHeatKernelBounds.Internal.Elliptic
