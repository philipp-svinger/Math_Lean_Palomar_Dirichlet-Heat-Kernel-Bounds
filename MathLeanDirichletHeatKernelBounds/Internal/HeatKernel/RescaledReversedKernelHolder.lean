/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.KernelScaling
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! The exact local Hölder condition for a rescaled, time-reversed kernel. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

open Set Metric
open MathLeanDirichletHeatKernelBounds.Internal

/-- The reverse-time Hölder adapter on the normalized backward unit cylinder.

The original kernel is only assumed Hölder on `(0,1) × Ω'`. The two-sided
time window accounts for the normalized past shift, and the `2R` spatial
buffer contains both rescaled base points after their common shift. -/
theorem rescaled_reversed_kernel_holder_on_unit_cylinder
    {d : ℕ} {s σ upper a b t₀ R : ℝ}
    {x₀ : Space d} {Ω' : Set (Space d)} {K : Kernel d}
    (hs : 0 < s) (hσ : 0 < σ) (hupper : 0 ≤ upper)
    (hH : IsHolderKernelOn s σ upper (Ioo (0 : ℝ) 1 ×ˢ Ω') K)
    (hR : 0 < R) (hR1 : R ≤ 1)
    (hTime : Ioo (a + b - t₀) (a + b - t₀ + 2 * R ^ (2 * s)) ⊆ Ioo 0 1)
    (hSpace : ball x₀ (2 * R) ⊆ Ω')
    (O : Space d ≃ₗᵢ[ℝ] Space d) :
    IsHolderKernelOn s σ upper (cylinder s univ 1)
      (rescaleKernel (reverseKernel a b K) s t₀ x₀ R hR O) := by
  let e : ℝ := 2 * s
  let m : ℝ := (d : ℝ) + 2 * s
  let p : ℝ := R ^ e
  have he : 0 < e := by dsimp [e]; positivity
  have hp : 0 < p := by dsimp [p]; exact Real.rpow_pos_of_pos hR _
  have hp1 : p ≤ 1 := by
    simpa only [p, e] using
      Real.rpow_le_one hR.le hR1 (show 0 ≤ 2 * s by positivity)
  have hmR : 0 < R ^ m := by
    dsimp [m]
    exact Real.rpow_pos_of_pos hR _
  have hqnonneg : 0 ≤ R ^ ((d : ℝ) + 2 * s) := hmR.le
  intro t x y hx hy hxy τ hτ h hh
  change t ∈ Ioo (-(1 : ℝ) ^ (2 * s)) 0 ∧
    x ∈ univ ∩ ball (0 : Space d) 1 at hx
  change t ∈ Ioo (-(1 : ℝ) ^ (2 * s)) 0 ∧
    y ∈ univ ∩ ball (0 : Space d) 1 at hy
  have ht : t ∈ Ioo (-1 : ℝ) 0 := by simpa using hx.1
  have hx0 : x ∈ ball (0 : Space d) 1 := hx.2.2
  have hy0 : y ∈ ball (0 : Space d) 1 := hy.2.2
  have htτ : t + τ ∈ Ioo (-2 : ℝ) 0 := by
    rcases ht with ⟨htlo, hthi⟩
    rcases hτ with ⟨hτlo, hτhi⟩
    exact ⟨by linarith, by linarith⟩
  have hmulLo : -2 * p < p * (t + τ) := by
    have hmul := mul_lt_mul_of_pos_left htτ.1 hp
    nlinarith only [hmul]
  have hmulHi : p * (t + τ) < 0 := mul_neg_of_pos_of_neg hp htτ.2
  have hwindow :
      a + b - (t₀ + p * (t + τ)) ∈
        Ioo (a + b - t₀) (a + b - t₀ + 2 * p) := by
    constructor <;> linarith
  have hsourceTime :
      a + b - (timeAffine t₀ R s hR t + p * τ) ∈ Ioo (0 : ℝ) 1 := by
    have htimeSum : timeAffine t₀ R s hR t + p * τ = t₀ + p * (t + τ) := by
      rw [timeAffine_apply]
      dsimp [p, e]
      ring
    rw [htimeSum]
    exact hTime (by simpa [p, e] using hwindow)
  have hhN : ‖h‖ < 1 := by
    simpa only [Metric.mem_ball, dist_zero_right] using hh
  have hspatialBuffer (z : Space d) (hz : z ∈ ball (0 : Space d) 1) :
      spatialAffine x₀ R hR O z + R • O h ∈ ball x₀ (2 * R) := by
    have hzN : ‖z‖ < 1 := by
      simpa only [Metric.mem_ball, dist_zero_right] using hz
    have hident :
        (spatialAffine x₀ R hR O z + R • O h) - x₀ = R • O (z + h) := by
      calc
        (spatialAffine x₀ R hR O z + R • O h) - x₀ =
            R • O z + R • O h := by
          simp only [spatialAffine_apply]
          abel
        _ = R • (O z + O h) := by rw [smul_add]
        _ = R • O (z + h) := by rw [map_add]
    have hnormIdent := congrArg norm hident
    change dist (spatialAffine x₀ R hR O z + R • O h) x₀ < 2 * R
    rw [dist_eq_norm]
    calc
      ‖(spatialAffine x₀ R hR O z + R • O h) - x₀‖ =
          ‖R • O (z + h)‖ := hnormIdent
      _ = R * ‖O (z + h)‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR]
      _ = R * ‖z + h‖ := by rw [O.norm_map]
      _ ≤ R * (‖z‖ + ‖h‖) :=
        mul_le_mul_of_nonneg_left (norm_add_le _ _) hR.le
      _ < R * (1 + 1) := mul_lt_mul_of_pos_left (by linarith) hR
      _ = 2 * R := by ring
  have hshift : R • O h ∈ ball (0 : Space d) 1 := by
    rw [Metric.mem_ball, dist_zero_right]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR, O.norm_map]
    exact (mul_le_of_le_one_left (norm_nonneg h) hR1).trans_lt hhN
  have hτscaled : p * τ ∈ Ioc (-1 : ℝ) 0 := by
    rcases hτ with ⟨hτlo, hτhi⟩
    constructor
    · have hminus : -1 ≤ -p := by linarith
      have hmul : -p < p * τ := by
        simpa using mul_lt_mul_of_pos_left hτlo hp
      exact hminus.trans_lt hmul
    · exact mul_nonpos_of_nonneg_of_nonpos hp.le hτhi
  have hxy' : spatialAffine x₀ R hR O x ≠ spatialAffine x₀ R hR O y :=
    (spatialAffine x₀ R hR O).injective.ne hxy
  have hxSource :
      (a + b - (timeAffine t₀ R s hR t + p * τ),
        spatialAffine x₀ R hR O x + R • O h) ∈ Ioo (0 : ℝ) 1 ×ˢ Ω' :=
    ⟨hsourceTime, hSpace (hspatialBuffer x hx0)⟩
  have hySource :
      (a + b - (timeAffine t₀ R s hR t + p * τ),
        spatialAffine x₀ R hR O y + R • O h) ∈ Ioo (0 : ℝ) 1 ×ˢ Ω' :=
    ⟨hsourceTime, hSpace (hspatialBuffer y hy0)⟩
  have hreverse := reverseKernel_holder_restricted hH a b
    (timeAffine t₀ R s hR t) (p * τ)
    (spatialAffine x₀ R hR O x) (spatialAffine x₀ R hR O y) (R • O h)
    hxSource hySource hxy' hτscaled hshift
  have hnorm : ‖R • O h‖ = R * ‖h‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR, O.norm_map]
  have habs : |p * τ| = p * |τ| := by rw [abs_mul, abs_of_pos hp]
  have hpτ : |p * τ| ^ (σ / e) = R ^ σ * |τ| ^ (σ / e) := by
    rw [habs, Real.mul_rpow hp.le (abs_nonneg τ), ← Real.rpow_mul hR.le]
    congr 1
    dsimp [e]
    field_simp
  have hph : ‖R • O h‖ ^ σ = R ^ σ * ‖h‖ ^ σ := by
    rw [hnorm, Real.mul_rpow hR.le (norm_nonneg h)]
  have hd :
      ‖spatialAffine x₀ R hR O x - spatialAffine x₀ R hR O y‖ =
        R * ‖x - y‖ := by
    simpa only [dist_eq_norm] using spatialAffine_dist x₀ R hR O x y
  have hn : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have hden : ‖x - y‖ ^ m ≠ 0 := (Real.rpow_pos_of_pos hn _).ne'
  have hfactor :
      R ^ m * (upper * (‖R • O h‖ ^ σ + |p * τ| ^ (σ / e)) /
        ‖spatialAffine x₀ R hR O x - spatialAffine x₀ R hR O y‖ ^ m) =
      (upper * R ^ σ) * (‖h‖ ^ σ + |τ| ^ (σ / e)) / ‖x - y‖ ^ m := by
    rw [hph, hpτ, hd, Real.mul_rpow hR.le hn.le]
    field_simp
  have htimeShift : timeAffine t₀ R s hR (t + τ) =
      timeAffine t₀ R s hR t + p * τ := by
    rw [timeAffine_apply, timeAffine_apply]
    dsimp [p, e]
    ring
  have hspaceShift (z : Space d) :
      spatialAffine x₀ R hR O (z + h) =
        spatialAffine x₀ R hR O z + R • O h := by
    simp only [spatialAffine_apply, map_add, smul_add]
    abel
  have hscale :
      |(rescaleKernel (reverseKernel a b K) s t₀ x₀ R hR O
          (t + τ) (x + h) (y + h)).toReal -
        (rescaleKernel (reverseKernel a b K) s t₀ x₀ R hR O t x y).toReal| =
        R ^ m * |(reverseKernel a b K (timeAffine t₀ R s hR t + p * τ)
            (spatialAffine x₀ R hR O x + R • O h)
            (spatialAffine x₀ R hR O y + R • O h)).toReal -
          (reverseKernel a b K (timeAffine t₀ R s hR t)
            (spatialAffine x₀ R hR O x) (spatialAffine x₀ R hR O y)).toReal| := by
    simp [rescaleKernel, ENNReal.toReal_mul, ENNReal.toReal_ofReal hqnonneg,
      htimeShift, hspaceShift, ← mul_sub, abs_mul, abs_of_pos hmR, m]
  calc
    _ = R ^ m * |(reverseKernel a b K (timeAffine t₀ R s hR t + p * τ)
          (spatialAffine x₀ R hR O x + R • O h)
          (spatialAffine x₀ R hR O y + R • O h)).toReal -
        (reverseKernel a b K (timeAffine t₀ R s hR t)
          (spatialAffine x₀ R hR O x) (spatialAffine x₀ R hR O y)).toReal| := hscale
    _ ≤ R ^ m * (upper * (‖R • O h‖ ^ σ + |p * τ| ^ (σ / e)) /
        ‖spatialAffine x₀ R hR O x - spatialAffine x₀ R hR O y‖ ^ m) := by
      have hscaled := mul_le_mul_of_nonneg_left hreverse
        (Real.rpow_nonneg hR.le m)
      simpa only [m, e] using hscaled
    _ = (upper * R ^ σ) * (‖h‖ ^ σ + |τ| ^ (σ / e)) / ‖x - y‖ ^ m := hfactor
    _ ≤ upper * (‖h‖ ^ σ + |τ| ^ (σ / e)) / ‖x - y‖ ^ m := by
      have hpowσ : R ^ σ ≤ 1 := Real.rpow_le_one hR.le hR1 hσ.le
      have hterms : 0 ≤ ‖h‖ ^ σ + |τ| ^ (σ / e) := by positivity
      have hdenNonneg : 0 ≤ ‖x - y‖ ^ m := Real.rpow_nonneg (norm_nonneg _) _
      apply div_le_div_of_nonneg_right _ hdenNonneg
      exact mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_right hupper hpowσ) hterms

end MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

end
