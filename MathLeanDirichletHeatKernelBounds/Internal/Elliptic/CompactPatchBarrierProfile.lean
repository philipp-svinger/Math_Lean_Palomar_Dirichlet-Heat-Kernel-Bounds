/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.CompactPatchProjectionMass
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.AffineAuxiliaryCap

/-! Uniform projection data from the dilation of a single stationary barrier. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open MeasureTheory Metric Set

/-- A fixed auxiliary barrier has structural projection data in every small
boundary-centered dilation. Its exact rescaling has the same global spatial
Hölder constant and grows at most as the order-`s` power of the radius. -/
theorem compact_patch_barrier_profile_exists
    {d : ℕ} (hd : 0 < d) {s α p H : ℝ}
    (hs : 0 < s) (hp : 0 < p) (hH : 0 < H)
    {Ω D E : Set (Space d)} (hΩ : IsC1AlphaDomain α Ω) (hα : 0 < α)
    (h₀ : (0 : Space d) ∈ frontier Ω) (hE : IsCompact E)
    (hEF : E ⊆ frontier Ω) (hEB : E ⊆ ball (0 : Space d) (1 / 4))
    (hIn : Ω ∩ ball 0 1 ⊆ D) (hOut : D ⊆ Ω) :
    ∃ a₀ m b : ℝ, 0 < a₀ ∧ a₀ ≤ 1 / 4 ∧ 0 < m ∧ 0 < b ∧
      ∀ ψ : Space d → ℝ, Continuous ψ →
      (∀ x ∈ ball (0 : Space d) 3 \ D, ψ x = 0) →
      (∀ x y, |ψ x - ψ y| ≤ H * ‖x - y‖ ^ s) →
      (∀ x ∈ D, p * boundaryDistance D x ^ s ≤ ψ x) →
      ∀ c ∈ E, ∀ a : ℝ, 0 < a → a ≤ a₀ →
        let φ (x : Space d) := ψ (c + a • x) / a ^ s
        (∀ x y, |φ x - φ y| ≤ H * ‖x - y‖ ^ s) ∧
        (∀ x, |φ x| ≤ H * ‖x‖ ^ s) ∧
        (∀ x ∈ ball (0 : Space d) 1, c + a • x ∉ Ω → φ x = 0) ∧
        MemLp φ 2 (volume.restrict (ball (0 : Space d) 1)) ∧
        ∀ r : ℝ, 0 < r → r < 1 →
          (∀ᵐ x ∂((volume : Measure (Space d)).restrict (ball (0 : Space d) r)),
            |φ x| ≤ H * r ^ s) ∧
          ∃ A : Set (Space d), MeasurableSet A ∧ A ⊆ ball 0 r ∧
            b * r ^ (d : ℝ) ≤ (volume : Measure (Space d)).real A ∧
            ∀ᵐ x ∂((volume : Measure (Space d)).restrict A), m * r ^ s ≤ φ x := by
  obtain ⟨a₀, θ, b, ha₀, ha₀cap, hθ, hb, hMass⟩ :=
    compact_patch_projection_mass_exists hd hΩ hα hE hEF
  let m := p * θ ^ s
  have hm : 0 < m := mul_pos hp (Real.rpow_pos_of_pos hθ _)
  refine ⟨a₀, m, b, ha₀, ha₀cap, hm, hb, ?_⟩
  intro ψ hψc hZero hHold hLow c hc a ha haCap φ
  have haP : 0 < a ^ s := Real.rpow_pos_of_pos ha _
  have hcΩ : c ∉ Ω := by
    have hf := hEF hc
    rw [hΩ.1.frontier_eq] at hf
    exact hf.2
  have hcBall : c ∈ ball (0 : Space d) (1 / 4) := hEB hc
  have hcz : ψ c = 0 := hZero c
    ⟨ball_subset_ball (by norm_num) hcBall, fun hcD => hcΩ (hOut hcD)⟩
  have hFit (x : Space d) (hx : x ∈ ball (0 : Space d) 1) :
      c + a • x ∈ ball (0 : Space d) (1 / 2) := by
    apply mem_ball_zero_iff.mpr
    have hcN := mem_ball_zero_iff.mp hcBall
    have hxN := mem_ball_zero_iff.mp hx
    have hsN : ‖a • x‖ < (1 / 4 : ℝ) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos ha]
      exact ((mul_lt_mul_of_pos_left hxN ha).trans_le
        (by rw [mul_one]; exact haCap.trans ha₀cap))
    exact (norm_add_le _ _).trans_lt (by linarith only [hcN, hsN])
  have hφH (x y : Space d) : |φ x - φ y| ≤ H * ‖x - y‖ ^ s := by
    change |ψ (c + a • x) / a ^ s - ψ (c + a • y) / a ^ s| ≤ _
    rw [← sub_div, abs_div, abs_of_pos haP, div_le_iff₀ haP]
    have h := hHold (c + a • x) (c + a • y)
    rw [add_sub_add_left_eq_sub, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos ha,
      Real.mul_rpow ha.le (norm_nonneg _)] at h
    exact h.trans_eq (by ring)
  have hφ0 : φ 0 = 0 := by
    change ψ (c + a • 0) / a ^ s = 0
    rw [smul_zero, add_zero, hcz, zero_div]
  have hGrowth (x : Space d) : |φ x| ≤ H * ‖x‖ ^ s := by
    simpa only [hφ0, sub_zero] using hφH x 0
  have haCont : Continuous (fun x : Space d => c + a • x) :=
    continuous_const.add (continuous_id.const_smul a)
  have hφc : Continuous φ := (hψc.comp haCont).div_const (a ^ s)
  have hBound (r : ℝ) :
      ∀ᵐ x ∂((volume : Measure (Space d)).restrict (ball (0 : Space d) r)),
        |φ x| ≤ H * r ^ s := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    exact (hGrowth x).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (norm_nonneg _) (mem_ball_zero_iff.mp hx).le hs.le) hH.le)
  have hφLp : MemLp φ 2 (volume.restrict (ball (0 : Space d) 1)) := by
    have : IsFiniteMeasure ((volume : Measure (Space d)).restrict (ball (0 : Space d) 1)) :=
      isFiniteMeasure_restrict.mpr measure_ball_ne_top
    exact MemLp.of_bound hφc.aestronglyMeasurable H (by
      simpa only [Real.norm_eq_abs, Real.one_rpow, mul_one] using hBound 1)
  refine ⟨hφH, hGrowth, ?_, hφLp, ?_⟩
  · intro x hx hNot
    change ψ (c + a • x) / a ^ s = 0
    rw [hZero (c + a • x) ⟨ball_subset_ball (by norm_num) (hFit x hx),
      fun hD => hNot (hOut hD)⟩, zero_div]
  · intro r hr hr₁
    obtain ⟨A, hA, hSub, hVol, hDepth⟩ := hMass c hc a r ha haCap hr hr₁.le
    refine ⟨hBound r, A, hA, hSub, hVol, ?_⟩
    filter_upwards [ae_restrict_mem hA] with x hx
    obtain ⟨hxΩ, hDx⟩ := hDepth x hx
    have hxHalf := hFit x (ball_subset_ball hr₁.le (hSub hx))
    have hxIn := hIn ⟨hxΩ, ball_subset_ball (by norm_num) hxHalf⟩
    rw [DomainClosing.auxiliary_cap_boundaryDistance_eq hΩ h₀ hIn hOut _ hxHalf] at hDx
    change m * r ^ s ≤ ψ (c + a • x) / a ^ s
    apply (le_div_iff₀ haP).2
    have hDepthPow := Real.rpow_le_rpow
      (mul_nonneg hθ.le (mul_nonneg ha.le hr.le)) hDx hs.le
    rw [Real.mul_rpow hθ.le (mul_nonneg ha.le hr.le), Real.mul_rpow ha.le hr.le] at hDepthPow
    calc
      m * r ^ s * a ^ s = p * (θ ^ s * (a ^ s * r ^ s)) := by dsimp only [m]; ring
      _ ≤ p * boundaryDistance D (c + a • x) ^ s := mul_le_mul_of_nonneg_left hDepthPow hp.le
      _ ≤ ψ (c + a • x) := hLow _ hxIn

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic

end
