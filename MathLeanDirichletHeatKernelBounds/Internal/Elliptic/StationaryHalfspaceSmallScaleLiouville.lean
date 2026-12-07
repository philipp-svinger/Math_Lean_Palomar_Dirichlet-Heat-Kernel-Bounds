/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.FlatHalfspaceLiouville
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.NormalizedUniqueNaturalNormalBarrier

/-! Classification and vanishing above the boundary order at the origin. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Metric Set
open scoped ENNReal InnerProductSpace Topology

/-- A classified stationary half-space profile with subcritical global
growth and a strictly higher local order than `s` at the origin is zero. -/
theorem flat_halfspace_liouville_of_higher_local_order
    {d : ℕ} (hd : 0 < d) {s lower upper β q : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hlower : 0 < lower) (hupper : lower ≤ upper)
    (hβ : s ≤ β) (hβ₂ : β < 2 * s) (hq : s < q)
    (K₀ : Space d → Space d → ℝ≥0∞)
    (hK : IsEllipticKernel s lower upper (fun _ : ℝ => K₀))
    (hTrans : ∀ x y a, K₀ (x + a) (y + a) = K₀ x y)
    (ν : Space d) (hν : ‖ν‖ = 1) (u : Space d → ℝ) (hu : Continuous u)
    (huLocal : ∀ L : ℝ, 0 < L → MemLocalEnergy s (ball (0 : Space d) L) (ball 0 L) u)
    (huZero : ∀ x, inner ℝ x ν ≤ 0 → u x = 0)
    (huForm : ∀ R : ℝ, 0 < R →
      ∀ p : HsZero d s ({x | 0 < inner ℝ x ν} ∩ ball (0 : Space d) R),
        energyForm (fun _ : ℝ => K₀) 0 u (Hs.toL2 s (p : Hs d s)) = 0)
    (A : ℝ) (hA : 0 ≤ A) (hGrowth : ∀ x, |u x| ≤ A * (1 + ‖x‖ ^ β))
    (M : ℝ) (hSmall : ∀ x ∈ closedBall (0 : Space d) 1, |u x| ≤ M * ‖x‖ ^ q) :
    u = 0 := by
  obtain ⟨b, a, hB, hNonneg, hNorm, hZero, hLocal, hTail, hForm, huB⟩ :=
    (flat_halfspace_liouville hd hs hs₁ hlower hupper (hs.trans_le hβ) hβ₂
      K₀ hK hTrans ν hν u hu huLocal huZero huForm A hA hGrowth).2 hβ
  let B (x : Space d) := b (PiLp.single 2 (0 : Fin 1) (inner ℝ x ν))
  obtain ⟨c, P, hc, _, hFactory⟩ :=
    exists_normalized_unique_natural_normal_barrier_uniform_dimension hs hs₁ hlower hupper
  obtain ⟨b₀, -, -, -, -, hPower, -, -, -, -, -, hUnique⟩ :=
    hFactory d hd K₀ hK hTrans ν hν
  have hB₀ : B = fun x => b₀ (PiLp.single 2 (0 : Fin 1) (inner ℝ x ν)) :=
    hUnique B hB hNonneg hZero hLocal hTail hForm hNorm
  have hRay (t : ℝ) (ht : 0 < t) (ht₁ : t ≤ 1) : |a| * c ≤ M * t ^ (q - s) := by
    have hνt : ‖t • ν‖ = t := by rw [norm_smul, hν, mul_one, Real.norm_eq_abs, abs_of_pos ht]
    have hInner : inner ℝ (t • ν) ν = t := by
      rw [real_inner_smul_left, real_inner_self_eq_norm_sq, hν]
      ring
    have hBLower : c * t ^ s ≤ B (t • ν) := by
      rw [hB₀]
      have hInnerPos : 0 < inner ℝ (t • ν) ν := by rwa [hInner]
      simpa only [hInner] using (hPower (t • ν) hInnerPos).1
    have hBound := hSmall (t • ν) (mem_closedBall_zero_iff.mpr (hνt.trans_le ht₁))
    have hId : u (t • ν) = a * B (t • ν) := congrFun huB (t • ν)
    rw [hId, hνt, abs_mul, abs_of_nonneg (hNonneg _)] at hBound
    have h := (mul_le_mul_of_nonneg_left hBLower (abs_nonneg a)).trans hBound
    rw [← mul_assoc] at h
    apply (le_div_iff₀ (Real.rpow_pos_of_pos ht s)).2 h |>.trans_eq
    rw [Real.rpow_sub ht]
    ring
  let r (n : ℕ) := (1 : ℝ) / ((n : ℝ) + 1)
  have hr (n : ℕ) : 0 < r n := by dsimp only [r]; positivity
  have hr₁ (n : ℕ) : r n ≤ 1 :=
    (div_le_one (by positivity)).mpr (le_add_of_nonneg_left (Nat.cast_nonneg n))
  have hrLim : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hLimit : Tendsto (fun n => M * r n ^ (q - s)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (hrLim.rpow_const_nhds_zero (sub_pos.mpr hq)).const_mul M
  have h := ge_of_tendsto hLimit (Eventually.of_forall fun n => hRay (r n) (hr n) (hr₁ n))
  have ha : a = 0 := by
    by_contra hn
    exact (not_lt_of_ge h) (mul_pos (abs_pos.mpr hn) hc)
  rw [huB, ha, zero_smul]

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic
