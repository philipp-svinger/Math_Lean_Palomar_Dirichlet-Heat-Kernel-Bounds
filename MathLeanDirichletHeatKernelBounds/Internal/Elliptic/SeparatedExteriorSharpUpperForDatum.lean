/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.ZeroExteriorSpace
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.EnergyForm
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.BoundaryDistance
public import MathLeanDirichletHeatKernelBounds.Interface.Definitions
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.SeparatedExteriorEnergySolution
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.SeparatedExteriorBoundaryContinuity
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.StationarySharpBoundaryUpper
import Mathlib.Analysis.Calculus.ContDiff.RCLike

import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.SmoothExteriorHarmonic

/-! The global sharp upper estimate for any fixed separated exterior datum. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open MeasureTheory Metric Set
open scoped ENNReal

/-- Every fixed smooth separated datum has its literal stationary exterior
solution with the same global sharp spatial modulus. -/
theorem separated_exterior_harmonic_sharp_upper_for_datum_exists
    {d : ℕ} {s lower upper α : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hlower : 0 < lower) (hupper : lower ≤ upper) (hα : 0 < α) (hαs : α < s)
    (D : Set (Space d)) (hD : IsC1AlphaDomain α D) (hSmall : D ⊆ ball 0 2)
    (g : Space d → ℝ) (hg : ContDiff ℝ (↑(⊤ : ℕ∞)) g) (hgCompact : HasCompactSupport g)
    (hgRange : ∀ x, 0 ≤ g x ∧ g x ≤ 1) (hgZero : ∀ x ∈ ball (0 : Space d) 3, g x = 0) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (K : Space d → Space d → ℝ≥0∞),
        IsEllipticKernel s lower upper (fun _ : ℝ => K) →
        (∀ x y a, K (x + a) (y + a) = K x y) →
      ∃ u : Space d → ℝ, MemHs s u ∧ Continuous u ∧
        (∀ x ∉ D, u x = g x) ∧ (∀ x ∈ ball (0 : Space d) 3 \ D, u x = 0) ∧
        (∀ x, 0 ≤ u x ∧ u x ≤ 1) ∧
        (∀ p : HsZero d s D, energyForm (fun _ : ℝ => K) 0 u (Hs.toL2 s (p : Hs d s)) = 0) ∧
        (∀ v : Space d → ℝ, MemHs s v → v =ᵐ[volume.restrict Dᶜ] g →
          (∀ p : HsZero d s D, energyForm (fun _ : ℝ => K) 0 v (Hs.toL2 s (p : Hs d s)) = 0) →
          v =ᵐ[volume] u) ∧
        (∀ x y, |u x - u y| ≤ C * ‖x - y‖ ^ s) ∧
        ∀ x ∈ D, u x ≤ C * boundaryDistance D x ^ s := by
  have hd : 0 < d := by
    exact_mod_cast (lt_trans (mul_pos (by norm_num : (0 : ℝ) < 2) hs) hds)
  obtain ⟨L, hLip⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hgCompact hg (by simp)
  have hgHolder (x y : Space d) : |g x - g y| ≤ ((L : ℝ) + 1) * ‖x - y‖ ^ s := by
    by_cases h : ‖x - y‖ ≤ 1
    · have hLip' : |g x - g y| ≤ (L : ℝ) * ‖x - y‖ := by
        simpa only [dist_eq_norm, Real.norm_eq_abs] using hLip.dist_le_mul x y
      have hPow : ‖x - y‖ ≤ ‖x - y‖ ^ s := by
        by_cases hz : ‖x - y‖ = 0
        · rw [hz, Real.zero_rpow hs.ne']
        · simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge
            (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)) h hs₁.le
      exact hLip'.trans (mul_le_mul (le_add_of_nonneg_right zero_le_one) hPow
        (norm_nonneg _) (by positivity))
    · have habs : |g x - g y| ≤ 1 :=
        abs_le.mpr ⟨by linarith only [(hgRange x).1, (hgRange y).2],
          by linarith only [(hgRange x).2, (hgRange y).1]⟩
      exact habs.trans (by
        simpa only [one_mul] using mul_le_mul
          (show (1 : ℝ) ≤ (L : ℝ) + 1 from le_add_of_nonneg_left L.coe_nonneg) (Real.one_le_rpow
            (le_of_not_ge h) hs.le)
          zero_le_one (by positivity))
  obtain ⟨A, hA, hUpper⟩ := bounded_stationary_harmonic_distance_height_s_exists
    hs hs₁ hds hlower hupper hα hαs D hD hSmall
  obtain ⟨H, hH, hHolder⟩ := stationary_harmonic_separated_holder_of_depth_exists
    hd hs hs₁ hlower hupper
  let C := H * (A + 1) + ((L : ℝ) + 1) + A
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro K hK hTrans
  obtain ⟨u, hu, huInt, huExt, huRange, _, huEq, huUnique⟩ :=
    smooth_compact_exterior_harmonic_exists_unique_ae hd hs hs₁ hlower hupper K hK hTrans
      D hD.1 (isBounded_ball.subset hSmall) g hg hgCompact hgRange
  have huZero (x : Space d) (hx : x ∈ ball 0 3 \ D) : u x = 0 :=
    (huExt x hx.2).trans (hgZero x hx.1)
  have huBound (x : Space d) : |u x| ≤ 1 := by
    rw [abs_of_nonneg (huRange x).1]
    exact (huRange x).2
  have huC := stationary_harmonic_continuous_of_c1Alpha_zero_near_boundary
    hs hs₁ hds hlower hupper hα K hK hTrans D hD hSmall u g hu huInt hg.continuous
    huExt huZero huBound huEq
  have hDepth := hUpper K hK hTrans u hu huC huBound huZero huEq
  have hMod := hHolder K hK hTrans D hD.1 hSmall u g hu huC huBound huExt hgZero huEq A hA.le hDepth
  refine ⟨u, hu, huC, huExt, huZero, huRange, huEq, huUnique, ?_, ?_⟩
  · intro x y
    calc
      |u x - u y| ≤ |(u x - g x) - (u y - g y)| + |g x - g y| := by
        convert abs_add_le ((u x - g x) - (u y - g y)) (g x - g y) using 2; ring
      _ ≤ H * (A + 1) * ‖x - y‖ ^ s + ((L : ℝ) + 1) * ‖x - y‖ ^ s :=
        add_le_add (hMod x y) (hgHolder x y)
      _ ≤ C * ‖x - y‖ ^ s := by
        rw [← add_mul]
        exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hA.le)
          (Real.rpow_nonneg (norm_nonneg _) _)
  · intro x hx
    exact (le_abs_self _).trans ((hDepth x hx).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left (by positivity)) (Real.rpow_nonneg (boundaryDistance_nonneg _ _) _)))

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic
