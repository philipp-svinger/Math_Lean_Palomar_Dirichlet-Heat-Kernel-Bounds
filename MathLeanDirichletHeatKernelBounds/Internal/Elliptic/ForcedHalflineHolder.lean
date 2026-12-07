/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.FlatHalfspaceBoundaryPower
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.StationaryForcedBoundaryDistanceHolder
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.NaturalForcedSignedDirichletWeightedBound
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.FlatHalfspaceDistance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Sharp stationary Hölder regularity on the positive half-line. -/

public section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open MeasureTheory Metric Set Variational
open scoped ENNReal InnerProductSpace

private theorem norm_eq_abs_coord (x : Space 1) : ‖x‖ = |x 0| := by
  have h : PiLp.single 2 (0 : Fin 1) (x 0) = x := by
    ext i
    obtain rfl := Subsingleton.elim i (0 : Fin 1)
    exact PiLp.single_eq_same ..
  rw [← h, PiLp.norm_single, PiLp.single_eq_same, Real.norm_eq_abs]

/-- The actual forced equation in the unit positive half-ball bounds all pairs
in the three-fifths ball. Away from zero the depth is the positive coordinate. -/
theorem forced_halfline_unit_holder_exists {s lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hlower : 0 < lower) (hupper : lower ≤ upper) :
    ∃ C : ℝ, 0 < C ∧ ∀ (K₀ : Space 1 → Space 1 → ℝ≥0∞),
      IsEllipticKernel s lower upper (fun _ : ℝ => K₀) →
      (∀ x y a, K₀ (x + a) (y + a) = K₀ x y) →
      let H := {x : Space 1 | 0 < x 0}
      let U := H ∩ ball (0 : Space 1) 1
      ∀ (u : Space 1 → ℝ), Continuous u →
        (∀ r : ℝ, 0 < r → MemLocalEnergy s (ball (0 : Space 1) r) (ball 0 r) u) →
        weightedTailNorm s u < ⊤ →
        (∀ x ∈ ball (0 : Space 1) 1 \ H, u x = 0) →
      ∀ (f : Space 1 → ℝ), MemLp f ⊤ (volume.restrict U) →
        (∀ p : HsZero 1 s U, energyForm (fun _ : ℝ => K₀) 0 u (Hs.toL2 s (p : Hs 1 s)) =
          ∫ z in U, f z * (Hs.toL2 s (p : Hs 1 s)) z) →
      ∀ x ∈ ball (0 : Space 1) (3 / 5), ∀ y ∈ ball (0 : Space 1) (3 / 5),
        |u x - u y| ≤ C * ((weightedTailNorm s u).toReal +
          (eLpNorm f ⊤ (volume.restrict U)).toReal) * ‖x - y‖ ^ s := by
  obtain ⟨P, hP, hPower⟩ := natural_stationary_forced_flat_halfspace_boundary_power_exists
    (d := 1) Nat.zero_lt_one hs hs₁ hlower hupper
  obtain ⟨B, hB, hHeight⟩ :=
    elliptic_natural_stationary_forced_signed_dirichlet_weighted_pointwise_bound_exists
    (d := 1) Nat.zero_lt_one hs hs₁ hlower hupper
  obtain ⟨G, hG, hGlue⟩ := stationary_forced_boundary_holder_of_distance_power_exists
    (d := 1) Nat.zero_lt_one hs hs₁ hlower hupper s hs (lt_min (by linarith) hs₁)
  let m := (1 / 8 : ℝ) ^ s
  have hm : 0 < m := Real.rpow_pos_of_pos (by norm_num) _
  let A := max P (B / m)
  have hA : 0 < A := hP.trans_le (le_max_left _ _)
  refine ⟨G * (A + 1), mul_pos hG (by linarith), ?_⟩
  intro K₀ hK htrans H U u hu huLocal huTail huZero f hf hForm
  let ν : Space 1 := PiLp.single 2 (0 : Fin 1) 1
  have hν : ‖ν‖ = 1 := by simp [ν, PiLp.norm_single]
  have hcoord (z : Space 1) : inner ℝ z ν = z 0 := by simp [ν, PiLp.inner_apply, PiLp.single_apply]
  have hH : {x : Space 1 | 0 < inner ℝ x ν} = H := by
    ext x
    change 0 < inner ℝ x ν ↔ 0 < x 0
    rw [hcoord]
  have hopen : IsOpen H := hH ▸ isOpen_lt continuous_const (continuous_id.inner continuous_const)
  let W := (weightedTailNorm s u).toReal + (eLpNorm f ⊤ (volume.restrict U)).toReal
  have hW : 0 ≤ W := add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  have hsmall := hPower K₀ hK htrans ν hν
  dsimp only at hsmall
  rw [hH] at hsmall
  have hnear := hsmall u hu huLocal huTail huZero f hf hForm
  have hbig := hHeight H hopen K₀ hK u hu huLocal huTail f hf hForm
    (ae_restrict_of_forall_mem (measurableSet_ball.diff hopen.measurableSet) huZero)
  have hDepth (z : Space 1) (hz : z ∈ ball 0 (3 / 4)) :
      |u z| ≤ (A * W) * boundaryDistance H z ^ s := by
    by_cases hpos : 0 < z 0
    · have hdist : boundaryDistance H z = z 0 := by
        rw [← hH, boundaryDistance_open_halfspace ν hν, hcoord, max_eq_left hpos.le]
      rw [hdist]
      by_cases hn : z ∈ ball (0 : Space 1) (1 / 8)
      · have h := hnear z hn hpos
        rw [hcoord] at h
        exact h.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_left _ _) hW) (Real.rpow_nonneg hpos.le _))
      · have ht : 1 / 8 ≤ z 0 := by
          simpa only [mem_ball, dist_zero_right, norm_eq_abs_coord, abs_of_pos hpos, not_lt] using
            hn
        have hpow : m ≤ (z 0) ^ s := Real.rpow_le_rpow (by norm_num) ht hs.le
        have hBA : B ≤ A * (z 0) ^ s :=
          ((div_le_iff₀ hm).mp (le_max_right P (B / m))).trans
            (mul_le_mul_of_nonneg_left hpow hA.le)
        calc
          |u z| ≤ B * W := hbig z hz
          _ ≤ (A * (z 0) ^ s) * W := mul_le_mul_of_nonneg_right hBA hW
          _ = (A * W) * (z 0) ^ s := mul_right_comm ..
    · rw [huZero z ⟨ball_subset_ball (by norm_num : (3/4:ℝ) ≤ 1) hz, hpos⟩, abs_zero]
      exact mul_nonneg (mul_nonneg hA.le hW) (Real.rpow_nonneg (boundaryDistance_nonneg _ _) _)
  have heq : ball (0 : Space 1) 1 ∩ H = U := inter_comm _ _
  have hweak := natural_stationary_isWeakSolution_of_energyForm_eq_source Nat.zero_lt_one hs hs₁
    hlower hupper K₀ hK u hu huLocal huTail U (hopen.inter isOpen_ball)
    (isBounded_ball.subset inter_subset_right) f hf hForm
  have h := hGlue K₀ hK htrans H hopen (by change ¬ 0 < (0 : ℝ); exact lt_irrefl _)
    u f hu (heq.symm ▸ hf) (heq.symm ▸ hweak) (A * W) (mul_nonneg hA.le hW) hDepth
  intro x hx y hy
  have hpair := h x hx y hy
  rw [heq] at hpair
  calc
    _ ≤ G * (A * W + (weightedTailNorm s u).toReal +
      (eLpNorm f ⊤ (volume.restrict U)).toReal) * ‖x - y‖ ^ s := hpair
    _ = G * (A + 1) * W * ‖x - y‖ ^ s := by dsimp only [W]; ring

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic
