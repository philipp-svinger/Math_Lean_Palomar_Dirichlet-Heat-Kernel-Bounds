/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.StationaryPhysicalFullHarnack
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.HarmonicInteractionLiftRestriction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! A fixed finite physical-ball chain extends stationary Harnack to the
closed ball needed by the one-phase blow-up geometry. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open MeasureTheory Set Metric
open scoped ENNReal
open MathLeanDirichletHeatKernelBounds.Internal
open MathLeanDirichletHeatKernelBounds.Internal.Variational

/-- The stationary interior Harnack comparison reaches every point of the
closed ball of radius `7R/8`. The constant is fixed before the physical
center, radius, kernel, and harmonic lift. -/
theorem elliptic_stationary_interior_harnack_chain_exists
    {d : ℕ} (hd : 0 < d) {s lambda Lambda : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1)
    (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (x₀ : Space d) (R : ℝ), 0 < R →
      ∀ (K0 : Space d → Space d → ℝ≥0∞),
      IsEllipticKernel s lambda Lambda (fun _ : ℝ => K0) →
      ∀ (u : InteractionLift d s (ball x₀ R)),
      (∀ p : HsZero d s (ball x₀ R),
        energyForm (fun _ : ℝ => K0) 0 u
          (Hs.toL2 s (p : Hs d s)) = 0) →
      (∀ᵐ x ∂(volume : Measure (Space d)), 0 ≤ u x) →
      ContinuousOn (u : Space d → ℝ) (ball x₀ R) →
      ∀ z ∈ closedBall x₀ (7 * R / 8),
        u x₀ ≤ C * u z := by
  obtain ⟨Cstep, hCstep, hstepFactory⟩ :=
    elliptic_stationary_physical_full_harnack_exists
      hd hs0 hs1 hlambda hLambda
  refine ⟨Cstep ^ 256, pow_pos hCstep _, ?_⟩
  intro x₀ R hR K0 hK u hform hnonneg hcontinuous z hz
  let δ : Space d := (256 : ℝ)⁻¹ • (z - x₀)
  let p : ℕ → Space d := fun i => x₀ + (i : ℝ) • δ
  let r : ℝ := R / 32
  have htarget : dist z x₀ ≤ 7 * R / 8 := by
    simpa only [Metric.mem_closedBall] using hz
  have hδnorm : ‖δ‖ = dist z x₀ / 256 := by
    dsimp [δ]
    rw [norm_smul, Real.norm_eq_abs,
      abs_of_pos (by norm_num : 0 < (256 : ℝ)⁻¹), dist_eq_norm]
    ring
  have hpointdist (i : ℕ) :
      dist (p i) x₀ = (i : ℝ) * (dist z x₀ / 256) := by
    calc
      dist (p i) x₀ = ‖(i : ℝ) • δ‖ := by simp [p, dist_eq_norm]
      _ = (i : ℝ) * ‖δ‖ := by
        rw [norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (Nat.cast_nonneg i)]
      _ = (i : ℝ) * (dist z x₀ / 256) := by rw [hδnorm]
  have hpointBound (i : ℕ) (hi : i ≤ 256) :
      dist (p i) x₀ ≤ 7 * R / 8 := by
    have hcast : (i : ℝ) ≤ 256 := by exact_mod_cast hi
    have hweight : (i : ℝ) / 256 ≤ 1 := by
      calc
        (i : ℝ) / 256 ≤ 256 / 256 :=
          div_le_div_of_nonneg_right hcast (by norm_num)
        _ = 1 := by norm_num
    calc
      dist (p i) x₀ = (i : ℝ) * (dist z x₀ / 256) := hpointdist i
      _ = ((i : ℝ) / 256) * dist z x₀ := by ring
      _ ≤ 1 * dist z x₀ := mul_le_mul_of_nonneg_right hweight dist_nonneg
      _ ≤ 7 * R / 8 := by simpa using htarget
  have houterSubset (i : ℕ) (hi : i ≤ 256) :
      ball (p i) (R / 14) ⊆ ball x₀ R := by
    have hmargin : R / 14 + 7 * R / 8 < R := by nlinarith [hR]
    intro y hy
    have hyi : dist y (p i) < R / 14 := Metric.mem_ball.mp hy
    apply Metric.mem_ball.mpr
    calc
      dist y x₀ ≤ dist y (p i) + dist (p i) x₀ := dist_triangle y (p i) x₀
      _ < R / 14 + 7 * R / 8 :=
        add_lt_add_of_lt_of_le hyi (hpointBound i hi)
      _ < R := hmargin
  have hr : 0 < r := by dsimp [r]; linarith [hR]
  have hscale : 16 * r / 7 = R / 14 := by dsimp [r]; ring
  have hradius : r / 8 = R / 256 := by dsimp [r]; ring
  have hrOuter : r ≤ R / 14 := by dsimp [r]; nlinarith [hR]
  have hzltR : dist z x₀ < R := by nlinarith [htarget, hR]
  have hsucc (i : ℕ) : p (i + 1) = p i + δ := by
    simp only [p, Nat.cast_add, Nat.cast_one]
    rw [add_smul, one_smul]
    exact (add_assoc _ _ _).symm
  have hstepdist (i : ℕ) :
      dist (p i) (p (i + 1)) = dist z x₀ / 256 := by
    rw [hsucc i]
    calc
      dist (p i) (p i + δ) = ‖δ‖ := by simp [dist_eq_norm]
      _ = dist z x₀ / 256 := hδnorm
  have hinnerSubset (i : ℕ) (hi : i ≤ 256) :
      ball (p i) r ⊆ ball x₀ R := by
    intro y hy
    apply houterSubset i hi
    apply Metric.mem_ball.mpr
    exact lt_of_lt_of_le (Metric.mem_ball.mp hy) hrOuter
  have hlocalCompare (i : ℕ) (hi : i < 256) :
      u (p i) ≤ Cstep * u (p (i + 1)) := by
    have hiBound : i ≤ 256 := Nat.le_of_lt hi
    have hDomain : ball (p i) (16 * r / 7) ⊆ ball x₀ R := by
      rw [hscale]
      exact houterSubset i hiBound
    obtain ⟨v, hvfun, hvform⟩ :=
      exists_harmonic_interactionLift_restrict
        (K := fun _ : ℝ => K0) (t := 0)
        (D := ball (p i) (16 * r / 7)) (E := ball x₀ R)
        hDomain u hform
    have hvnonneg :
        ∀ᵐ x ∂(volume : Measure (Space d)), 0 ≤ v x := by
      filter_upwards [hnonneg] with x hx
      rw [hvfun x]
      exact hx
    have hvcontinuous :
        ContinuousOn (v : Space d → ℝ) (ball (p i) r) := by
      have hucontinuous :
          ContinuousOn (u : Space d → ℝ) (ball (p i) r) :=
        hcontinuous.mono (hinnerSubset i hiBound)
      have hfun : (v : Space d → ℝ) = (u : Space d → ℝ) := funext hvfun
      rw [hfun]
      exact hucontinuous
    have hlocal := hstepFactory (p i) r hr K0 hK v hvform hvnonneg hvcontinuous
    have hcenter : p i ∈ ball (p i) (r / 8) := by
      apply Metric.mem_ball.mpr
      simpa only [dist_self] using div_pos hr (by norm_num)
    have hnext : p (i + 1) ∈ ball (p i) (r / 8) := by
      apply Metric.mem_ball.mpr
      rw [dist_comm (p (i + 1)) (p i), hstepdist i, hradius]
      nlinarith [htarget, hR]
    have hpair := hlocal (p i) hcenter (p (i + 1)) hnext
    simpa only [hvfun] using hpair
  have hiter : ∀ i : ℕ, i ≤ 256 →
      u (p 0) ≤ Cstep ^ i * u (p i) := by
    intro i
    induction i with
    | zero =>
        intro _
        simp [p]
    | succ i ih =>
        intro hi
        have hiLt : i < 256 := Nat.lt_of_succ_le hi
        have hiBound : i ≤ 256 := Nat.le_of_lt hiLt
        have hprevious := ih hiBound
        have hnext := hlocalCompare i hiLt
        calc
          u (p 0) ≤ Cstep ^ i * u (p i) := hprevious
          _ ≤ Cstep ^ i * (Cstep * u (p (i + 1))) :=
            mul_le_mul_of_nonneg_left hnext (pow_nonneg hCstep.le i)
          _ = Cstep ^ (i + 1) * u (p (i + 1)) := by
            rw [pow_succ]
            ring
  have hp0 : p 0 = x₀ := by simp [p]
  have hp256 : p 256 = z := by
    simp [p, δ, smul_smul]
  have hlast := hiter 256 le_rfl
  simpa only [hp0, hp256] using hlast

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic
