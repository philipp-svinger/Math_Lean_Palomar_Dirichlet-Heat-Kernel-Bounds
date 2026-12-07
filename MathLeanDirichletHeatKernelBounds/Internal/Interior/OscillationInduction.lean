/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Interior.ControlledOscillationStep
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Geometric iteration of the controlled oscillation step. The original-scale
range and signed tail invariants are the only base inputs. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open MeasureTheory Metric Set
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ENNReal

/-- Iterate the controlled oscillation step with its data-only constants. Every
later range and both later signed tail invariants are obtained by applying the
one-step theorem to the preceding actual state. -/
theorem publicWeak_controlled_oscillation_induction_exists
    {d : ℕ} (hd : 0 < d) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (lambda Lambda : ℝ) (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda) :
    ∃ eta Gamma theta : ℝ,
      0 < eta ∧ eta < 1 ∧ 0 < Gamma ∧
      (d : ℝ) * (volume : Measure (Space d)).real (ball 0 1) / (2 * s) + 1 ≤ Gamma ∧
      0 < theta ∧ theta < 1 ∧
      ∀ p : ℝ≥0∞, 2 ≤ p →
      ∀ t0 : ℝ, ∀ x0 : Space d, ∀ R : ℝ, 0 < R →
      ∀ K : Kernel d, IsEllipticKernel s lambda Lambda K →
      ∀ u : SpaceTime d → ℝ,
        IsWeakSolution s K (Ioo (t0 - R ^ (2 * s)) t0)
          (ball x0 R) u (fun _ => 0) →
        tailTimeNorm p (Ioo (t0 - R ^ (2 * s)) t0) s (R / 2) x0 u < ∞ →
      ∀ m0 omega0 : ℝ, 0 < omega0 →
        (∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict
          (Ioo (t0 - R ^ (2 * s)) t0 ×ˢ ball x0 R),
          m0 ≤ u z ∧ u z ≤ m0 + omega0) →
        (∀ᵐ t ∂(volume : Measure ℝ).restrict
          (Ioo (t0 - R ^ (2 * s)) t0),
          tail s R x0 (fun z => negativePart (u z - m0)) t ≤
            ENNReal.ofReal (Gamma * omega0)) →
        (∀ᵐ t ∂(volume : Measure ℝ).restrict
          (Ioo (t0 - R ^ (2 * s)) t0),
          tail s R x0 (fun z => negativePart (m0 + omega0 - u z)) t ≤
            ENNReal.ofReal (Gamma * omega0)) →
        ∃ levels : ℕ → ℝ,
          levels 0 = m0 ∧
          (∀ n : ℕ,
            0 ≤ levels (n + 1) - levels n ∧
            levels (n + 1) - levels n ≤
              eta / 4 * ((1 - eta / 4) ^ n * omega0)) ∧
          (∀ n : ℕ,
            levels (n + 1) + (1 - eta / 4) ^ (n + 1) * omega0 ≤
              levels n + (1 - eta / 4) ^ n * omega0) ∧
          ∀ n : ℕ,
            IsWeakSolution s K
              (Ioo (t0 - (theta ^ n * R) ^ (2 * s)) t0)
              (ball x0 (theta ^ n * R)) u (fun _ => 0) ∧
            tailTimeNorm p (Ioo (t0 - (theta ^ n * R) ^ (2 * s)) t0)
              s ((theta ^ n * R) / 2) x0 u < ∞ ∧
            (∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict
              (Ioo (t0 - (theta ^ n * R) ^ (2 * s)) t0 ×ˢ
                ball x0 (theta ^ n * R)),
              levels n ≤ u z ∧
                u z ≤ levels n + (1 - eta / 4) ^ n * omega0) ∧
            (∀ᵐ t ∂(volume : Measure ℝ).restrict
              (Ioo (t0 - (theta ^ n * R) ^ (2 * s)) t0),
              tail s (theta ^ n * R) x0
                (fun z => negativePart (u z - levels n)) t ≤
                  ENNReal.ofReal (Gamma * ((1 - eta / 4) ^ n * omega0))) ∧
            (∀ᵐ t ∂(volume : Measure ℝ).restrict
              (Ioo (t0 - (theta ^ n * R) ^ (2 * s)) t0),
              tail s (theta ^ n * R) x0
                (fun z => negativePart
                  (levels n + (1 - eta / 4) ^ n * omega0 - u z)) t ≤
                  ENNReal.ofReal (Gamma * ((1 - eta / 4) ^ n * omega0))) := by
  obtain ⟨eta, Gamma, theta, heta, heta1, hGamma, hGammaC,
      htheta, htheta1, hstep⟩ :=
    publicWeak_controlled_oscillation_step_exists
      hd hs0 hs1 lambda Lambda hlambda hLambda
  refine ⟨eta, Gamma, theta, heta, heta1, hGamma, hGammaC,
    htheta, htheta1, ?_⟩
  intro p hp t0 x0 R hR K hK u hWeak hTail m0 omega0 hOmega
    hRange hLowerTail hUpperTail
  let q : ℝ := 1 - eta / 4
  let rad : ℕ → ℝ := fun n => theta ^ n * R
  let width : ℕ → ℝ := fun n => q ^ n * omega0
  let time : ℕ → Set ℝ := fun n => Ioo (t0 - rad n ^ (2 * s)) t0
  let P : ℕ → ℝ → Prop := fun n lower =>
    IsWeakSolution s K (time n) (ball x0 (rad n)) u (fun _ => 0) ∧
    tailTimeNorm p (time n) s (rad n / 2) x0 u < ∞ ∧
    (∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict
      (time n ×ˢ ball x0 (rad n)),
      lower ≤ u z ∧ u z ≤ lower + width n) ∧
    (∀ᵐ t ∂(volume : Measure ℝ).restrict (time n),
      tail s (rad n) x0
        (fun z => negativePart (u z - lower)) t ≤
          ENNReal.ofReal (Gamma * width n)) ∧
    (∀ᵐ t ∂(volume : Measure ℝ).restrict (time n),
      tail s (rad n) x0
        (fun z => negativePart (lower + width n - u z)) t ≤
          ENNReal.ofReal (Gamma * width n))
  have hq : 0 < q := by
    dsimp [q]
    linarith
  have hrad_succ (n : ℕ) : rad (n + 1) = theta * rad n := by
    dsimp [rad]
    rw [pow_succ]
    ring
  have hwidth_succ (n : ℕ) : width (n + 1) = q * width n := by
    dsimp [width]
    rw [pow_succ]
    ring
  have hrad_pos (n : ℕ) : 0 < rad n := by
    dsimp [rad]
    exact mul_pos (pow_pos htheta n) hR
  have hwidth_pos (n : ℕ) : 0 < width n := by
    dsimp [width]
    exact mul_pos (pow_pos hq n) hOmega
  have hP0 : P 0 m0 := by
    dsimp [P, time, rad, width]
    simp only [pow_zero, one_mul]
    exact ⟨hWeak, hTail, hRange, hLowerTail, hUpperTail⟩
  have hnext (n : ℕ) (lower : ℝ) (hstate : P n lower) :
      ∃ upper : ℝ,
        P (n + 1) upper ∧
        0 ≤ upper - lower ∧
        upper - lower ≤ eta / 4 * width n := by
    rcases hstate with ⟨hweakN, htailN, hrangeN, hlowerN, hupperN⟩
    obtain ⟨upper, hlevel, hlevelUpper, hweakNext, htailNext,
        hrangeNext, hlowerNext, hupperNext⟩ :=
      hstep p hp t0 x0 (rad n) (hrad_pos n) K hK u hweakN htailN
        lower (width n) (hwidth_pos n) hrangeN hlowerN hupperN
    have hstateNext : P (n + 1) upper := by
      unfold P
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · simpa only [time, hrad_succ] using hweakNext
      · simpa only [time, hrad_succ] using htailNext
      · simpa only [time, hrad_succ, hwidth_succ, q] using hrangeNext
      · simpa only [time, hrad_succ, hwidth_succ, q] using hlowerNext
      · simpa only [time, hrad_succ, hwidth_succ, q] using hupperNext
    refine ⟨upper, hstateNext, sub_nonneg.mpr hlevel, ?_⟩
    linarith [hlevelUpper]
  let advance : (n : ℕ) → {lower : ℝ // P n lower} →
      {lower : ℝ // P (n + 1) lower} :=
    fun n state =>
      let h := hnext n state.val state.property
      ⟨Classical.choose h, (Classical.choose_spec h).1⟩
  let states : (n : ℕ) → {lower : ℝ // P n lower} :=
    Nat.rec (motive := fun n => {lower : ℝ // P n lower})
      ⟨m0, hP0⟩ advance
  let levels : ℕ → ℝ := fun n => (states n).val
  have hstepLevels (n : ℕ) :
      0 ≤ levels (n + 1) - levels n ∧
      levels (n + 1) - levels n ≤ eta / 4 * width n := by
    change
      0 ≤ (advance n (states n)).val - (states n).val ∧
      (advance n (states n)).val - (states n).val ≤ eta / 4 * width n
    dsimp only [advance]
    let h := hnext n (states n).val (states n).property
    exact (Classical.choose_spec h).2
  refine ⟨levels, ?_, ?_, ?_, ?_⟩
  · change (states 0).val = m0
    rfl
  · intro n
    rcases hstepLevels n with ⟨hmono, hdrift⟩
    exact ⟨hmono, by simpa only [width, q] using hdrift⟩
  · intro n
    have hdrift := (hstepLevels n).2
    have hnested : levels (n + 1) + width (n + 1) ≤
        levels n + width n := by
      rw [hwidth_succ]
      dsimp [q] at hdrift ⊢
      linarith
    simpa only [levels, width, q] using hnested
  · intro n
    simpa only [P, time, rad, width, levels, q] using
      (states n).property

end MathLeanDirichletHeatKernelBounds.Internal.Interior
