/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Interior.OscillationInduction
public import MathLeanDirichletHeatKernelBounds.Internal.Interior.InitialOscillationTailBounds
import Mathlib.Order.Monotone.Basic
import Mathlib.Tactic.Linarith

/-! A bounded unforced weak solution starts the actual quadratic oscillation
iteration without a caller-supplied range or signed-tail invariant. The
initial ordinary tail is relocated from the original half-radius datum, and
the base tail producer uses its actual temporal infinity norm. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open MeasureTheory Metric Set
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ENNReal

private theorem nested_standard_cylinder_subset
    {d : ℕ} {s t0 R theta : ℝ} (hs : 0 < s) (x0 : Space d) (hR : 0 < R)
    (htheta : 0 < theta) (htheta1 : theta < 1) (n : ℕ) :
    Ioo (t0 - (theta ^ n * R) ^ (2 * s)) t0 ×ˢ
        ball x0 (theta ^ n * R) ⊆
      Ioo (t0 - R ^ (2 * s)) t0 ×ˢ ball x0 R := by
  have hpow : theta ^ n ≤ 1 := by
    induction n with
    | zero => simp
    | succ n ih =>
        rw [pow_succ]
        calc
          theta ^ n * theta ≤ 1 * theta :=
            mul_le_mul_of_nonneg_right ih htheta.le
          _ ≤ 1 * 1 :=
            mul_le_mul_of_nonneg_left htheta1.le zero_le_one
          _ = 1 := one_mul 1
  have hradius : 0 < theta ^ n * R := mul_pos (pow_pos htheta n) hR
  have hradius_le : theta ^ n * R ≤ R := by
    calc
      theta ^ n * R ≤ 1 * R := mul_le_mul_of_nonneg_right hpow hR.le
      _ = R := one_mul R
  have htime : (theta ^ n * R) ^ (2 * s) ≤ R ^ (2 * s) :=
    Real.rpow_le_rpow hradius.le hradius_le (by linarith)
  intro z hz
  rcases z with ⟨t, x⟩
  rcases hz with ⟨ht, hx⟩
  exact ⟨⟨by linarith [ht.1, htime], ht.2⟩,
    ball_subset_ball hradius_le hx⟩

/-- Bounded unforced solutions have an actual geometric oscillation sequence.
The data-only contraction parameters precede the cylinder and solution. The
initial signed-tail bounds are obtained internally from the actual finite
extended infinity-tail norm and the local absolute bound. -/
theorem publicWeak_bounded_oscillation_decay_exists
    {d : ℕ} (hd : 0 < d) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (lambda Lambda : ℝ) (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda) :
    ∃ eta theta : ℝ,
      0 < eta ∧ eta < 1 ∧ 0 < theta ∧ theta < 1 ∧
      ∀ t0 : ℝ, ∀ x0 : Space d, ∀ R : ℝ, 0 < R →
      ∀ K : Kernel d, IsEllipticKernel s lambda Lambda K →
      ∀ u : SpaceTime d → ℝ,
        IsWeakSolution s K (Ioo (t0 - R ^ (2 * s)) t0)
          (ball x0 R) u (fun _ => 0) →
        tailTimeNorm ∞ (Ioo (t0 - R ^ (2 * s)) t0) s (R / 2) x0 u < ∞ →
        ∀ A : ℝ, 0 ≤ A →
        (∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict
          (Ioo (t0 - R ^ (2 * s)) t0 ×ˢ ball x0 R), |u z| ≤ A) →
        ∃ levels : ℕ → ℝ,
          levels 0 = -A ∧
          Monotone levels ∧
          Antitone (fun n => levels n + (1 - eta / 4) ^ n *
            (2 * A + (tailTimeNorm ∞
              (Ioo (t0 - R ^ (2 * s)) t0) s R x0 u).toReal)) ∧
          ∀ n : ℕ,
            ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict
              (Ioo (t0 - (theta ^ n * R) ^ (2 * s)) t0 ×ˢ
                ball x0 (theta ^ n * R)),
              levels n ≤ u z ∧
                u z ≤ levels n + (1 - eta / 4) ^ n *
                  (2 * A + (tailTimeNorm ∞
                    (Ioo (t0 - R ^ (2 * s)) t0) s R x0 u).toReal) := by
  obtain ⟨eta, Gamma, theta, heta, heta1, hGamma, hGammaC,
      htheta, htheta1, hiterate⟩ :=
    publicWeak_controlled_oscillation_induction_exists
      hd hs0 hs1 lambda Lambda hlambda hLambda
  refine ⟨eta, theta, heta, heta1, htheta, htheta1, ?_⟩
  intro t0 x0 R hR K hK u hWeak hTail A hA hlocal
  let I : Set ℝ := Ioo (t0 - R ^ (2 * s)) t0
  let tailSize : ℝ := (tailTimeNorm ∞ I s R x0 u).toReal
  let omega : ℝ := 2 * A + tailSize
  have hp : (1 : ℝ≥0∞) ≤ ∞ := by simp
  have hTailR : tailTimeNorm ∞ I s R x0 u < ∞ := by
    dsimp only [I]
    exact publicWeak_physical_ordinaryTailTimeNorm_lt_top
      hd hs0 x0 R hR K u (fun _ => 0) hWeak ∞ hp hTail x0 R hR
  have hu : AEStronglyMeasurable u
      ((volume : Measure (SpaceTime d)).restrict
        (I ×ˢ (univ : Set (Space d)))) := hWeak.2.2.2.1
  have hInitial := initial_oscillation_signed_tail_bounds
    hd hs0 hR Gamma hGammaC I x0 A hA u hu hTailR hlocal
  have htailSize : 0 ≤ tailSize := by
    dsimp only [tailSize, I]
    exact hInitial.1
  have hOmega : 0 ≤ omega := by
    dsimp only [omega]
    linarith
  have hRange0 := hInitial.2.2.1
  have hSigned0 := hInitial.2.2.2
  by_cases hOmegaZero : omega = 0
  · have hsumZero : 2 * A + tailSize = 0 := by
      dsimp only [omega] at hOmegaZero
      exact hOmegaZero
    have hAZero : A = 0 := by
      nlinarith [hA, htailSize, hsumZero]
    have htailSizeZero : tailSize = 0 := by
      nlinarith [hA, htailSize, hsumZero]
    have hsumZero' : 2 * A + tailSize = 0 := by
      rw [hAZero, htailSizeZero]
      ring
    refine ⟨fun _ => 0, ?_, monotone_const, ?_, ?_⟩
    · simp [hAZero]
    · change Antitone (fun n : ℕ => (0 : ℝ) + (1 - eta / 4) ^ n * (2 * A + tailSize))
      rw [hsumZero']
      simpa only [mul_zero, add_zero] using
        (antitone_const : Antitone (fun _ : ℕ => (0 : ℝ)))
    · intro n
      have hlocalN :
          ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict
            (Ioo (t0 - (theta ^ n * R) ^ (2 * s)) t0 ×ˢ
              ball x0 (theta ^ n * R)), |u z| ≤ A :=
        hlocal.filter_mono (ae_mono (Measure.restrict_mono
          (nested_standard_cylinder_subset hs0 x0 hR htheta htheta1 n) le_rfl))
      filter_upwards [hlocalN] with z hz
      have habs := abs_le.mp hz
      rw [hAZero] at habs
      constructor
      · simpa only [neg_zero] using habs.1
      · change u z ≤ 0 + (1 - eta / 4) ^ n *
          (2 * A + tailSize)
        rw [hsumZero']
        simp only [mul_zero, add_zero]
        exact habs.2
  · have hOmegaPos : 0 < omega := lt_of_le_of_ne hOmega (Ne.symm hOmegaZero)
    obtain ⟨levels, hlevels0, hsteps, hnested, hall⟩ :=
      hiterate ∞ (by simp) t0 x0 R hR K hK u hWeak hTail
        (-A) omega hOmegaPos hRange0
        (hSigned0.mono fun _ hz => hz.1) (hSigned0.mono fun _ hz => hz.2)
    have hmonotone : Monotone levels :=
      monotone_nat_of_le_succ (fun n => by
        have h := (hsteps n).1
        linarith)
    have hantitone :
        Antitone (fun n => levels n + (1 - eta / 4) ^ n * omega) :=
      antitone_nat_of_succ_le hnested
    refine ⟨levels, hlevels0, hmonotone, ?_, ?_⟩
    · simpa only [omega, tailSize, I] using hantitone
    · intro n
      exact (hall n).2.2.1

end MathLeanDirichletHeatKernelBounds.Internal.Interior
