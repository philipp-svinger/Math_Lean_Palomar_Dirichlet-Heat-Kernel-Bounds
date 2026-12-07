/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Interior.NegativeLowSetStep
import MathLeanDirichletHeatKernelBounds.Internal.Interior.NegativeIterationGeometry
import MathLeanDirichletHeatKernelBounds.Internal.Interior.DyadicLowSetAlgebra
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The actual normalized negative-level PDE low-set recurrence. -/

@[expose] public section
noncomputable section
namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open MeasureTheory Set
open MathLeanDirichletHeatKernelBounds.Internal
open MathLeanDirichletHeatKernelBounds.Internal.Variational
open scoped ENNReal

/-- The normalized actual low-set volumes satisfy a superlinear recurrence.
The numerical recurrence is derived here from the original weak equation. -/
theorem publicWeak_unit_negative_lowSet_recurrence_exists
    {d : ℕ} (hd : 0 < d) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (lambda Lambda : ℝ) (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda) :
    ∃ q C B : ℝ, 2 < q ∧ q < 4 ∧ 0 < C ∧ 1 < B ∧
      ∀ delta : ℝ, 0 < delta → delta ≤ 1 →
      ∀ (K : Kernel d), IsEllipticKernel s lambda Lambda K →
      ∀ u : SpaceTime d → ℝ,
        IsWeakSolution s K (Ioo (-delta) 0) (Metric.ball (0 : Space d) 1)
          u (fun _ => 0) →
        MemLp (fun t => (tail s (1 / 2) (0 : Space d) u t).toReal) 2
          (volume.restrict (Ioo (-delta) 0)) →
        (∀ᵐ z ∂volume.restrict
          (Ioo (-delta) 0 ×ˢ Metric.ball (0 : Space d) 1), 0 ≤ u z) →
      ∀ M : ℝ, 0 < M →
        (∀ᵐ t ∂volume.restrict (Ioo (-delta) 0),
          tail s (1 / 2) (0 : Space d) (fun z => negativePart (u z)) t ≤
            ENNReal.ofReal M) →
        let rho : ℕ → ℝ := fun n => 1 / 2 + (1 / 2 : ℝ) ^ (n + 1)
        let level : ℕ → ℝ := fun n => M / 2 + M * (1 / 2 : ℝ) ^ (n + 1)
        let Q : ℕ → Set (SpaceTime d) := fun n =>
          Ioo (-delta * rho n ^ (2 * s)) 0 ×ˢ Metric.ball (0 : Space d) (rho n)
        let Y : ℕ → ℝ := fun n =>
          (((volume : Measure (SpaceTime d)).restrict (Q n))
            {z | u z < level n}).toReal / delta
        (∀ n, 0 ≤ Y n) ∧
        (∀ n, Y (n + 1) ≤ C * delta ^ (-1 : ℝ) * B ^ n * (Y n) ^ (q / 2)) := by
  obtain ⟨q, Cstep, hq2, hq4, hCstep, hStep⟩ :=
    publicWeak_unit_negative_lowSet_step_exists hd hs0 hs1
      lambda Lambda hlambda hLambda
  have hD : 0 < (d : ℝ) + 2 := by positivity
  obtain ⟨C, B, hC, hB, hDyadic⟩ :=
    dyadic_low_set_scalar_step q ((d : ℝ) + 2) Cstep hq2 hD hCstep
  refine ⟨q, C, B, hq2, hq4, hC, hB, ?_⟩
  intro delta hdelta hdelta1 K hK u hu hTail2 hNonneg M hM hTailMinus
  let rho : ℕ → ℝ := fun n => 1 / 2 + (1 / 2 : ℝ) ^ (n + 1)
  let level : ℕ → ℝ := fun n => M / 2 + M * (1 / 2 : ℝ) ^ (n + 1)
  let Q : ℕ → Set (SpaceTime d) := fun n =>
    Ioo (-delta * rho n ^ (2 * s)) 0 ×ˢ Metric.ball (0 : Space d) (rho n)
  let mass : ℕ → ℝ := fun n =>
    (((volume : Measure (SpaceTime d)).restrict (Q n)) {z | u z < level n}).toReal
  change (∀ n, 0 ≤ mass n / delta) ∧
    (∀ n, mass (n + 1) / delta ≤
      C * delta ^ (-1 : ℝ) * B ^ n * (mass n / delta) ^ (q / 2))
  refine ⟨fun _ => div_nonneg ENNReal.toReal_nonneg hdelta.le, ?_⟩
  intro n
  obtain ⟨_, _, hGeom, _, _⟩ := negative_iteration_geometry M hM
  obtain ⟨hrho, hrhos, hsigma, hgap, hlevel, _, hlevelM, hlevelgap, hHalf⟩ := hGeom n
  have hk : 0 ≤ level n := (div_nonneg hM.le (by norm_num)).trans hHalf.le
  have h := hStep delta (rho (n + 1)) (rho n) hdelta hdelta1
    hrho hrhos hsigma K hK u hu hTail2 hNonneg M hM hTailMinus
    (level n) (level (n + 1)) hk hlevelM hlevel
  let scale : ℝ := delta ^ (-1 : ℝ) *
    (rho n - rho (n + 1)) ^ (-((d : ℝ) + 2)) * M ^ 2 * mass n
  have hscale : 0 ≤ scale := by dsimp [scale, mass]; positivity
  have hqhalf : 0 ≤ q / 2 := by linarith only [hq2]
  have hRHSfin : ENNReal.ofReal Cstep * (ENNReal.ofReal scale) ^ (q / 2) ≠ ∞ :=
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.rpow_lt_top_of_nonneg hqhalf ENNReal.ofReal_ne_top)).ne
  have hreal := ENNReal.toReal_mono hRHSfin h
  have hlevelPos : 0 ≤ level n - level (n + 1) := sub_nonneg.mpr hlevel.le
  have hreal' : (level n - level (n + 1)) ^ q * mass (n + 1) ≤
      Cstep * scale ^ (q / 2) := by
    simpa only [ENNReal.toReal_mul, ← ENNReal.toReal_rpow,
      ENNReal.toReal_ofReal hlevelPos, ENNReal.toReal_ofReal hCstep.le,
      ENNReal.toReal_ofReal hscale] using hreal
  have hgap' : rho n - rho (n + 1) = (1 / 2 : ℝ) ^ (n + 2) := hgap
  have hlevelgap' : level n - level (n + 1) =
      M * (1 / 2 : ℝ) ^ (n + 2) := hlevelgap
  have hscaled :
      (M * ((1 / 2 : ℝ) ^ (n + 2))) ^ q * mass (n + 1) ≤
        Cstep * (delta ^ (-1 : ℝ) *
          ((1 / 2 : ℝ) ^ (n + 2)) ^ (-((d : ℝ) + 2)) * M ^ 2 * mass n) ^ (q / 2) := by
    simpa only [scale, hlevelgap', hgap'] using hreal'
  have hmass := hDyadic delta M (mass n) (mass (n + 1)) n hdelta hM
    ENNReal.toReal_nonneg hscaled
  exact normalized_lowset_step q C B delta (mass n) (mass (n + 1)) n
    hdelta ENNReal.toReal_nonneg hmass

end MathLeanDirichletHeatKernelBounds.Internal.Interior
