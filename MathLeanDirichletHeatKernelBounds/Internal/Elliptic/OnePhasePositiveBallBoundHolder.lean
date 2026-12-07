/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.OnePhasePositiveBallHolder
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.RadialIntegrals
import Mathlib.Tactic.Ring

/-! A local essential bound supplies the mass input for raw positive-ball
Hölder control of an actual one-phase minimum. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open MeasureTheory Set Metric
open Variational Elliptic
open scoped ENNReal

/-- A local essential upper bound on an actual one-phase minimum gives raw
Hölder control on a fixed inner fraction of any positive ball. The constants
precede the kernel, domain, minimum, and bound. -/
theorem onePhase_positive_ball_raw_holder_of_bound_exists
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ}
    (hs : 0 < s) (hs1 : s < 1) (hlower : 0 < lower)
    (hupper : lower ≤ upper) :
    ∃ rho C : ℝ, 0 < rho ∧ rho ≤ (1 / 16 : ℝ) ∧ 0 < C ∧
      ∀ (K0 : Space d → Space d → ℝ≥0∞),
        IsEllipticKernel s lower upper (fun _ => K0) →
      (∀ x y a : Space d, K0 (x+a) (y+a) = K0 x y) →
      ∀ (D : Set (Space d)), IsOpen D → Bornology.IsBounded D →
      ∀ (M : ℝ), 0 ≤ M → ∀ (u : InteractionLift d s D),
      (∀ z : InteractionLift d s D,
        (z : Space d → ℝ) =ᵐ[volume.restrict Dᶜ] (u : Space d → ℝ) →
        (∫ q in (Dᶜ ×ˢ Dᶜ)ᶜ, energyIntegrand (fun _ => K0) 0 u u q) +
          M * (volume (D ∩ {x | 0 < u x})).toReal ≤
        (∫ q in (Dᶜ ×ˢ Dᶜ)ᶜ, energyIntegrand (fun _ => K0) 0 z z q) +
          M * (volume (D ∩ {x | 0 < z x})).toReal) →
      (∀ᵐ x ∂volume, 0 ≤ u x) → ContinuousOn (u : Space d → ℝ) D →
      ∀ (x₀ : Space d) (R : ℝ), 0 < R → ball x₀ R ⊆ D →
      (∀ᵐ x ∂volume.restrict (ball x₀ R), 0 < u x) →
      ∀ H : ℝ, 0 ≤ H →
      (∀ᵐ x ∂volume.restrict (ball x₀ R), |u x| ≤ H) →
      ∀ x ∈ ball x₀ (rho*R), ∀ y ∈ ball x₀ (rho*R),
        |u x-u y| ≤ C*H*(‖x-y‖/R)^s := by
  obtain ⟨rho, C0, hrho, hrhoSmall, hC0, hholder⟩ :=
    onePhase_positive_ball_raw_holder_exists hd hs hs1 hlower hupper
  let V : ℝ := ((volume : Measure (Space d)) (ball (0 : Space d) 1)).toReal
  have hV : 0 < V := by
    simpa only [V, Measure.real_def] using unit_ball_volume_real_pos hd
  let C : ℝ := C0 * Real.sqrt V
  have hC : 0 < C := mul_pos hC0 (Real.sqrt_pos.2 hV)
  refine ⟨rho, C, hrho, hrhoSmall, hC, ?_⟩
  intro K0 hK htrans D hD hbD M hM u hminimum hnonneg hcont
    x₀ R hR hball hpositive H hH hbound
  let : IsFiniteMeasure (volume.restrict (ball x₀ R) : Measure (Space d)) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have huL2 : MemLp (u : Space d → ℝ) 2 (volume.restrict (ball x₀ R)) :=
    u.localEnergy.2.1.mono_measure (Measure.restrict_mono_set volume hball)
  have huSqInt : Integrable (fun x => ((u : Space d → ℝ) x) ^ 2)
      (volume.restrict (ball x₀ R)) := huL2.integrable_sq
  have hpoint : ∀ᵐ x ∂(volume : Measure (Space d)).restrict (ball x₀ R),
      ((u : Space d → ℝ) x) ^ 2 ≤ H ^ 2 := by
    filter_upwards [hbound] with x hx
    simpa only [sq_abs] using
      (pow_le_pow_left₀ (abs_nonneg ((u : Space d → ℝ) x)) hx 2)
  have hlocalMass :
      (∫ x in ball x₀ R, ((u : Space d → ℝ) x) ^ 2) ≤ H ^ 2 * V * R ^ d := by
    calc
      _ ≤ ∫ x, H ^ 2 ∂(volume.restrict (ball x₀ R)) := by
        apply integral_mono_ae huSqInt (integrable_const _)
        exact hpoint
      _ = H ^ 2 * V * R ^ d := by
        rw [integral_const, smul_eq_mul, measureReal_restrict_apply_univ,
          ball_volume_real_eq_radius_pow hd x₀ hR]
        simp only [V, Measure.real_def]
        ring
  let A : ℝ := H * Real.sqrt V
  have hA : 0 ≤ A := mul_nonneg hH (Real.sqrt_nonneg V)
  have hmass :
      (∫ x in ball x₀ R, ((u : Space d → ℝ) x) ^ 2) ≤ A ^ 2 * R ^ d := by
    calc
      _ ≤ H ^ 2 * V * R ^ d := hlocalMass
      _ = A ^ 2 * R ^ d := by
        dsimp only [A]
        rw [mul_pow, Real.sq_sqrt hV.le]
  have hraw := hholder K0 hK htrans D hD hbD M hM u hminimum
    hnonneg hcont x₀ R hR hball hpositive A hA hmass
  intro x hx y hy
  calc
    |(u : Space d → ℝ) x - u y| ≤ C0 * A * (‖x-y‖/R)^s := hraw x hx y hy
    _ = C * H * (‖x-y‖/R)^s := by
      dsimp only [C, A]
      ring

end MathLeanDirichletHeatKernelBounds.Internal
