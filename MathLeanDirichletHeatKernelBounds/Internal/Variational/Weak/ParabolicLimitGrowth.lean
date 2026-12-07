/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Interface.Definitions
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-! Sharp growth persists under the actual local convergence. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open Filter MeasureTheory Set
open scoped ENNReal Topology

/-- Pass an eventual almost-everywhere bound to an almost-everywhere limit. -/
theorem ae_abs_le_of_eventual_ae_of_tendsto
    {A : Type*} [MeasurableSpace A] (μ : Measure A) (u : ℕ → A → ℝ)
    (v C : A → ℝ)
    (hLim : ∀ᵐ z ∂μ, Tendsto (fun n => u n z) atTop (𝓝 (v z)))
    (hHeight : ∀ᶠ n in atTop, ∀ᵐ z ∂μ, |u n z| ≤ C z) :
    ∀ᵐ z ∂μ, |v z| ≤ C z := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp hHeight
  have hAll : ∀ᵐ z ∂μ, ∀ n : ℕ, N ≤ n → |u n z| ≤ C z := ae_all_iff.mpr (fun n => by
    by_cases hn : N ≤ n
    · exact (hN n hn).mono fun _ hz _ => hz
    · exact Eventually.of_forall fun _ h => (hn h).elim)
  filter_upwards [hLim, hAll] with z hz hAz
  exact le_of_tendsto hz.abs (eventually_atTop.mpr ⟨N, hAz⟩)

/-- The sharp essential supremum bound survives on each original cylinder with
the same radius, exponent and constant. -/
theorem parabolic_cylinder_growth_le_of_eventual_ae_limit
    {d : ℕ} (s γ M : ℝ) (un : ℕ → SpaceTime d → ℝ) (u : SpaceTime d → ℝ)
    (R : ℝ) :
    let μ := (volume : Measure (SpaceTime d)).restrict (cylinder s univ R)
    AEStronglyMeasurable u μ →
    (∀ᵐ z ∂μ, Tendsto (fun n => un n z) atTop (𝓝 (u z))) →
    (∀ᶠ n in atTop, ∀ᵐ z ∂μ, |un n z| ≤ M * R ^ γ) →
    eLpNorm u ∞ μ ≤ ENNReal.ofReal (M * R ^ γ) := by
  intro μ hu hLim hHeight
  have hBound := ae_abs_le_of_eventual_ae_of_tendsto μ un u
    (fun _ => M * R ^ γ) hLim hHeight
  rw [eLpNorm_exponent_top hu]
  exact eLpNormEssSup_le_of_ae_eNorm_bound
    (hBound.mono fun z hz => by rw [Real.eNorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_ofReal hz)


end MathLeanDirichletHeatKernelBounds.Internal.Variational
