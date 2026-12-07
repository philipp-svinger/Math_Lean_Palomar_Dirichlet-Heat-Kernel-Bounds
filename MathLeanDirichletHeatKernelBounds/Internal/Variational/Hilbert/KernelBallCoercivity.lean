/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.EnergyFormOperators

/-! Uniform coercivity for zero-exterior forms on domains in a fixed ball. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set
open scoped ENNReal
open MathLeanDirichletHeatKernelBounds.Internal

/-- A single coercivity constant works for every open domain contained in a ball
of the prescribed radius, independently of its center and of the upper kernel
bound. -/
theorem kernel_uniform_coercivity_on_ball {d : ℕ} (hd : 0 < d)
    {s : ℝ} (hs : 0 < s) {R lower : ℝ} (hR : 0 < R)
    (hlower : 0 < lower) :
    ∃ c : ℝ, 0 < c ∧
      ∀ (x₀ : Space d) (D : Set (Space d)), IsOpen D →
        D ⊆ Metric.ball x₀ R →
        ∀ (upper : ℝ) (K : Kernel d)
          (hupper : lower ≤ upper)
          (hK : IsEllipticKernel s lower upper K),
          ∀ t (v : HsZero d s D),
            c * ‖v‖ ^ 2 ≤ kernelBilin hd hK hlower hupper D t v v := by
  let P : ℝ := ((4 : ℝ) ^ ((d : ℝ) + 2 * s) /
      (((3 : ℝ) ^ d - (2 : ℝ) ^ d) *
        (volume : Measure (Space d)).real (Metric.ball (0 : Space d) 1))) *
      R ^ (2 * s)
  let c : ℝ := lower / (2 * (1 + max 0 P))
  have hden : 0 < 1 + max 0 P := by positivity
  have hc : 0 < c := by
    dsimp [c]
    exact div_pos hlower (mul_pos (by norm_num) hden)
  have hscale : c * (1 + max 0 P) = lower / 2 := by
    dsimp [c]
    field_simp
  refine ⟨c, hc, ?_⟩
  intro x₀ D hD hDB upper K hupper hK t v
  have hnorm := hsZero_norm_sq_le_energy hd hs D hD.measurableSet x₀ hR hDB v
  let E : ℝ := (fractionalEnergy s univ univ
    (Hs.toL2 s (v : Hs d s) : Space d → ℝ)).toReal
  change ‖v‖ ^ 2 ≤ (1 + P) * E at hnorm
  have hP : (1 + P) * E ≤ (1 + max 0 P) * E :=
    mul_le_mul_of_nonneg_right
      (add_le_add le_rfl (le_max_right 0 P)) ENNReal.toReal_nonneg
  have hform := hsEnergyForm_lower_bound hd hK hlower hupper t
    (v : Hs d s)
  calc
    c * ‖v‖ ^ 2 ≤ c * ((1 + max 0 P) * E) :=
      mul_le_mul_of_nonneg_left (hnorm.trans hP) hc.le
    _ = (lower / 2) * E := by rw [← mul_assoc, hscale]
    _ ≤ kernelBilin hd hK hlower hupper D t v v := by
      simpa [kernelBilin_apply, hsEnergyForm] using hform

/-- The same uniform estimate written directly for the kernel energy form on
canonical L² representatives. -/
theorem energyForm_uniform_coercivity_on_ball {d : ℕ} (hd : 0 < d)
    {s : ℝ} (hs : 0 < s) {R lower : ℝ} (hR : 0 < R)
    (hlower : 0 < lower) :
    ∃ c : ℝ, 0 < c ∧
      ∀ (x₀ : Space d) (D : Set (Space d)), IsOpen D →
        D ⊆ Metric.ball x₀ R →
        ∀ (upper : ℝ) (K : Kernel d)
          (_hupper : lower ≤ upper)
          (_hK : IsEllipticKernel s lower upper K),
          ∀ t (v : HsZero d s D),
            c * ‖v‖ ^ 2 ≤
              energyForm K t (Hs.toL2 s (v : Hs d s))
                (Hs.toL2 s (v : Hs d s)) := by
  obtain ⟨c, hc, hcoercive⟩ :=
    kernel_uniform_coercivity_on_ball hd hs hR hlower
  refine ⟨c, hc, ?_⟩
  intro x₀ D hD hDB upper K hupper hK t v
  have hv := hcoercive x₀ D hD hDB upper K hupper hK t v
  simpa only [kernelBilin_apply] using hv

end MathLeanDirichletHeatKernelBounds.Internal.Variational
