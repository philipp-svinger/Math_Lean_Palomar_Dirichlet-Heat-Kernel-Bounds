/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.PositivePartPotential
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.EnergyTruncation

/-! Order characterizations of the positive-part potential and signs of its
actual source and kernel pairings. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory
open MathLeanDirichletHeatKernelBounds.Internal
open scoped InnerProductSpace

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- The positive-part potential is nonnegative. -/
theorem positivePartPotential_nonneg (u : Lp ℝ 2 μ) :
    0 ≤ positivePartPotential u :=
  mul_nonneg (by norm_num) (sq_nonneg _)

/-- Vanishing positive-part potential is exactly nonpositivity of the actual
`L²` representative almost everywhere. -/
theorem positivePartPotential_eq_zero_iff (u : Lp ℝ 2 μ) :
    positivePartPotential u = 0 ↔ (u : α → ℝ) ≤ᵐ[μ] 0 := by
  constructor
  · intro h
    change (1 / 2 : ℝ) * ‖positivePartL2 u‖ ^ 2 = 0 at h
    have hs : ‖positivePartL2 u‖ ^ 2 = 0 :=
      (mul_eq_zero.mp h).resolve_left (by norm_num)
    have hz : positivePartL2 u = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hs)
    have hae := Lp.eq_zero_iff_ae_eq_zero.mp hz
    filter_upwards [positivePartL2_ae u, hae] with x hx hz
    exact (le_max_left (u x) 0).trans_eq (hx.symm.trans hz)
  · intro h
    have hz : positivePartL2 u = 0 := by
      apply Lp.eq_zero_iff_ae_eq_zero.mpr
      filter_upwards [positivePartL2_ae u, h] with x hx hn
      exact hx.trans (max_eq_right hn)
    simp only [positivePartPotential, hz, norm_zero, zero_pow (by decide : 2 ≠ 0),
      mul_zero]

/-- A nonpositive positive-part potential forces the original representative
to be nonpositive almost everywhere. -/
theorem positivePartPotential_le_zero_iff (u : Lp ℝ 2 μ) :
    positivePartPotential u ≤ 0 ↔ (u : α → ℝ) ≤ᵐ[μ] 0 := by
  constructor
  · intro h
    exact (positivePartPotential_eq_zero_iff u).mp
      (le_antisymm h (positivePartPotential_nonneg u))
  · intro h
    exact ((positivePartPotential_eq_zero_iff u).mpr h).le

/-- A nonpositive interior source pairs nonpositively with the actual positive
part of any `L²` trace. -/
theorem l2_inner_positivePart_nonpos (k h : Lp ℝ 2 μ)
    (hk : (k : α → ℝ) ≤ᵐ[μ] 0) :
    inner ℝ k (positivePartL2 h) ≤ 0 := by
  rw [l2_inner_eq_integral_mul]
  apply integral_nonpos_of_ae
  filter_upwards [hk, positivePartL2_ae h] with x hkx hhx
  exact mul_nonpos_of_nonpos_of_nonneg hkx
    (hhx.symm ▸ le_max_right (h x) 0)

/-- The literal kernel pairing with a positive part is nonnegative. This sign
uses only nonnegative kernel values; applications supply integrability
separately through their actual energy estimates. -/
theorem energyForm_positivePart_nonneg {d : ℕ} (K : Kernel d) (t : ℝ)
    (u : Space d → ℝ) :
    0 ≤ energyForm K t u (fun x => positivePart (u x)) := by
  unfold energyForm
  apply mul_nonneg (by norm_num)
  apply integral_nonneg
  intro x
  apply integral_nonneg
  intro y
  exact mul_nonneg
    ((sq_nonneg (positivePart (u x) - positivePart (u y))).trans
      (positivePart_increment (u x) (u y))) ENNReal.toReal_nonneg

end MathLeanDirichletHeatKernelBounds.Internal.Variational
