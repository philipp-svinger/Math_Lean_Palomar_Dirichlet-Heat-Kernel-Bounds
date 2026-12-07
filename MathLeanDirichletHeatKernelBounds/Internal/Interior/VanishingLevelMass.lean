/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.EnergyTruncation
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith

/-! A vanishing sequence of higher-level square masses forces the limiting
level to bound the original function almost everywhere on a fixed inner set. -/

@[expose] public section
noncomputable section

open MeasureTheory
open Filter
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ENNReal

namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

/-- If every outer level set contains a fixed inner set and the actual
positive-part square masses tend to zero, then the original function is at
most the limiting level almost everywhere on the inner set. -/
theorem ae_le_of_level_mass_tendsto_zero {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (C : Set α) (E : ℕ → Set α)
    (hCE : ∀ n, C ⊆ E n) (u : α → ℝ)
    (hu : AEStronglyMeasurable u (μ.restrict C))
    (levels : ℕ → ℝ) (L : ℝ)
    (hlevels : ∀ n, levels n ≤ L)
    (hmassFinite : ∀ n,
      (∫⁻ x in E n, ENNReal.ofReal (levelPositivePart (levels n) (u x) ^ 2)
        ∂μ) < ∞)
    (hmassTendsto : Tendsto
      (fun n => (∫⁻ x in E n,
        ENNReal.ofReal (levelPositivePart (levels n) (u x) ^ 2) ∂μ).toReal)
      atTop (nhds 0)) :
    u ≤ᵐ[μ.restrict C] fun _ => L := by
  let masses : ℕ → ℝ≥0∞ := fun n =>
    ∫⁻ x in E n, ENNReal.ofReal (levelPositivePart (levels n) (u x) ^ 2) ∂μ
  let fixedMass : ℝ≥0∞ :=
    ∫⁻ x in C, ENNReal.ofReal (levelPositivePart L (u x) ^ 2) ∂μ
  have hpartNonneg (k : ℝ) (x : α) :
      0 ≤ levelPositivePart k (u x) := by
    unfold levelPositivePart
    exact le_max_right _ _
  have hpartMono (n : ℕ) (x : α) :
      levelPositivePart L (u x) ≤ levelPositivePart (levels n) (u x) := by
    unfold levelPositivePart
    apply max_le_max
    · linarith [hlevels n]
    · exact le_rfl
  have hpartSq (n : ℕ) (x : α) :
      levelPositivePart L (u x) ^ 2 ≤ levelPositivePart (levels n) (u x) ^ 2 :=
    pow_le_pow_left₀ (hpartNonneg L x) (hpartMono n x) 2
  have hfixedLe (n : ℕ) : fixedMass ≤ masses n := by
    dsimp [fixedMass, masses]
    calc
      _ ≤ ∫⁻ x in C,
          ENNReal.ofReal (levelPositivePart (levels n) (u x) ^ 2) ∂μ := by
        apply lintegral_mono
        intro x
        exact ENNReal.ofReal_le_ofReal (hpartSq n x)
      _ ≤ ∫⁻ x in E n,
          ENNReal.ofReal (levelPositivePart (levels n) (u x) ^ 2) ∂μ :=
        lintegral_mono_set (hCE n)
  have hmassFinite' (n : ℕ) : masses n < ∞ := by
    simpa [masses] using hmassFinite n
  have hfixedFinite : fixedMass < ∞ :=
    (hfixedLe 0).trans_lt (hmassFinite' 0)
  have hfixedToRealLe (n : ℕ) : fixedMass.toReal ≤ (masses n).toReal :=
    ENNReal.toReal_mono (hmassFinite' n).ne (hfixedLe n)
  have hmassTendsto' : Tendsto (fun n => (masses n).toReal) atTop (nhds 0) := by
    simpa [masses] using hmassTendsto
  have hfixedToRealLeZero : fixedMass.toReal ≤ 0 :=
    le_of_tendsto_of_tendsto' tendsto_const_nhds hmassTendsto' hfixedToRealLe
  have hfixedToRealZero : fixedMass.toReal = 0 :=
    le_antisymm hfixedToRealLeZero ENNReal.toReal_nonneg
  have hfixedZero : fixedMass = 0 := by
    calc
      fixedMass = ENNReal.ofReal fixedMass.toReal :=
        (ENNReal.ofReal_toReal hfixedFinite.ne).symm
      _ = 0 := by rw [hfixedToRealZero]; simp
  let g : α → ℝ≥0∞ := fun x =>
    ENNReal.ofReal (levelPositivePart L (u x) ^ 2)
  have houter : Measurable (fun a : ℝ =>
      ENNReal.ofReal (levelPositivePart L a ^ 2)) := by
    unfold levelPositivePart
    fun_prop
  have hgMeas : AEMeasurable g (μ.restrict C) := by
    dsimp [g]
    exact houter.comp_aemeasurable hu.aemeasurable
  have hzeroIntegral : (∫⁻ x, g x ∂μ.restrict C) = 0 := by
    simpa [fixedMass, g] using hfixedZero
  have hgZero : g =ᵐ[μ.restrict C] 0 :=
    (lintegral_eq_zero_iff' hgMeas).mp hzeroIntegral
  filter_upwards [hgZero] with x hx
  have hpartZero : levelPositivePart L (u x) = 0 := by
    have hrealSqLeZero : levelPositivePart L (u x) ^ 2 ≤ 0 := by
      exact ENNReal.ofReal_eq_zero.mp (by simpa [g] using hx)
    exact (sq_eq_zero_iff).mp
      (le_antisymm hrealSqLeZero (sq_nonneg (levelPositivePart L (u x))))
  have hmaxZero : max (u x - L) 0 = 0 := by
    simpa [levelPositivePart] using hpartZero
  have hsubLe : u x - L ≤ 0 := by
    calc
      u x - L ≤ max (u x - L) 0 := le_max_left _ _
      _ = 0 := hmaxZero
  linarith

end MathLeanDirichletHeatKernelBounds.Internal.Interior
