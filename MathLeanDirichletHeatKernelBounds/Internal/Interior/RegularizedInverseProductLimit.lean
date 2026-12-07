/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith

/-! Removing a positive regularization from an actual moment/inverse-supremum
product. Monotonicity suffices; no convergence of totalized real norms or
arbitrary endpoint values is used. -/

public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

/-- A uniform regularized moment/inverse-supremum product gives an actual
almost-everywhere weak Harnack inequality after regularization is removed.
The two functions and measures may live on different carriers. -/
theorem ae_moment_le_of_regularized_inverse_product
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) (f : α → ℝ) (g : β → ℝ)
    (p : ℝ≥0∞) (hf : AEStronglyMeasurable f μ)
    (hf0 : ∀ᵐ x ∂μ, 0 ≤ f x) (hg0 : ∀ᵐ y ∂ν, 0 ≤ g y)
    {C : ℝ} (hC : 0 ≤ C)
    (hproduct : ∀ ε : ℝ, 0 < ε →
      eLpNorm (fun x => f x + ε) p μ *
        eLpNorm (fun y => (g y + ε)⁻¹) ∞ ν ≤ ENNReal.ofReal C) :
    ∀ᵐ y ∂ν, eLpNorm f p μ ≤ ENNReal.ofReal (C * g y) := by
  let eps : ℕ → ℝ := fun n => (1 / 2 : ℝ) ^ n
  have heps (n : ℕ) : 0 < eps n := pow_pos (by norm_num) n
  have hmono (n : ℕ) : eLpNorm f p μ ≤ eLpNorm (fun x => f x + eps n) p μ := by
    apply eLpNorm_mono_ae hf
    filter_upwards [hf0] with x hx
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hx,
      abs_of_pos (add_pos_of_nonneg_of_pos hx (heps n))]
    linarith only [heps n]
  have hpoint (n : ℕ) : ∀ᵐ y ∂ν,
      eLpNorm f p μ ≤ ENNReal.ofReal (C * (g y + eps n)) := by
    have hupper : ∀ᵐ y ∂ν, ‖(g y + eps n)⁻¹‖ₑ ≤
        eLpNorm (fun y => (g y + eps n)⁻¹) ∞ ν :=
      (eNorm_ae_le_eLpNormEssSup (fun y => (g y + eps n)⁻¹) ν).mono
        fun _ hy => hy.trans eLpNormEssSup_le_eLpNorm_top
    filter_upwards [hg0, hupper] with y hy0 hy
    have hpos : 0 < g y + eps n := add_pos_of_nonneg_of_pos hy0 (heps n)
    have hval : ENNReal.ofReal ((g y + eps n)⁻¹) = ‖(g y + eps n)⁻¹‖ₑ := by
      rw [Real.eNorm_eq_ofReal_abs, abs_of_pos (inv_pos.mpr hpos)]
    have hprod :
        eLpNorm (fun x => f x + eps n) p μ * ENNReal.ofReal ((g y + eps n)⁻¹) ≤
          ENNReal.ofReal C := by
      calc
        _ ≤ eLpNorm (fun x => f x + eps n) p μ *
            eLpNorm (fun y => (g y + eps n)⁻¹) ∞ ν := by
          rw [hval]
          gcongr
        _ ≤ ENNReal.ofReal C := hproduct (eps n) (heps n)
    have hclear :
        (eLpNorm (fun x => f x + eps n) p μ * ENNReal.ofReal ((g y + eps n)⁻¹)) *
            ENNReal.ofReal (g y + eps n) ≤
          ENNReal.ofReal C * ENNReal.ofReal (g y + eps n) := by gcongr
    rw [mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hpos.le),
      inv_mul_cancel₀ hpos.ne', ENNReal.ofReal_one, mul_one,
      ← ENNReal.ofReal_mul hC] at hclear
    exact (hmono n).trans hclear
  have hAll : ∀ᵐ y ∂ν, ∀ n : ℕ,
      eLpNorm f p μ ≤ ENNReal.ofReal (C * (g y + eps n)) :=
    ae_all_iff.2 hpoint
  have hzero : Tendsto eps atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  filter_upwards [hAll] with y hy
  have hlim : Tendsto (fun n => ENNReal.ofReal (C * (g y + eps n))) atTop
      (𝓝 (ENNReal.ofReal (C * g y))) := by
    simpa only [add_zero] using
      ENNReal.tendsto_ofReal ((tendsto_const_nhds.add hzero).const_mul C)
  exact ge_of_tendsto' hlim hy

end MathLeanDirichletHeatKernelBounds.Internal.Interior
