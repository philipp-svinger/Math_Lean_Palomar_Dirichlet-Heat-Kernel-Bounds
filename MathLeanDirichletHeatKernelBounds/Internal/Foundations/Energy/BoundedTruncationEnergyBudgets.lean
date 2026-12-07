/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.FractionalEnergy
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.Tails

/-! Actual uniform budgets for bounded ball truncations on interior interaction sets.

The indicator equals the original function on the truncation ball. All energy
claims below have both interaction endpoints in that ball. No global Sobolev
membership of the indicator, or global L² hypothesis on the original function,
is needed.
-/

@[expose] public section

open MeasureTheory Metric
open scoped ENNReal

namespace MathLeanDirichletHeatKernelBounds.Internal

/-- A bounded measurable-region truncation has the literal volume-weighted
tail budget. The function itself need not be globally measurable. -/
theorem weightedTailNorm_indicator_le_of_ae_bound
    {d : ℕ} (s : ℝ) (hs : 0 ≤ s)
    (T : Set (Space d)) (hT : MeasurableSet T)
    (v : Space d → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hv : ∀ᵐ x ∂((volume : Measure (Space d)).restrict T), |v x| ≤ C) :
    weightedTailNorm s (T.indicator v) ≤
      ENNReal.ofReal C * (volume : Measure (Space d)) T := by
  classical
  have hambient : ∀ᵐ x ∂(volume : Measure (Space d)), x ∈ T → |v x| ≤ C :=
    (ae_restrict_iff' hT).mp hv
  unfold weightedTailNorm
  calc
    _ ≤ ∫⁻ x, T.indicator (fun _ => ENNReal.ofReal C) x
        ∂(volume : Measure (Space d)) := by
      apply lintegral_mono_ae
      filter_upwards [hambient] with x hx
      by_cases hTx : x ∈ T
      · simp only [Set.indicator_of_mem hTx]
        apply ENNReal.ofReal_le_ofReal
        have hp : 0 ≤ (d : ℝ) + 2 * s := by positivity
        have hden : 1 ≤ (1 + ‖x‖) ^ ((d : ℝ) + 2 * s) :=
          Real.one_le_rpow (le_add_of_nonneg_right (norm_nonneg x)) hp
        have hden_pos : 0 < (1 + ‖x‖) ^ ((d : ℝ) + 2 * s) :=
          lt_of_lt_of_le zero_lt_one hden
        apply (div_le_iff₀ hden_pos).2
        exact (hx hTx).trans (by
          calc
            C = C * 1 := (mul_one C).symm
            _ ≤ C * (1 + ‖x‖) ^ ((d : ℝ) + 2 * s) :=
              mul_le_mul_of_nonneg_left hden hC)
      · simp [Set.indicator_of_notMem hTx]
    _ = _ := lintegral_indicator_const hT _

/-- Convert a real L² norm bound to the corresponding raw ENNReal budget,
using actual finite L² membership before applying `ofReal_toReal`. -/
theorem eLpNorm_two_le_of_norm_toLp_le
    {d : ℕ} (μ : Measure (Space d)) (v : Space d → ℝ)
    (hv : MemLp v 2 μ) (B : ℝ) (hB : ‖hv.toLp v‖ ≤ B) :
    eLpNorm v 2 μ ≤ ENNReal.ofReal B := by
  have hreal : (eLpNorm v 2 μ).toReal ≤ B := by
    simpa only [Lp.norm_toLp] using hB
  calc
    eLpNorm v 2 μ = ENNReal.ofReal (eLpNorm v 2 μ).toReal :=
      (ENNReal.ofReal_toReal hv.eLpNorm_ne_top).symm
    _ ≤ ENNReal.ofReal B := ENNReal.ofReal_le_ofReal hreal

/-- Uniform regional L² and energy bounds on a larger ball, together with an
AE bound on the truncation ball, produce the same actual budgets for every
interaction region inside the truncation ball. The finite budget constants
are returned as well. Neither `D` nor `U` needs to be measurable.

Only nonnegativity of `s` and nesting of the balls are used here; positive
radii, positive dimension and `s < 1` may be supplied by compactness consumers.
-/
theorem bounded_truncation_uniform_local_energy_budgets
    {d : ℕ} (s : ℝ) (hs : 0 ≤ s)
    (x₀ : Space d) (R r : ℝ) (hrR : r < 2 * R)
    (vn : ℕ → Space d → ℝ)
    (hvn : ∀ n, MemLocalEnergy s (ball x₀ (2 * R))
      (ball x₀ (2 * R)) (vn n))
    (B E : ℝ) (hB : ∀ n, ‖(hvn n).2.1.toLp (vn n)‖ ≤ B)
    (hE : ∀ n, (fractionalEnergy s (ball x₀ (2 * R))
      (ball x₀ (2 * R)) (vn n)).toReal ≤ E)
    (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ n, ∀ᵐ x ∂((volume : Measure (Space d)).restrict (ball x₀ r)),
      |vn n x| ≤ C) :
    ENNReal.ofReal E < ⊤ ∧ ENNReal.ofReal B < ⊤ ∧
      ENNReal.ofReal C * (volume : Measure (Space d)) (ball x₀ r) < ⊤ ∧
      ∀ n,
        AEMeasurable ((ball x₀ r).indicator (vn n)) (volume : Measure (Space d)) ∧
        weightedTailNorm s ((ball x₀ r).indicator (vn n)) ≤
          ENNReal.ofReal C * (volume : Measure (Space d)) (ball x₀ r) ∧
        ∀ D U : Set (Space d), D ⊆ U → U ⊆ ball x₀ r →
          MemLocalEnergy s D U ((ball x₀ r).indicator (vn n)) ∧
          fractionalEnergy s D U ((ball x₀ r).indicator (vn n)) ≤ ENNReal.ofReal E ∧
          eLpNorm ((ball x₀ r).indicator (vn n)) 2
            ((volume : Measure (Space d)).restrict D) ≤ ENNReal.ofReal B := by
  classical
  have hT : MeasurableSet (ball x₀ r) := isOpen_ball.measurableSet
  have hTG : ball x₀ r ⊆ ball x₀ (2 * R) := by
    intro x hx
    exact mem_ball.mpr ((mem_ball.mp hx).trans hrR)
  refine ⟨ENNReal.ofReal_lt_top, ENNReal.ofReal_lt_top,
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_ball_lt_top, ?_⟩
  intro n
  have hmeas : AEMeasurable ((ball x₀ r).indicator (vn n))
      (volume : Measure (Space d)) := by
    apply (aemeasurable_indicator_iff hT).2
    exact (hvn n).1.mono_measure (Measure.restrict_mono_set volume hTG)
  refine ⟨hmeas,
    weightedTailNorm_indicator_le_of_ae_bound s hs _ hT (vn n) C hC (hbound n), ?_⟩
  intro D U hDU hUT
  have hUG : U ⊆ ball x₀ (2 * R) := hUT.trans hTG
  have hDG : D ⊆ ball x₀ (2 * R) := hDU.trans hUG
  have heqT : (ball x₀ r).indicator (vn n) =ᵐ[
      (volume : Measure (Space d)).restrict (ball x₀ r)] vn n := by
    filter_upwards [ae_restrict_mem hT] with x hx
    exact Set.indicator_of_mem hx (vn n)
  have heqU : (ball x₀ r).indicator (vn n) =ᵐ[
      (volume : Measure (Space d)).restrict U] vn n :=
    ae_restrict_of_ae_restrict_of_subset hUT heqT
  have heqD : (ball x₀ r).indicator (vn n) =ᵐ[
      (volume : Measure (Space d)).restrict D] vn n :=
    ae_restrict_of_ae_restrict_of_subset hDU heqU
  have henergyEq := fractionalEnergy_congr_ae_restrict s D U heqU
  have henergy : fractionalEnergy s D U ((ball x₀ r).indicator (vn n)) ≤
      ENNReal.ofReal E := by
    calc
      _ = fractionalEnergy s D U (vn n) := henergyEq
      _ ≤ fractionalEnergy s (ball x₀ (2 * R)) (ball x₀ (2 * R)) (vn n) :=
        fractionalEnergy_mono s (vn n) hDG hUG
      _ = ENNReal.ofReal
          (fractionalEnergy s (ball x₀ (2 * R)) (ball x₀ (2 * R)) (vn n)).toReal :=
        (ENNReal.ofReal_toReal (hvn n).2.2.ne).symm
      _ ≤ ENNReal.ofReal E := ENNReal.ofReal_le_ofReal (hE n)
  have hL2 : eLpNorm ((ball x₀ r).indicator (vn n)) 2
      ((volume : Measure (Space d)).restrict D) ≤ ENNReal.ofReal B := by
    calc
      _ = eLpNorm (vn n) 2 ((volume : Measure (Space d)).restrict D) :=
        eLpNorm_congr_ae heqD
      _ ≤ eLpNorm (vn n) 2 ((volume : Measure (Space d)).restrict (ball x₀ (2 * R))) :=
        eLpNorm_mono_measure (vn n) (Measure.restrict_mono_set volume hDG)
      _ ≤ ENNReal.ofReal B :=
        eLpNorm_two_le_of_norm_toLp_le _ (vn n) (hvn n).2.1 B (hB n)
  refine ⟨⟨hmeas.restrict, ?_, ?_⟩, henergy, hL2⟩
  · exact (memLp_iff_eLpNorm_of_ne_zero (by norm_num)).2 (hL2.trans_lt ENNReal.ofReal_lt_top)
  · exact henergy.trans_lt ENNReal.ofReal_lt_top

end MathLeanDirichletHeatKernelBounds.Internal
