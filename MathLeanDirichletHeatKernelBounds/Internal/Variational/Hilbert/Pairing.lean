/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Hilbert.Triple
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-! Bochner dual pairing and Hilbert-pivot transport. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory
open scoped ENNReal RealInnerProductSpace InnerProductSpace

variable {α V H : Type*} [MeasurableSpace α] {μ : MeasureTheory.Measure α}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private theorem eval_continuous :
    Continuous (fun p : (V →L[ℝ] ℝ) × V => p.1 p.2) := by
  fun_prop

/-- A square-integrable dual datum paired with a square-integrable energy test is integrable. -/
theorem dualPair_integrable (F : Lp (V →L[ℝ] ℝ) 2 μ) (u : Lp V 2 μ) :
    Integrable (fun t => F t (u t)) μ := by
  apply memLp_one_iff_integrable.mp
  apply MemLp.of_bilin (fun f v => f v) 1 (Lp.memLp F) (Lp.memLp u)
  · exact eval_continuous
  · filter_upwards [] with t
    exact NNReal.coe_le_coe.mp (by
      simpa only [NNReal.coe_mul, coe_nnNorm, NNReal.coe_one, one_mul] using
        (show ‖F t (u t)‖ ≤ ‖F t‖ * ‖u t‖ from (F t).le_opNorm (u t)))

/-- The absolute dual pairing obeys the Bochner Cauchy–Schwarz bound. -/
theorem dualPair_integral_abs_bound (F : Lp (V →L[ℝ] ℝ) 2 μ) (u : Lp V 2 μ) :
    (∫ t, |F t (u t)| ∂μ) ≤ ‖F‖ * ‖u‖ := by
  have hp := dualPair_integrable F u
  have hnorm : eLpNorm (fun t => F t (u t)) 1 μ ≤
      eLpNorm (F : α → V →L[ℝ] ℝ) 2 μ * eLpNorm (u : α → V) 2 μ := by
    simpa using
      (eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm (fun f : V →L[ℝ] ℝ => fun v : V => f v)
        1 eval_continuous (Lp.memLp F).aestronglyMeasurable
        (Lp.memLp u).aestronglyMeasurable
        (Filter.Eventually.of_forall fun t => by
          simpa only [NNReal.coe_one, one_mul] using (F t).le_opNorm (u t))
        (p := 2) (q := 2) (r := 1))
  have hfinite : eLpNorm (F : α → V →L[ℝ] ℝ) 2 μ *
      eLpNorm (u : α → V) 2 μ ≠ ⊤ :=
    (ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr (Lp.memLp F).eLpNorm_ne_top)
      (lt_top_iff_ne_top.mpr (Lp.memLp u).eLpNorm_ne_top)).ne
  have h := ENNReal.toReal_mono hfinite hnorm
  rw [eLpNorm_one_eq_lintegral_eNorm hp.aestronglyMeasurable,
    ← integral_norm_eq_lintegral_eNorm hp.aestronglyMeasurable] at h
  simpa only [Real.norm_eq_abs, ENNReal.toReal_mul, ← Lp.norm_def] using h

/-- The integrated dual pairing obeys the Bochner Cauchy–Schwarz bound. -/
theorem dualPair_integral_bound (F : Lp (V →L[ℝ] ℝ) 2 μ) (u : Lp V 2 μ) :
    |∫ t, F t (u t) ∂μ| ≤ ‖F‖ * ‖u‖ := by
  exact abs_integral_le_integral_abs.trans (dualPair_integral_abs_bound F u)

/-- The H-valued L¹–L∞ pairing is integrable. -/
theorem hPair_integrable (k : Lp H 1 μ) (h : Lp H ∞ μ) :
    Integrable (fun t => ⟪k t, h t⟫_ℝ) μ := by
  apply memLp_one_iff_integrable.mp
  apply MemLp.of_bilin (fun x y : H => ⟪x, y⟫_ℝ) 1 (Lp.memLp k) (Lp.memLp h)
  · fun_prop
  · filter_upwards [] with t
    apply NNReal.coe_le_coe.mp
    simpa using (norm_inner_le_norm (𝕜 := ℝ) (k t) (h t))

/-- The absolute H-valued L¹–L∞ pairing has its natural norm bound. -/
theorem hPair_integral_abs_bound (k : Lp H 1 μ) (h : Lp H ∞ μ) :
    (∫ t, |⟪k t, h t⟫_ℝ| ∂μ) ≤ ‖k‖ * ‖h‖ := by
  have hp := hPair_integrable k h
  have hnorm : eLpNorm (fun t => ⟪k t, h t⟫_ℝ) 1 μ ≤
      eLpNorm (k : α → H) 1 μ * eLpNorm (h : α → H) ∞ μ := by
    simpa using
      (eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm (fun x y : H => ⟪x, y⟫_ℝ)
        1 (by fun_prop) (Lp.memLp k).aestronglyMeasurable
        (Lp.memLp h).aestronglyMeasurable
        (Filter.Eventually.of_forall fun t => by
          simpa using norm_inner_le_norm (𝕜 := ℝ) (k t) (h t))
        (p := 1) (q := ∞) (r := 1))
  have hfinite : eLpNorm (k : α → H) 1 μ * eLpNorm (h : α → H) ∞ μ ≠ ⊤ :=
    (ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr (Lp.memLp k).eLpNorm_ne_top)
      (lt_top_iff_ne_top.mpr (Lp.memLp h).eLpNorm_ne_top)).ne
  have hb := ENNReal.toReal_mono hfinite hnorm
  rw [eLpNorm_one_eq_lintegral_eNorm hp.aestronglyMeasurable,
    ← integral_norm_eq_lintegral_eNorm hp.aestronglyMeasurable] at hb
  simpa only [Real.norm_eq_abs, ENNReal.toReal_mul, ← Lp.norm_def] using hb

/-- The integrated H-valued L¹–L∞ pairing has its natural norm bound. -/
theorem hPair_integral_bound (k : Lp H 1 μ) (h : Lp H ∞ μ) :
    |∫ t, ⟪k t, h t⟫_ℝ ∂μ| ≤ ‖k‖ * ‖h‖ := by
  exact abs_integral_le_integral_abs.trans (hPair_integral_abs_bound k h)

/-- Inclusion commutes with the time integral. -/
theorem inclusion_integral (T : HilbertTriple V H) {u : α → V} (hu : Integrable u μ) :
    T.inclusion (∫ t, u t ∂μ) = ∫ t, T.inclusion (u t) ∂μ := by
  let : CompleteSpace V := T.completeV
  let : CompleteSpace H := T.completeH
  exact (T.inclusion.integral_comp_comm hu).symm

/-- A.e. equal energy-valued data have the same integrated H inclusion. -/
theorem inclusion_integral_congr (T : HilbertTriple V H) {u v : α → V}
    (huv : u =ᵐ[μ] v) :
    ∫ t, T.inclusion (u t) ∂μ = ∫ t, T.inclusion (v t) ∂μ := by
  exact integral_congr_ae (huv.fun_comp T.inclusion)

/-- Pivot commutes with the time integral. -/
theorem pivot_integral (T : HilbertTriple V H) {h : α → H} (hh : Integrable h μ) :
    T.pivotCLM (∫ t, h t ∂μ) = ∫ t, T.pivotCLM (h t) ∂μ := by
  let : CompleteSpace V := T.completeV
  let : CompleteSpace H := T.completeH
  exact (T.pivotCLM.integral_comp_comm hh).symm

/-- The composition of the energy inclusion and the Hilbert pivot commutes with integration. -/
theorem pivot_inclusion_integral (T : HilbertTriple V H) {u : α → V}
    (hu : Integrable u μ) :
    T.pivotCLM (T.inclusion (∫ t, u t ∂μ)) =
      ∫ t, T.pivotCLM (T.inclusion (u t)) ∂μ := by
  rw [inclusion_integral T hu]
  exact pivot_integral T (T.inclusion.integrable_comp hu)

/-- A.e. equal H-valued data have the same integrated dual pivot. -/
theorem pivot_integral_congr (T : HilbertTriple V H) {h k : α → H}
    (hhk : h =ᵐ[μ] k) :
    ∫ t, T.pivotCLM (h t) ∂μ = ∫ t, T.pivotCLM (k t) ∂μ := by
  exact integral_congr_ae (hhk.fun_comp T.pivotCLM)

end MathLeanDirichletHeatKernelBounds.Internal.Variational
