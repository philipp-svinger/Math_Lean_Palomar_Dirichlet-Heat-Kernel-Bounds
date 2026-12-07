/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.ScalarLeastSquaresProjection
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Quantitative coefficient stability for the literal scalar projection.
This conditional integral estimate is independent of any source profile. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open MeasureTheory
open scoped ENNReal

/-- An essentially uniform residual controls the error in the literal scalar
least-squares coefficient. A positive-mass lower-bound set also gives an
explicit denominator bound when `ψ` has an essentially bounded profile. -/
theorem scalar_projection_coefficient_error_bound
    {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    (u ψ : α → ℝ) (hu : MemLp u 2 μ) (hψ : MemLp ψ 2 μ)
    (A : Set α) (hAmeas : MeasurableSet A) (hApos : 0 < μ A)
    (m : ℝ) (hm : 0 < m)
    (hψlower : ∀ᵐ x ∂μ.restrict A, m ≤ ψ x) :
    let q : ℝ :=
      (∫ x, u x * ψ x ∂μ) / (∫ x, ψ x ^ 2 ∂μ)
    Integrable (fun x => |ψ x|) μ ∧
      (∀ b : ℝ, Integrable (fun x => (u x - b * ψ x) * ψ x) μ) ∧
      0 < ∫ x, ψ x ^ 2 ∂μ ∧
      (∀ b E : ℝ, 0 ≤ E →
        (∀ᵐ x ∂μ, |u x - b * ψ x| ≤ E) →
        |q - b| ≤ E * (∫ x, |ψ x| ∂μ) / (∫ x, ψ x ^ 2 ∂μ)) ∧
      (∀ b E P : ℝ, 0 ≤ E →
        (∀ᵐ x ∂μ, |u x - b * ψ x| ≤ E) →
        0 ≤ P → (∀ᵐ x ∂μ, |ψ x| ≤ P) →
        |q - b| ≤
          (E * P * (μ Set.univ).toReal) /
            (m ^ 2 * (μ A).toReal)) := by
  dsimp only
  let num : ℝ := ∫ x, u x * ψ x ∂μ
  let den : ℝ := ∫ x, ψ x ^ 2 ∂μ
  let q : ℝ := num / den
  have hproj := scalar_least_squares_projection μ u ψ hu hψ A hAmeas hApos m hm hψlower
  dsimp only at hproj
  rcases hproj with ⟨huψ, hψSq, _hresSq, hdenPos, horth, _hsquare, _hmin⟩
  change 0 < den at hdenPos
  change (∫ x, (u x - q * ψ x) * ψ x ∂μ) = 0 at horth
  have hψL1 : Integrable ψ μ := hψ.integrable (by norm_num)
  have hψAbs : Integrable (fun x => |ψ x|) μ := hψL1.abs
  have hresMem (b : ℝ) : MemLp (fun x => u x - b * ψ x) 2 μ :=
    hu.sub (hψ.const_mul b)
  have hcross (b : ℝ) : Integrable (fun x => (u x - b * ψ x) * ψ x) μ :=
    (hresMem b).integrable_mul hψ
  have hcoeffIntegral (b : ℝ) :
      (∫ x, (u x - b * ψ x) * ψ x ∂μ) = (q - b) * den := by
    calc
      _ = ∫ x, (u x - q * ψ x) * ψ x + (q - b) * ψ x ^ 2 ∂μ := by
        apply integral_congr_ae
        filter_upwards [] with x
        ring
      _ = (∫ x, (u x - q * ψ x) * ψ x ∂μ) +
          ∫ x, (q - b) * ψ x ^ 2 ∂μ :=
        integral_add (hcross q) (hψSq.const_mul (q - b))
      _ = (q - b) * den := by
        rw [horth, integral_const_mul]
        simp only [zero_add, den]
  have hresBound (b E : ℝ) (hE : 0 ≤ E)
      (hbound : ∀ᵐ x ∂μ, |u x - b * ψ x| ≤ E) :
      ‖∫ x, (u x - b * ψ x) * ψ x ∂μ‖ ≤ E * (∫ x, |ψ x| ∂μ) := by
    have hpoint : ∀ᵐ x ∂μ,
        ‖(u x - b * ψ x) * ψ x‖ ≤ E * |ψ x| := by
      filter_upwards [hbound] with x hx
      calc
        ‖(u x - b * ψ x) * ψ x‖ = |u x - b * ψ x| * |ψ x| := by
          simp only [norm_mul, Real.norm_eq_abs]
        _ ≤ E * |ψ x| := mul_le_mul_of_nonneg_right hx (abs_nonneg _)
    calc
      _ ≤ ∫ x, ‖(u x - b * ψ x) * ψ x‖ ∂μ :=
        norm_integral_le_integral_norm _
      _ ≤ ∫ x, E * |ψ x| ∂μ :=
        integral_mono_ae (hcross b).norm (hψAbs.const_mul E) hpoint
      _ = E * (∫ x, |ψ x| ∂μ) := integral_const_mul E _
  have hcoeffNorm (b : ℝ) :
      |q - b| * den = ‖∫ x, (u x - b * ψ x) * ψ x ∂μ‖ := by
    rw [hcoeffIntegral b]
    simp only [Real.norm_eq_abs, abs_mul, abs_of_pos hdenPos]
  have hbase (b E : ℝ) (hE : 0 ≤ E)
      (hbound : ∀ᵐ x ∂μ, |u x - b * ψ x| ≤ E) :
      |q - b| ≤ E * (∫ x, |ψ x| ∂μ) / den := by
    apply (le_div_iff₀ hdenPos).2
    calc
      |q - b| * den = ‖∫ x, (u x - b * ψ x) * ψ x ∂μ‖ := hcoeffNorm b
      _ ≤ E * (∫ x, |ψ x| ∂μ) := hresBound b E hE hbound
  have hAfinite : μ A < ⊤ := measure_lt_top μ A
  let : IsFiniteMeasure (μ.restrict A) := isFiniteMeasure_restrict.mpr hAfinite.ne
  have hψSqA : Integrable (fun x => ψ x ^ 2) (μ.restrict A) :=
    hψSq.mono_measure Measure.restrict_le_self
  have hmSqA : Integrable (fun _ : α => m ^ 2) (μ.restrict A) := integrable_const _
  have hψlowerSq : ∀ᵐ x ∂μ.restrict A, m ^ 2 ≤ ψ x ^ 2 := by
    filter_upwards [hψlower] with x hx
    exact (sq_le_sq₀ hm.le (hm.le.trans hx)).2 hx
  have hAmono : (∫ x in A, m ^ 2 ∂μ) ≤ ∫ x in A, ψ x ^ 2 ∂μ :=
    integral_mono_ae hmSqA hψSqA hψlowerSq
  have hAtotal : (∫ x in A, ψ x ^ 2 ∂μ) ≤ den :=
    integral_mono_measure Measure.restrict_le_self
      (ae_of_all μ (fun x => sq_nonneg (ψ x))) hψSq
  have hdenLower : m ^ 2 * (μ A).toReal ≤ den := by
    calc
      m ^ 2 * (μ A).toReal = ∫ x in A, m ^ 2 ∂μ := by
        rw [setIntegral_const, smul_eq_mul]
        change m ^ 2 * (μ A).toReal = (μ A).toReal * m ^ 2
        ring
      _ ≤ ∫ x in A, ψ x ^ 2 ∂μ := hAmono
      _ ≤ den := hAtotal
  have hArealPos : 0 < (μ A).toReal :=
    ENNReal.toReal_pos hApos.ne' hAfinite.ne
  have hdenLowerPos : 0 < m ^ 2 * (μ A).toReal :=
    mul_pos (sq_pos_of_pos hm) hArealPos
  have hL1Upper (P : ℝ) (hP : 0 ≤ P)
      (hψbound : ∀ᵐ x ∂μ, |ψ x| ≤ P) :
      (∫ x, |ψ x| ∂μ) ≤ P * (μ Set.univ).toReal := by
    calc
      _ ≤ ∫ x, P ∂μ := integral_mono_ae hψAbs (integrable_const P) hψbound
      _ = (μ.real Set.univ) * P := by rw [integral_const, smul_eq_mul]
      _ = P * (μ Set.univ).toReal := by
        change (μ Set.univ).toReal * P = P * (μ Set.univ).toReal
        ring
  refine ⟨hψAbs, hcross, hdenPos, ?_, ?_⟩
  · intro b E hE hbound
    exact hbase b E hE hbound
  · intro b E P hE hbound hP hψbound
    have hnum : E * (∫ x, |ψ x| ∂μ) ≤
        E * (P * (μ Set.univ).toReal) :=
      mul_le_mul_of_nonneg_left (hL1Upper P hP hψbound) hE
    have hnumNonneg : 0 ≤ E * (P * (μ Set.univ).toReal) := by positivity
    have hratio :
        E * (∫ x, |ψ x| ∂μ) / den ≤
          (E * (P * (μ Set.univ).toReal)) / (m ^ 2 * (μ A).toReal) := by
      calc
        _ ≤ (E * (P * (μ Set.univ).toReal)) / den :=
          div_le_div_of_nonneg_right hnum hdenPos.le
        _ ≤ _ := div_le_div_of_nonneg_left hnumNonneg hdenLowerPos hdenLower
    calc
      |q - b| ≤ E * (∫ x, |ψ x| ∂μ) / den := hbase b E hE hbound
      _ ≤ (E * (P * (μ Set.univ).toReal)) / (m ^ 2 * (μ A).toReal) := hratio
      _ = (E * P * (μ Set.univ).toReal) / (m ^ 2 * (μ A).toReal) := by ring

end MathLeanDirichletHeatKernelBounds.Internal
