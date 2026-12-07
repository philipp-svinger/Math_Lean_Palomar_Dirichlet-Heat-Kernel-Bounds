/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Scalar least-squares projection onto a nondegenerate measurable profile.
The theorem is an ordinary conditional integral lemma; it does not define or
select any source barrier. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open MeasureTheory
open scoped ENNReal

/-- On a finite measure space, an `L²` profile that is bounded below by a
positive number on a positive-measure measurable set has a strictly positive
squared norm. Its literal scalar projection is orthogonal to the profile and
satisfies the exact least-squares identity, hence is the unique minimizer. -/
theorem scalar_least_squares_projection
    {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    (u ψ : α → ℝ) (hu : MemLp u 2 μ) (hψ : MemLp ψ 2 μ)
    (A : Set α) (_hAmeas : MeasurableSet A) (hApos : 0 < μ A)
    (m : ℝ) (hm : 0 < m)
    (hψlower : ∀ᵐ x ∂μ.restrict A, m ≤ ψ x) :
    let q : ℝ :=
      (∫ x, u x * ψ x ∂μ) / (∫ x, ψ x ^ 2 ∂μ)
    Integrable (fun x => u x * ψ x) μ ∧
      Integrable (fun x => ψ x ^ 2) μ ∧
      (∀ b : ℝ, Integrable (fun x => (u x - b * ψ x) ^ 2) μ) ∧
      0 < ∫ x, ψ x ^ 2 ∂μ ∧
      (∫ x, (u x - q * ψ x) * ψ x ∂μ) = 0 ∧
      (∀ b : ℝ,
        (∫ x, (u x - b * ψ x) ^ 2 ∂μ) =
          (∫ x, (u x - q * ψ x) ^ 2 ∂μ) +
            (b - q) ^ 2 * (∫ x, ψ x ^ 2 ∂μ)) ∧
      (∀ b : ℝ,
        (∫ x, (u x - q * ψ x) ^ 2 ∂μ) ≤
          (∫ x, (u x - b * ψ x) ^ 2 ∂μ) ∧
        ((∫ x, (u x - b * ψ x) ^ 2 ∂μ) =
          (∫ x, (u x - q * ψ x) ^ 2 ∂μ) → b = q)) := by
  dsimp only
  let num : ℝ := ∫ x, u x * ψ x ∂μ
  let den : ℝ := ∫ x, ψ x ^ 2 ∂μ
  let q : ℝ := num / den
  have huψ : Integrable (fun x => u x * ψ x) μ := hu.integrable_mul hψ
  have hψSq : Integrable (fun x => ψ x ^ 2) μ := hψ.integrable_sq
  have hresMem (b : ℝ) : MemLp (fun x => u x - b * ψ x) 2 μ :=
    hu.sub (hψ.const_mul b)
  have hresSq (b : ℝ) : Integrable (fun x => (u x - b * ψ x) ^ 2) μ :=
    (hresMem b).integrable_sq
  have hAfinite : μ A < ⊤ := measure_lt_top μ A
  let : IsFiniteMeasure (μ.restrict A) := isFiniteMeasure_restrict.mpr hAfinite.ne
  have hψSqA : Integrable (fun x => ψ x ^ 2) (μ.restrict A) :=
    hψSq.mono_measure Measure.restrict_le_self
  have hmSqA : Integrable (fun _ : α => m ^ 2) (μ.restrict A) := integrable_const _
  have hψlowerSq : ∀ᵐ x ∂μ.restrict A, m ^ 2 ≤ ψ x ^ 2 := by
    filter_upwards [hψlower] with x hx
    exact (sq_le_sq₀ hm.le (hm.le.trans hx)).2 hx
  have hAconst : 0 < ∫ x in A, m ^ 2 ∂μ := by
    rw [setIntegral_const, smul_eq_mul]
    exact mul_pos (ENNReal.toReal_pos hApos.ne' hAfinite.ne) (sq_pos_of_pos hm)
  have hAmono : (∫ x in A, m ^ 2 ∂μ) ≤ ∫ x in A, ψ x ^ 2 ∂μ :=
    integral_mono_ae hmSqA hψSqA hψlowerSq
  have hAtotal : (∫ x in A, ψ x ^ 2 ∂μ) ≤ ∫ x, ψ x ^ 2 ∂μ :=
    integral_mono_measure Measure.restrict_le_self
      (ae_of_all μ (fun x => sq_nonneg (ψ x))) hψSq
  have hdenPos : 0 < den := by
    dsimp [den]
    exact lt_of_lt_of_le hAconst (le_trans hAmono hAtotal)
  have hqden : q * den = num := by
    dsimp [q]
    exact div_mul_cancel₀ _ hdenPos.ne'
  have hcross (b : ℝ) :
      Integrable (fun x => (u x - b * ψ x) * ψ x) μ :=
    (hresMem b).integrable_mul hψ
  have horth : (∫ x, (u x - q * ψ x) * ψ x ∂μ) = 0 := by
    calc
      _ = ∫ x, u x * ψ x - q * ψ x ^ 2 ∂μ := by
        apply integral_congr_ae
        filter_upwards [] with x
        ring
      _ = (∫ x, u x * ψ x ∂μ) - ∫ x, q * ψ x ^ 2 ∂μ :=
        integral_sub huψ (hψSq.const_mul q)
      _ = num - q * den := by rw [integral_const_mul]
      _ = 0 := by rw [hqden]; simp
  have hidentity (b : ℝ) :
      (∫ x, (u x - b * ψ x) ^ 2 ∂μ) =
        (∫ x, (u x - q * ψ x) ^ 2 ∂μ) +
          (b - q) ^ 2 * den := by
    let c : ℝ := q - b
    have hcrossTerm : Integrable
        (fun x => (2 * c) * ((u x - q * ψ x) * ψ x)) μ :=
      (hcross q).const_mul (2 * c)
    have hψTerm : Integrable (fun x => c ^ 2 * ψ x ^ 2) μ :=
      hψSq.const_mul (c ^ 2)
    have hrest : Integrable
        (fun x => (2 * c) * ((u x - q * ψ x) * ψ x) + c ^ 2 * ψ x ^ 2) μ :=
      hcrossTerm.add hψTerm
    calc
      _ = ∫ x, (u x - q * ψ x) ^ 2 +
          (2 * c) * ((u x - q * ψ x) * ψ x) + c ^ 2 * ψ x ^ 2 ∂μ := by
        apply integral_congr_ae
        filter_upwards [] with x
        dsimp [c]
        ring
      _ = (∫ x, (u x - q * ψ x) ^ 2 ∂μ) +
          (∫ x, (2 * c) * ((u x - q * ψ x) * ψ x) ∂μ) +
          (∫ x, c ^ 2 * ψ x ^ 2 ∂μ) := by
        exact (integral_add ((hresSq q).add hcrossTerm) hψTerm).trans
          (congrArg (fun z : ℝ => z + ∫ x, c ^ 2 * ψ x ^ 2 ∂μ)
            (integral_add (hresSq q) hcrossTerm))
      _ = (∫ x, (u x - q * ψ x) ^ 2 ∂μ) + (b - q) ^ 2 * den := by
        rw [integral_const_mul, integral_const_mul, horth]
        dsimp [c, den]
        ring
  have hmin (b : ℝ) :
      (∫ x, (u x - q * ψ x) ^ 2 ∂μ) ≤
          (∫ x, (u x - b * ψ x) ^ 2 ∂μ) ∧
        ((∫ x, (u x - b * ψ x) ^ 2 ∂μ) =
          (∫ x, (u x - q * ψ x) ^ 2 ∂μ) → b = q) := by
    constructor
    · rw [hidentity b]
      exact le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) hdenPos.le)
    · intro heq
      rw [hidentity b] at heq
      have hzero : (b - q) ^ 2 * den = 0 := by linarith
      have hsq : (b - q) ^ 2 = 0 := (mul_eq_zero.mp hzero).resolve_right hdenPos.ne'
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  exact ⟨huψ, hψSq, hresSq, hdenPos, horth, hidentity, hmin⟩

end MathLeanDirichletHeatKernelBounds.Internal
