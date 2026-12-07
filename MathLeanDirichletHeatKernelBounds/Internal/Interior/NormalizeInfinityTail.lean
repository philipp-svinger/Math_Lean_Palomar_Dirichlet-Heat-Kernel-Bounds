/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.PublicSourceLinearity
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.Tails
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.TailDecomposition
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.MixedNorms
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Scaling and normalization of the parabolic tail at infinity. -/

@[expose] public section
noncomputable section

open MeasureTheory Set
open MathLeanDirichletHeatKernelBounds.Internal
open MathLeanDirichletHeatKernelBounds.Internal.Variational
open scoped ENNReal

namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

/-- Normalize an actual unforced weak solution with unit local `L∞` bound by
one plus its original extended `L∞` tail. The original tail is required finite
before its `toReal` value is used. Scalar multiplication is applied to the
actual public weak predicate, and both normalized bounds concern the actual
representative `v z = A⁻¹ * u z`. -/
theorem publicWeak_normalize_infinity_tail
    {d : ℕ} {s : ℝ} {K : Kernel d}
    (u : SpaceTime d → ℝ)
    (hu : IsWeakSolution s K (Ioo (-1 : ℝ) 0)
      (Metric.ball (0 : Space d) 2) u 0)
    (hlocal : ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict
      (Ioo (-1 : ℝ) 0 ×ˢ Metric.ball (0 : Space d) 2), |u z| ≤ 1)
    (htail : tailTimeNorm ∞ (Ioo (-1 : ℝ) 0) s 1 (0 : Space d) u < ∞) :
    let S : ℝ :=
      (tailTimeNorm ∞ (Ioo (-1 : ℝ) 0) s 1 (0 : Space d) u).toReal
    let A : ℝ := 1 + S
    let v : SpaceTime d → ℝ := fun z => A⁻¹ * u z
    1 ≤ A ∧ 0 < A ∧
      IsWeakSolution s K (Ioo (-1 : ℝ) 0)
        (Metric.ball (0 : Space d) 2) v 0 ∧
      (∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict
        (Ioo (-1 : ℝ) 0 ×ˢ Metric.ball (0 : Space d) 2), |v z| ≤ 1) ∧
      tailTimeNorm ∞ (Ioo (-1 : ℝ) 0) s 1 (0 : Space d) v ≤ 1 ∧
      tailTimeNorm ∞ (Ioo (-1 : ℝ) 0) s 1 (0 : Space d) v < ∞ ∧
      (∀ z, A * v z = u z) := by
  let I : Set ℝ := Ioo (-1 : ℝ) 0
  let D : Set (Space d) := Metric.ball (0 : Space d) 2
  -- This is the only input needed for the time-tail measurability used below.
  -- In particular, no pointwise measurability assumption on `u` is added.
  have hTailMem : MemLp (fun t : ℝ => tail s 1 (0 : Space d) u t)
      ∞ (volume.restrict I) := by
    exact (memLp_iff_eLpNorm_of_ne_zero (p := ∞) (by simp)).2 htail
  have hTailStrong : AEStronglyMeasurable
      (fun t : ℝ => tail s 1 (0 : Space d) u t) (volume.restrict I) :=
    hTailMem.aestronglyMeasurable
  let S : ℝ := (tailTimeNorm ∞ I s 1 (0 : Space d) u).toReal
  let A : ℝ := 1 + S
  let v : SpaceTime d → ℝ := fun z => A⁻¹ * u z
  have hSnonneg : 0 ≤ S := ENNReal.toReal_nonneg
  have hAone : 1 ≤ A := by
    dsimp [A]
    linarith
  have hApos : 0 < A := lt_of_lt_of_le zero_lt_one hAone
  have hAinvNonneg : 0 ≤ A⁻¹ := inv_nonneg.mpr hApos.le
  have hAinvLeOne : A⁻¹ ≤ 1 := by
    calc
      A⁻¹ = 1 / A := (one_div A).symm
      _ ≤ 1 := (div_le_one hApos).2 hAone
  have hvWeak : IsWeakSolution s K I D v 0 := by
    simpa only [v, I, D, mul_zero, Pi.zero_def] using publicWeakSolution_const_mul_sources hu A⁻¹
  have hvLocal : ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict
      (I ×ˢ D), |v z| ≤ 1 := by
    filter_upwards [hlocal] with z hz
    calc
      |v z| = A⁻¹ * |u z| := by
        simp [v, abs_mul, abs_of_nonneg hAinvNonneg]
      _ ≤ 1 * 1 :=
        mul_le_mul hAinvLeOne hz (abs_nonneg (u z)) (by norm_num)
      _ = 1 := by norm_num
  have hTailValue : ENNReal.ofReal S = tailTimeNorm ∞ I s 1
      (0 : Space d) u := by
    dsimp [S]
    exact ENNReal.ofReal_toReal htail.ne
  have hratio : A⁻¹ * S ≤ 1 := by
    have hdiv : S / A ≤ 1 := (div_le_one hApos).2 (by
      dsimp [A]
      linarith)
    calc
      A⁻¹ * S = S / A := by rw [div_eq_mul_inv]; ring
      _ ≤ 1 := hdiv
  have hTailScale : tailTimeNorm ∞ I s 1 (0 : Space d) v =
      ENNReal.ofReal |A⁻¹| * tailTimeNorm ∞ I s 1 (0 : Space d) u := by
    unfold tailTimeNorm
    have hpoint : (fun t : ℝ => tail s 1 (0 : Space d) v t) =
        fun t => ENNReal.ofReal |A⁻¹| * tail s 1 (0 : Space d) u t := by
      funext t
      simpa only [v, I, D, mul_zero, Pi.zero_def] using tail_smul s 1 A⁻¹ (0 : Space d) u t
    rw [hpoint]
    exact eLpNorm_ennreal_const_mul (volume.restrict I) ∞
      (ENNReal.ofReal |A⁻¹|) ENNReal.ofReal_ne_top _ hTailStrong
  have hTailFactor : ENNReal.ofReal |A⁻¹| *
      tailTimeNorm ∞ I s 1 (0 : Space d) u ≤ 1 := by
    calc
      ENNReal.ofReal |A⁻¹| * tailTimeNorm ∞ I s 1 (0 : Space d) u =
          ENNReal.ofReal (A⁻¹ * S) := by
        rw [abs_of_pos (inv_pos.mpr hApos), ← hTailValue,
          ← ENNReal.ofReal_mul hAinvNonneg]
      _ ≤ ENNReal.ofReal 1 := ENNReal.ofReal_le_ofReal hratio
      _ = 1 := by simp
  have hTailUnit : tailTimeNorm ∞ I s 1 (0 : Space d) v ≤ 1 := by
    rw [hTailScale]
    exact hTailFactor
  have hTailUnitFinite : tailTimeNorm ∞ I s 1 (0 : Space d) v < ∞ :=
    lt_of_le_of_lt hTailUnit ENNReal.one_lt_top
  have hvExact : ∀ z : SpaceTime d, A * v z = u z := by
    intro z
    change A * (A⁻¹ * u z) = u z
    calc
      A * (A⁻¹ * u z) = (A * A⁻¹) * u z := by ring
      _ = u z := by rw [mul_inv_cancel₀ hApos.ne', one_mul]
  refine ⟨hAone, hApos, ?_, ?_, ?_, ?_, hvExact⟩
  · simpa [I, D] using hvWeak
  · exact hvLocal
  · simpa [I] using hTailUnit
  · simpa [I] using hTailUnitFinite

end MathLeanDirichletHeatKernelBounds.Internal.Interior
