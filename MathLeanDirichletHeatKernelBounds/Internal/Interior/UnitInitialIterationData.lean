/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Interior.InitialIterationSmallness
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Tactic.NormNum

/-! Initial iteration data on the cylinder of radius three quarters. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open MeasureTheory Set
open scoped ENNReal

/-- Choosing the height on the unit cylinder controls the initial mass and active-set norm on the
smaller cylinder by restriction. -/
theorem exists_unit_initial_iteration_data {d : ℕ}
    (s : ℝ) (hs : 0 < s)
    (Q P m : ℝ≥0∞)
    (hQ1 : 1 ≤ Q) (hP1 : 1 ≤ P)
    (hmTop : m < ∞) (hQm : Q ≤ m) (hPm : P ≤ m)
    (epsilon : ℝ) (hepsilon : 0 < epsilon) :
    let I₁ : Set ℝ := Ioo (-1) 0
    let D₁ : Set (Space d) := Metric.ball 0 1
    let I₀ : Set ℝ := Ioo (-((3 / 4 : ℝ) ^ (2 * s))) 0
    let D₀ : Set (Space d) := Metric.ball 0 (3 / 4)
    ∃ M : ℝ, 1 < M ∧
      ∀ (u : SpaceTime d → ℝ),
        MemLp u 2 ((volume : Measure (SpaceTime d)).restrict (I₁ ×ˢ D₁)) →
        ∀ H : ℝ, 0 ≤ H →
          0 < (eLpNorm u 2
            ((volume : Measure (SpaceTime d)).restrict (I₁ ×ˢ D₁))).toReal + H →
          let A : ℝ :=
            (eLpNorm u 2
              ((volume : Measure (SpaceTime d)).restrict (I₁ ×ˢ D₁))).toReal
          let N : ℝ := M * (A + H)
          let Y₀ : ℝ≥0∞ := (ENNReal.ofReal N ^ (2 : ℕ))⁻¹ *
            (∫⁻ z in I₀ ×ˢ D₀,
              ENNReal.ofReal (levelPositivePart N (u z) ^ 2))
          let Z₀ : ℝ≥0∞ :=
            (mixedLpNorm Q P I₀ D₀
              (fun z => if N < u z then (1 : ℝ) else 0)) ^ (2 : ℕ)
          0 < N ∧ H ≤ N ∧ Y₀ < ∞ ∧ Y₀.toReal ≤ epsilon ∧
            Z₀ < ∞ ∧ Z₀.toReal ≤ epsilon := by
  have hpowNonneg : 0 ≤ 2 * s := by positivity
  have hradiusPow : (3 / 4 : ℝ) ^ (2 * s) ≤ 1 :=
    Real.rpow_le_one (by norm_num) (by norm_num) hpowNonneg
  have htime : Ioo (-((3 / 4 : ℝ) ^ (2 * s))) 0 ⊆ Ioo (-1) 0 := by
    intro t ht
    exact ⟨(neg_le_neg hradiusPow).trans_lt ht.1, ht.2⟩
  have hspace : Metric.ball (0 : Space d) (3 / 4) ⊆ Metric.ball 0 1 :=
    Metric.ball_subset_ball (by norm_num : (3 / 4 : ℝ) ≤ 1)
  have hI₁ : volume (Ioo (-1 : ℝ) 0) < ∞ := measure_Ioo_lt_top
  have hD₁ : volume (Metric.ball (0 : Space d) 1) < ∞ := measure_ball_lt_top
  let I₁ : Set ℝ := Ioo (-1) 0
  let D₁ : Set (Space d) := Metric.ball 0 1
  let I₀ : Set ℝ := Ioo (-((3 / 4 : ℝ) ^ (2 * s))) 0
  let D₀ : Set (Space d) := Metric.ball 0 (3 / 4)
  have hheight := exists_uniform_initial_iteration_height
    Q P m hQ1 hP1 hmTop hQm hPm I₁ D₁ hI₁ hD₁ epsilon hepsilon
  rcases hheight with ⟨M, hM, hchoose⟩
  refine ⟨M, hM, ?_⟩
  intro u hu H hH hdata
  have hparent := hchoose u hu H hH hdata
  rcases hparent with ⟨hN, hHle, hYparent, hZparent⟩
  let A : ℝ :=
    (eLpNorm u 2 ((volume : Measure (SpaceTime d)).restrict (I₁ ×ˢ D₁))).toReal
  let N : ℝ := M * (A + H)
  let Y₀ : ℝ≥0∞ := (ENNReal.ofReal N ^ (2 : ℕ))⁻¹ *
    (∫⁻ z in I₀ ×ˢ D₀,
      ENNReal.ofReal (levelPositivePart N (u z) ^ 2))
  let Z₀ : ℝ≥0∞ :=
    (mixedLpNorm Q P I₀ D₀
      (fun z => if N < u z then (1 : ℝ) else 0)) ^ (2 : ℕ)
  change 0 < N ∧ H ≤ N ∧ Y₀ < ∞ ∧ Y₀.toReal ≤ epsilon ∧
    Z₀ < ∞ ∧ Z₀.toReal ≤ epsilon
  have hmassRestrict :
      (∫⁻ z in I₀ ×ˢ D₀,
        ENNReal.ofReal (levelPositivePart N (u z) ^ 2)) ≤
      (∫⁻ z in I₁ ×ˢ D₁,
        ENNReal.ofReal (levelPositivePart N (u z) ^ 2)) :=
    lintegral_mono_set (Set.prod_mono htime hspace)
  have hYbound : Y₀ ≤ ENNReal.ofReal epsilon := by
    calc
      Y₀ ≤ (ENNReal.ofReal N ^ (2 : ℕ))⁻¹ *
          (∫⁻ z in I₁ ×ˢ D₁,
            ENNReal.ofReal (levelPositivePart N (u z) ^ 2)) := by
        dsimp [Y₀]
        exact mul_le_mul_right hmassRestrict _
      _ ≤ ENNReal.ofReal epsilon := by
        simpa [A, N] using hYparent
  let μ₁ : Measure (SpaceTime d) :=
    (volume : Measure (SpaceTime d)).restrict (I₁ ×ˢ D₁)
  let μ₀ : Measure (SpaceTime d) :=
    (volume : Measure (SpaceTime d)).restrict (I₀ ×ˢ D₀)
  let um : SpaceTime d → ℝ := hu.aestronglyMeasurable.mk u
  let χu : SpaceTime d → ℝ := fun z => if N < u z then (1 : ℝ) else 0
  let χm : SpaceTime d → ℝ := fun z => if N < um z then (1 : ℝ) else 0
  have humeas : Measurable um := hu.aestronglyMeasurable.measurable_mk
  have hχm : Measurable χm := by
    dsimp [χm]
    exact measurable_const.piecewise (measurableSet_lt measurable_const humeas)
      measurable_const
  have hunitRep : u =ᵐ[μ₁] um := by
    dsimp [μ₁, um]
    exact hu.aestronglyMeasurable.ae_eq_mk
  have hmeasureSub : μ₀ ≤ μ₁ := by
    dsimp [μ₀, μ₁]
    exact Measure.restrict_mono (Set.prod_mono htime hspace) le_rfl
  have hsmallRep : u =ᵐ[μ₀] um := hunitRep.filter_mono (ae_mono hmeasureSub)
  have hχ₀ae : χu =ᵐ[μ₀] χm := by
    filter_upwards [hsmallRep] with z hz
    simp [χu, χm, hz]
  have hχ₁ae : χu =ᵐ[μ₁] χm := by
    filter_upwards [hunitRep] with z hz
    simp [χu, χm, hz]
  have hχ₀norm : mixedLpNorm Q P I₀ D₀ χu = mixedLpNorm Q P I₀ D₀ χm :=
    mixedLpNorm_congr_ae Q P I₀ D₀ hχ₀ae
  have hχ₁norm : mixedLpNorm Q P I₁ D₁ χu = mixedLpNorm Q P I₁ D₁ χm :=
    mixedLpNorm_congr_ae Q P I₁ D₁ hχ₁ae
  have hnormRestrict : mixedLpNorm Q P I₀ D₀ χm ≤
      mixedLpNorm Q P I₁ D₁ χm := by
    exact (mixedLpNorm_mono_time Q P htime D₀ χm).trans
      (mixedLpNorm_mono_space Q P I₁ hspace χm hχm)
  have hZbound : Z₀ ≤ ENNReal.ofReal epsilon := by
    calc
      Z₀ ≤ (mixedLpNorm Q P I₁ D₁ χu) ^ (2 : ℕ) := by
        dsimp [Z₀]
        rw [hχ₀norm, hχ₁norm]
        exact pow_le_pow_left₀ (by simp) hnormRestrict 2
      _ ≤ ENNReal.ofReal epsilon := by
        simpa [A, N] using hZparent
  have hYfinite : Y₀ < ∞ := lt_of_le_of_lt hYbound ENNReal.ofReal_lt_top
  have hZfinite : Z₀ < ∞ := lt_of_le_of_lt hZbound ENNReal.ofReal_lt_top
  have hYreal : Y₀.toReal ≤ epsilon := by
    calc
      Y₀.toReal ≤ (ENNReal.ofReal epsilon).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hYbound
      _ = epsilon := ENNReal.toReal_ofReal hepsilon.le
  have hZreal : Z₀.toReal ≤ epsilon := by
    calc
      Z₀.toReal ≤ (ENNReal.ofReal epsilon).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hZbound
      _ = epsilon := ENNReal.toReal_ofReal hepsilon.le
  exact ⟨hN, hHle, hYfinite, hYreal, hZfinite, hZreal⟩

/-- Zero actual L² norm forces an actual measurable representative to vanish a.e. -/
theorem ae_eq_zero_of_unit_L2_norm_toReal_eq_zero {d : ℕ}
    (u : SpaceTime d → ℝ)
    (hu : MemLp u 2 ((volume : Measure (SpaceTime d)).restrict
      (Ioo (-1 : ℝ) 0 ×ˢ Metric.ball (0 : Space d) 1)))
    (hnorm : (eLpNorm u 2 ((volume : Measure (SpaceTime d)).restrict
      (Ioo (-1 : ℝ) 0 ×ˢ Metric.ball (0 : Space d) 1))).toReal = 0) :
    u =ᵐ[(volume : Measure (SpaceTime d)).restrict
      (Ioo (-1 : ℝ) 0 ×ˢ Metric.ball (0 : Space d) 1)] 0 := by
  let μ : Measure (SpaceTime d) :=
    (volume : Measure (SpaceTime d)).restrict
      (Ioo (-1 : ℝ) 0 ×ˢ Metric.ball (0 : Space d) 1)
  have hfinite : eLpNorm u 2 μ < ∞ := hu.eLpNorm_lt_top
  have hnormZero : eLpNorm u 2 μ = 0 := by
    rcases (ENNReal.toReal_eq_zero_iff (eLpNorm u 2 μ)).mp (by simpa [μ] using hnorm)
      with hzero | htop
    · exact hzero
    · exact False.elim (hfinite.ne htop)
  exact (eLpNorm_eq_zero_iff (by norm_num : (2 : ℝ≥0∞) ≠ 0)).mp hnormZero

end MathLeanDirichletHeatKernelBounds.Internal.Interior
