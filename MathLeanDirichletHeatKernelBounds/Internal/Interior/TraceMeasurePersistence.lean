/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Interface.Definitions
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith

/-! A finite-measure persistence lemma for truncated positive deficits. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open MeasureTheory
open scoped ENNReal

private theorem positive_deficit_square_le (M a : ℝ) :
    (max (M - a) 0) ^ 2 ≤ 2 * M ^ 2 + 2 * a ^ 2 := by
  by_cases h : M - a ≤ 0
  · rw [max_eq_right h]
    nlinarith only [sq_nonneg M, sq_nonneg a]
  · have hpos : 0 ≤ M - a := le_of_lt (lt_of_not_ge h)
    rw [max_eq_left hpos]
    nlinarith [sq_nonneg (M + a)]

private theorem deficit_energy_upper {d : ℕ}
    (μD μB : Measure (Space d)) [IsFiniteMeasure μD]
    (alpha M : ℝ) (hM : 0 < M) (u₀m g₁ : Space d → ℝ)
    (hH₀ : MeasurableSet {x | M ≤ u₀m x})
    (hu₀mnonneg : ∀ᵐ x ∂μD, 0 ≤ u₀m x)
    (hinitialM : alpha * (μD Set.univ).toReal ≤ (μD {x | M ≤ u₀m x}).toReal)
    (hg₀int : Integrable (fun x => (max (M - u₀m x) 0) ^ 2) μD)
    (henergyM : (∫ x, g₁ x ^ 2 ∂μB) ≤
      (∫ x, (max (M - u₀m x) 0) ^ 2 ∂μD) +
        (alpha / 8) * M ^ 2 * (μD Set.univ).toReal) :
    (∫ x, g₁ x ^ 2 ∂μB) ≤
      (1 - 7 * alpha / 8) * M ^ 2 * (μD Set.univ).toReal := by
  let H₀ : Set (Space d) := {x | M ≤ u₀m x}
  let g₀ : Space d → ℝ := fun x => max (M - u₀m x) 0
  have hμDtop := measure_lt_top μD Set.univ
  have hDrealNonneg : 0 ≤ (μD Set.univ).toReal := ENNReal.toReal_nonneg
  have hdef₀point : ∀ᵐ x ∂μD,
      g₀ x ^ 2 ≤ H₀ᶜ.indicator (fun _ => M ^ 2) x := by
    filter_upwards [hu₀mnonneg] with x hxnonneg
    by_cases hx : x ∈ H₀
    · have hxM : M ≤ u₀m x := by simpa [H₀] using hx
      have hzero : max (M - u₀m x) 0 = 0 := by
        rw [max_eq_right]
        linarith
      simp [H₀, hx, g₀, hzero]
    · have hxM : u₀m x < M := by
        have hn : ¬ M ≤ u₀m x := by simpa [H₀] using hx
        exact lt_of_not_ge hn
      have hpart : max (M - u₀m x) 0 ≤ M :=
        max_le (by linarith) hM.le
      have hpartNonneg : 0 ≤ max (M - u₀m x) 0 := le_max_right _ _
      have hprod : 0 ≤ (M - max (M - u₀m x) 0) *
          (M + max (M - u₀m x) 0) :=
        mul_nonneg (sub_nonneg.mpr hpart)
          (add_nonneg hM.le hpartNonneg)
      simp [hx, g₀]
      nlinarith [hprod]
  have hind₀int : Integrable (H₀ᶜ.indicator (fun _ => M ^ 2)) μD :=
    (integrable_const _).indicator hH₀.compl
  have hdef₀upper : (∫ x, g₀ x ^ 2 ∂μD) ≤ M ^ 2 * μD.real H₀ᶜ := by
    calc
      (∫ x, g₀ x ^ 2 ∂μD) ≤
          ∫ x, H₀ᶜ.indicator (fun _ => M ^ 2) x ∂μD :=
        integral_mono_ae hg₀int hind₀int hdef₀point
      _ = M ^ 2 * μD.real H₀ᶜ := by
        rw [integral_indicator_const (M ^ 2) hH₀.compl, smul_eq_mul]
        ring
  have hcomplement : μD.real H₀ᶜ =
      (μD Set.univ).toReal - (μD H₀).toReal := by
    have h := measureReal_sdiff (Set.subset_univ H₀) hH₀ hμDtop.ne
    have hset : (Set.univ : Set (Space d)) \ H₀ = H₀ᶜ := by
      ext x
      simp
    rw [hset] at h
    simpa only [measureReal_def] using h
  have hcomplementUpper : μD.real H₀ᶜ ≤
      (1 - alpha) * (μD Set.univ).toReal := by
    rw [hcomplement]
    nlinarith [hinitialM, hDrealNonneg]
  have hdef₀upper' : (∫ x, g₀ x ^ 2 ∂μD) ≤
      (1 - alpha) * M ^ 2 * (μD Set.univ).toReal := by
    calc
      _ ≤ M ^ 2 * μD.real H₀ᶜ := hdef₀upper
      _ ≤ M ^ 2 * ((1 - alpha) * (μD Set.univ).toReal) :=
        mul_le_mul_of_nonneg_left hcomplementUpper (sq_nonneg M)
      _ = (1 - alpha) * M ^ 2 * (μD Set.univ).toReal := by ring
  have henergyUpper : (∫ x, g₁ x ^ 2 ∂μB) ≤
      (1 - 7 * alpha / 8) * M ^ 2 * (μD Set.univ).toReal := by
    calc
      _ ≤ (∫ x, g₀ x ^ 2 ∂μD) +
          (alpha / 8) * M ^ 2 * (μD Set.univ).toReal := henergyM
      _ ≤ (1 - alpha) * M ^ 2 * (μD Set.univ).toReal +
          (alpha / 8) * M ^ 2 * (μD Set.univ).toReal :=
        add_le_add hdef₀upper' le_rfl
      _ = (1 - 7 * alpha / 8) * M ^ 2 * (μD Set.univ).toReal := by ring
  exact henergyUpper

/-- A high set at the initial time persists on a large inner set if the
truncated positive deficit has small energy increase. This is a measure
lemma for the actual representatives; a PDE application must prove the
truncated-energy hypothesis separately. -/
theorem positive_deficit_measure_persists {d : ℕ}
    (D B : Set (Space d)) (_hD : MeasurableSet D) (_hB : MeasurableSet B)
    (hBD : B ⊆ D) (hDfinite : volume D < ∞)
    (alpha M : ℝ) (_halpha : 0 < alpha) (halpha1 : alpha ≤ 1)
    (hM : 0 < M) (u₀ u₁ : Space d → ℝ)
    (hu₀ : MemLp u₀ 2 (volume.restrict D))
    (hu₁ : MemLp u₁ 2 (volume.restrict B))
    (hu₀nonneg : ∀ᵐ x ∂(volume.restrict D), 0 ≤ u₀ x)
    (hinitial : alpha * ((volume.restrict D) Set.univ).toReal ≤
      ((volume.restrict D) {x | M ≤ u₀ x}).toReal)
    (hinner : (1 - alpha / 4) * ((volume.restrict D) Set.univ).toReal ≤
      ((volume.restrict B) Set.univ).toReal)
    (henergy :
      (∫ x : Space d, (max (M - u₁ x) 0) ^ 2 ∂(volume.restrict B)) ≤
        (∫ x : Space d, (max (M - u₀ x) 0) ^ 2 ∂(volume.restrict D)) +
          (alpha / 8) * M ^ 2 * ((volume.restrict D) Set.univ).toReal) :
    ((volume.restrict B) {x | (alpha / 16) * M ≤ u₁ x}).toReal ≥
      (alpha / 2) * ((volume.restrict D) Set.univ).toReal := by
  let μD : Measure (Space d) := volume.restrict D
  let μB : Measure (Space d) := volume.restrict B
  have hμDtop : μD Set.univ < ∞ := by
    simpa [μD] using hDfinite
  have hBfinite : volume B < ∞ := (measure_mono hBD).trans_lt hDfinite
  have hμBtop : μB Set.univ < ∞ := by
    simpa [μB] using hBfinite
  let : IsFiniteMeasure μD := ⟨hμDtop⟩
  let : IsFiniteMeasure μB := ⟨hμBtop⟩
  let u₀m : Space d → ℝ := hu₀.aestronglyMeasurable.mk u₀
  let u₁m : Space d → ℝ := hu₁.aestronglyMeasurable.mk u₁
  have hu₀mMeas : Measurable u₀m := hu₀.aestronglyMeasurable.measurable_mk
  have hu₁mMeas : Measurable u₁m := hu₁.aestronglyMeasurable.measurable_mk
  have hu₀eq : u₀ =ᵐ[μD] u₀m := hu₀.aestronglyMeasurable.ae_eq_mk
  have hu₁eq : u₁ =ᵐ[μB] u₁m := hu₁.aestronglyMeasurable.ae_eq_mk
  have hu₀mLp : MemLp u₀m 2 μD := (memLp_congr_ae hu₀eq).mp hu₀
  have hu₁mLp : MemLp u₁m 2 μB := (memLp_congr_ae hu₁eq).mp hu₁
  have hu₀mnonneg : ∀ᵐ x ∂μD, 0 ≤ u₀m x := by
    filter_upwards [hu₀nonneg, hu₀eq] with x hnonneg heq
    rw [← heq]
    exact hnonneg
  let H₀ : Set (Space d) := {x | M ≤ u₀m x}
  let L₁ : Set (Space d) := {x | u₁m x < (alpha / 16) * M}
  let H₁ : Set (Space d) := {x | (alpha / 16) * M ≤ u₁m x}
  have hH₀ : MeasurableSet H₀ := by
    exact measurableSet_le measurable_const hu₀mMeas
  have hL₁ : MeasurableSet L₁ := by
    exact measurableSet_lt hu₁mMeas measurable_const
  have hH₀actual : μD {x | M ≤ u₀ x} = μD H₀ := by
    apply measure_congr
    filter_upwards [hu₀eq] with x hx
    simp [H₀, hx]
  have hH₁actual : μB {x | (alpha / 16) * M ≤ u₁ x} = μB H₁ := by
    apply measure_congr
    filter_upwards [hu₁eq] with x hx
    simp [H₁, hx]
  have hinitialM : alpha * (μD Set.univ).toReal ≤ (μD H₀).toReal := by
    rw [hH₀actual] at hinitial
    exact hinitial
  have hDrealNonneg : 0 ≤ (μD Set.univ).toReal := ENNReal.toReal_nonneg
  let g₀ : Space d → ℝ := fun x => max (M - u₀m x) 0
  let g₁ : Space d → ℝ := fun x => max (M - u₁m x) 0
  have hg₀ae : (fun x => (max (M - u₀ x) 0) ^ 2) =ᵐ[μD]
      (fun x => g₀ x ^ 2) := by
    filter_upwards [hu₀eq] with x hx
    simp [g₀, hx]
  have hg₁ae : (fun x => (max (M - u₁ x) 0) ^ 2) =ᵐ[μB]
      (fun x => g₁ x ^ 2) := by
    filter_upwards [hu₁eq] with x hx
    simp [g₁, hx]
  have henergyM : (∫ x, g₁ x ^ 2 ∂μB) ≤
      (∫ x, g₀ x ^ 2 ∂μD) +
        (alpha / 8) * M ^ 2 * (μD Set.univ).toReal := by
    have heq₀ := integral_congr_ae hg₀ae
    have heq₁ := integral_congr_ae hg₁ae
    calc
      (∫ x, g₁ x ^ 2 ∂μB) =
          ∫ x, (max (M - u₁ x) 0) ^ 2 ∂(volume.restrict B) := heq₁.symm
      _ ≤ (∫ x, (max (M - u₀ x) 0) ^ 2 ∂(volume.restrict D)) +
          (alpha / 8) * M ^ 2 * ((volume.restrict D) Set.univ).toReal := henergy
      _ = (∫ x, g₀ x ^ 2 ∂μD) +
          (alpha / 8) * M ^ 2 * (μD Set.univ).toReal := by
        rw [heq₀]
  have hmajor₀ : Integrable (fun x : Space d => 2 * M ^ 2 + 2 * (u₀m x) ^ 2) μD := by
    exact (integrable_const _).add (hu₀mLp.integrable_sq.const_mul 2)
  have hmajor₁ : Integrable (fun x : Space d => 2 * M ^ 2 + 2 * (u₁m x) ^ 2) μB := by
    exact (integrable_const _).add (hu₁mLp.integrable_sq.const_mul 2)
  have hg₀aemeas : AEStronglyMeasurable (fun x => g₀ x ^ 2) μD := by
    exact (continuous_pow 2).comp_aestronglyMeasurable
      (((continuous_const.sub continuous_id).max continuous_const).comp_aestronglyMeasurable
        hu₀mLp.aestronglyMeasurable)
  have hg₁aemeas : AEStronglyMeasurable (fun x => g₁ x ^ 2) μB := by
    exact (continuous_pow 2).comp_aestronglyMeasurable
      (((continuous_const.sub continuous_id).max continuous_const).comp_aestronglyMeasurable
        hu₁mLp.aestronglyMeasurable)
  have hg₀bound (x : Space d) : g₀ x ^ 2 ≤ 2 * M ^ 2 + 2 * (u₀m x) ^ 2 := by
    dsimp [g₀]
    exact positive_deficit_square_le M (u₀m x)
  have hg₁bound (x : Space d) : g₁ x ^ 2 ≤ 2 * M ^ 2 + 2 * (u₁m x) ^ 2 := by
    dsimp [g₁]
    exact positive_deficit_square_le M (u₁m x)
  have hg₀int : Integrable (fun x => g₀ x ^ 2) μD := by
    apply hmajor₀.mono' hg₀aemeas
    filter_upwards [] with x
    have hmajorNonneg : 0 ≤ 2 * M ^ 2 + 2 * (u₀m x) ^ 2 := by positivity
    simpa [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (g₀ x)),
      abs_of_nonneg hmajorNonneg] using hg₀bound x
  have hg₁int : Integrable (fun x => g₁ x ^ 2) μB := by
    apply hmajor₁.mono' hg₁aemeas
    filter_upwards [] with x
    have hmajorNonneg : 0 ≤ 2 * M ^ 2 + 2 * (u₁m x) ^ 2 := by positivity
    simpa [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (g₁ x)),
      abs_of_nonneg hmajorNonneg] using hg₁bound x
  have henergyUpper :=
    deficit_energy_upper μD μB alpha M hM u₀m g₁ hH₀ hu₀mnonneg hinitialM hg₀int henergyM
  let cLow : ℝ := ((1 - alpha / 16) * M) ^ 2
  have hlowPoint (x : Space d) :
      L₁.indicator (fun _ => cLow) x ≤ g₁ x ^ 2 := by
    by_cases hx : x ∈ L₁
    · have hxlow : u₁m x < (alpha / 16) * M := by simpa [L₁] using hx
      have hgap : (1 - alpha / 16) * M ≤ M - u₁m x := by nlinarith
      have hpart : (1 - alpha / 16) * M ≤ max (M - u₁m x) 0 :=
        hgap.trans (le_max_left _ _)
      have hfactor : 0 ≤ 1 - alpha / 16 := by linarith
      have hpartNonneg : 0 ≤ (1 - alpha / 16) * M :=
        mul_nonneg hfactor hM.le
      have hpositivePartNonneg : 0 ≤ max (M - u₁m x) 0 := le_max_right _ _
      have hprod : 0 ≤
          (max (M - u₁m x) 0 - (1 - alpha / 16) * M) *
            (max (M - u₁m x) 0 + (1 - alpha / 16) * M) :=
        mul_nonneg (sub_nonneg.mpr hpart)
          (add_nonneg hpositivePartNonneg hpartNonneg)
      simp [hx, cLow, g₁]
      nlinarith [hprod]
    · simp [hx, g₁]
  have hindLow : Integrable (L₁.indicator (fun _ => cLow)) μB :=
    (integrable_const _).indicator hL₁
  have hlowEnergy : cLow * μB.real L₁ ≤ ∫ x, g₁ x ^ 2 ∂μB := by
    calc
      cLow * μB.real L₁ = ∫ x, L₁.indicator (fun _ => cLow) x ∂μB := by
        rw [integral_indicator_const cLow hL₁, smul_eq_mul]
        ring
      _ ≤ ∫ x, g₁ x ^ 2 ∂μB :=
        integral_mono_ae hindLow hg₁int (ae_of_all _ hlowPoint)
  have hcoef : 1 - alpha / 8 ≤ (1 - alpha / 16) ^ 2 := by
    nlinarith [sq_nonneg alpha]
  have hcoefLow : (1 - alpha / 8) * M ^ 2 * (μB L₁).toReal ≤
      cLow * μB.real L₁ := by
    dsimp [cLow]
    have hM2 : 0 ≤ M ^ 2 := sq_nonneg M
    have hLnonneg : 0 ≤ (μB L₁).toReal := ENNReal.toReal_nonneg
    calc
      (1 - alpha / 8) * M ^ 2 * (μB L₁).toReal ≤
          (1 - alpha / 16) ^ 2 * M ^ 2 * (μB L₁).toReal :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hcoef hM2) hLnonneg
      _ = ((1 - alpha / 16) * M) ^ 2 * μB.real L₁ := by
        change (1 - alpha / 16) ^ 2 * M ^ 2 * (μB L₁).toReal =
          ((1 - alpha / 16) * M) ^ 2 * (μB L₁).toReal
        ring
  have hratio : 1 - 7 * alpha / 8 ≤
      (1 - alpha / 8) * (1 - 3 * alpha / 4) := by
    nlinarith [sq_nonneg alpha]
  have hratioBound :
      (1 - 7 * alpha / 8) * M ^ 2 * (μD Set.univ).toReal ≤
        (1 - alpha / 8) * M ^ 2 * ((1 - 3 * alpha / 4) * (μD Set.univ).toReal) := by
    calc
      _ = (1 - 7 * alpha / 8) * (M ^ 2 * (μD Set.univ).toReal) := by ring
      _ ≤ ((1 - alpha / 8) * (1 - 3 * alpha / 4)) *
          (M ^ 2 * (μD Set.univ).toReal) :=
        mul_le_mul_of_nonneg_right hratio
          (mul_nonneg (sq_nonneg M) hDrealNonneg)
      _ = _ := by ring
  have hcommon : (1 - alpha / 8) * M ^ 2 * (μB L₁).toReal ≤
      (1 - alpha / 8) * M ^ 2 * ((1 - 3 * alpha / 4) *
        (μD Set.univ).toReal) :=
    hcoefLow.trans (hlowEnergy.trans (henergyUpper.trans hratioBound))
  have hscalePos : 0 < (1 - alpha / 8) * M ^ 2 := by
    apply mul_pos
    · linarith
    · exact sq_pos_of_pos hM
  have hlowUpper : (μB L₁).toReal ≤
      (1 - 3 * alpha / 4) * (μD Set.univ).toReal := by
    by_contra hnot
    have hlt := mul_lt_mul_of_pos_left (lt_of_not_ge hnot) hscalePos
    linarith
  have hhighModel : (μB H₁).toReal =
      (μB Set.univ).toReal - (μB L₁).toReal := by
    have h := measureReal_sdiff (Set.subset_univ L₁) hL₁ hμBtop.ne
    have hset : Set.univ \ L₁ = H₁ := by
      ext x
      simp [L₁, H₁, not_lt]
    rw [hset] at h
    simpa only [measureReal_def] using h
  have hresultModel : (alpha / 2) * (μD Set.univ).toReal ≤ (μB H₁).toReal := by
    rw [hhighModel]
    nlinarith [hinner, hlowUpper]
  rw [hH₁actual]
  simpa only [measureReal_def] using hresultModel

end MathLeanDirichletHeatKernelBounds.Internal.Interior
