/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Interior.UnitL1TailLocalBound
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.TailTimeL1Split
import MathLeanDirichletHeatKernelBounds.Internal.Interior.PhysicalWeakTailL2
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The parent-radius L¹ time tail and the unit-cylinder L² mass control the quarter-cylinder
height. The radius split bounds the difference of the two tails by the local mass. See
`Kassmann2024-v2-main.tex`, lines 605–658 and 736–794. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open MeasureTheory Set Filter
open MathLeanDirichletHeatKernelBounds.Internal
open MathLeanDirichletHeatKernelBounds.Internal.Variational
open scoped ENNReal NNReal Interval

private theorem ordinary_tail_time_one_eq_integral
    {d : ℕ} {I : Set ℝ} {s r : ℝ} {x₀ : Space d} {u : SpaceTime d → ℝ}
    (hFin : ∀ᵐ t ∂volume.restrict I, tail s r x₀ u t < ∞)
    (hInt : Integrable (fun t => (tail s r x₀ u t).toReal) (volume.restrict I)) :
    tailTimeNorm 1 I s r x₀ u = ENNReal.ofReal (∫ t in I, (tail s r x₀ u t).toReal) := by
  have hmem := memLp_one_iff_integrable.mpr hInt
  rw [← tailTimeNorm_toReal_eq_of_ae_ne_top 1 I s r x₀ u (hFin.mono fun _ ht => ht.ne),
    ← ENNReal.ofReal_toReal hmem.eLpNorm_ne_top, toReal_eLpNorm,
    lpNorm_one_eq_integral_norm hInt.aestronglyMeasurable]
  simp only [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]

private theorem local_l1_norm_le_of_l2_mass
    {X : Type*} [MeasurableSpace X] {μ : Measure X} {u : X → ℝ}
    (hμ : μ univ < ∞) (hu : MemLp u 2 μ) :
    eLpNorm u 1 μ ≤ ENNReal.ofReal (Real.sqrt (μ univ).toReal *
      Real.sqrt (∫ z, u z ^ 2 ∂μ)) := by
  let A := ∫ z, u z ^ 2 ∂μ
  have hA0 : 0 ≤ A := integral_nonneg fun _ => sq_nonneg _
  have hmeasurePow : (μ Set.univ) ^ (1 / 2 : ℝ) < ⊤ :=
    ENNReal.rpow_lt_top_of_nonneg (by norm_num) hμ.ne
  have hL1compare : eLpNorm u 1 μ ≤
      eLpNorm u 2 μ * (μ Set.univ) ^ (1 / 2 : ℝ) := by
    convert eLpNorm_le_eLpNorm_mul_rpow_measure_univ
      (p := (1 : ℝ≥0∞)) (q := (2 : ℝ≥0∞)) (by norm_num)
      hu.aestronglyMeasurable using 1; norm_num
  have hL1compareRhsFinite :
      eLpNorm u 2 μ * (μ Set.univ) ^ (1 / 2 : ℝ) < ⊤ :=
    ENNReal.mul_lt_top hu.eLpNorm_lt_top hmeasurePow
  have hJointL1Finite : eLpNorm u 1 μ < ⊤ :=
    lt_of_le_of_lt hL1compare hL1compareRhsFinite
  have hL1compareReal : (eLpNorm u 1 μ).toReal ≤
      (eLpNorm u 2 μ).toReal * Real.sqrt (μ Set.univ).toReal := by
    have h := ENNReal.toReal_mono hL1compareRhsFinite.ne hL1compare
    simpa only [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← Real.sqrt_eq_rpow] using h
  have hnorm2Sq : (eLpNorm u 2 μ).toReal ^ 2 = A := by
    change (eLpNorm u 2 μ).toReal ^ 2 = ∫ z, u z ^ 2 ∂μ
    have hIu : 0 ≤ ∫ z, u z ^ 2 ∂μ :=
      integral_nonneg (fun z => sq_nonneg (u z))
    have hformula := hu.eLpNorm_eq_integral_rpow_norm
      (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
    norm_num at hformula
    rw [hformula, ENNReal.toReal_ofReal]
    · rw [← Real.rpow_natCast, ← Real.rpow_mul hIu]
      norm_num
    · exact Real.rpow_nonneg hIu _
  have hnorm2Real : (eLpNorm u 2 μ).toReal = Real.sqrt A := by
    nlinarith only [hnorm2Sq, Real.sq_sqrt hA0,
      (ENNReal.toReal_nonneg : 0 ≤ (eLpNorm u 2 μ).toReal), Real.sqrt_nonneg A]
  rw [← ENNReal.ofReal_toReal hJointL1Finite.ne]
  apply ENNReal.ofReal_le_ofReal
  simpa only [hnorm2Real, mul_comm] using hL1compareReal

/-- Improved local boundedness in the natural unforced symmetric quadratic
weak class, with the original ordinary tail at the parent radius one. The
output remains the quarter cylinder. The original extended p-tail is only a
finiteness premise, including p = infinity; its size does not enter the
constant. Actual mass and tail integrability, and AE finiteness of the
extended parent tail, are produced internally. -/
theorem publicWeak_unit_parent_tail_local_bound_exists
    {d : ℕ} (hd : 0 < d) {s lambda Lambda : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hds : 2 * s < (d : ℝ))
    (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda) :
    ∃ C : ℝ, 0 < C ∧
    ∀ (K : Kernel d), IsEllipticKernel s lambda Lambda K →
    ∀ (u : SpaceTime d → ℝ),
      IsWeakSolution s K (Ioo (-1) 0)
        (Metric.ball (0 : Space d) (16 / 7)) u (fun _ => 0) →
      (∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict
        (Ioo (-1 : ℝ) 0 ×ˢ (univ : Set (Space d))), 0 ≤ u z) →
    ∀ pTail : ℝ≥0∞, 2 ≤ pTail →
      tailTimeNorm pTail (Ioo (-1) 0) s (8 / 7) (0 : Space d) u < ⊤ →
    let Iunit : Set ℝ := Ioo (-1) 0
    let Qunit : Set (SpaceTime d) :=
      Iunit ×ˢ Metric.ball (0 : Space d) 1
    let A : ℝ := ∫ z in Qunit, u z ^ 2
    let tailParent : ℝ → ℝ := fun t =>
      (tail s 1 (0 : Space d) u t).toReal
    let Tparent : ℝ := ∫ t in Iunit, tailParent t
    let Qquarter : Set (SpaceTime d) :=
      Ioo (-(1 / 4 : ℝ) ^ (2 * s)) 0 ×ˢ
        Metric.ball (0 : Space d) (1 / 4)
    Integrable (fun z : SpaceTime d => u z ^ 2)
      (volume.restrict Qunit) ∧
    (∀ᵐ t ∂(volume : Measure ℝ).restrict Iunit,
      tail s 1 (0 : Space d) u t < ⊤) ∧
    MemLp tailParent 2 (volume.restrict Iunit) ∧
    Integrable tailParent (volume.restrict Iunit) ∧
    0 ≤ A ∧ 0 ≤ Tparent ∧
    0 ≤ C * (Real.sqrt A + Tparent) ∧
    eLpNorm u ∞ (volume.restrict Qquarter) ≤
      ENNReal.ofReal (C * (Real.sqrt A + Tparent)) ∧
    eLpNorm u ∞ (volume.restrict Qquarter) < ⊤ := by
  obtain ⟨Cbase, hCbase, hbase⟩ :=
    publicWeak_unit_l1_tail_local_bound_exists
      hd hs0 hs1 hds hlambda hLambda
  let a : ℝ := (1 / 2 : ℝ) ^ (2 * s)
  let b : ℝ := (1 / 2 : ℝ) ^ (-(d : ℝ))
  let V : ℝ :=
    (((volume : Measure (SpaceTime d)).restrict
      (Ioo (-1 : ℝ) 0 ×ˢ Metric.ball (0 : Space d) 1)) Set.univ).toReal
  let C : ℝ := Cbase * (1 + a + b * Real.sqrt V)
  have ha0 : 0 ≤ a := by dsimp only [a]; positivity
  have hb0 : 0 ≤ b := by dsimp only [b]; positivity
  have hV0 : 0 ≤ V := by dsimp only [V]; exact ENNReal.toReal_nonneg
  have hC : 0 < C := by
    dsimp only [C]
    exact mul_pos hCbase (by positivity)
  refine ⟨C, hC, ?_⟩
  intro K hK u hweak hnonneg pTail hpTail htail
    Iunit Qunit A tailParent Tparent Qquarter
  let tailHalf : ℝ → ℝ := fun t =>
    (tail s (1 / 2) (0 : Space d) u t).toReal
  let Thalf : ℝ := ∫ t in Iunit, tailHalf t
  obtain ⟨hAint, hHalfAE, _, hHalfInt, hA0, hThalf0,
      _hbaseBudget0, hbaseNorm, _hbaseNormFinite⟩ :=
    hbase K hK u hweak hnonneg pTail hpTail htail
  change 0 ≤ Thalf at hThalf0
  have hParentData :=
    publicWeak_physical_ordinaryTail_memLp_two hd hs0
      (-1) 0 (0 : Space d) (16 / 7) (by norm_num)
      K u (fun _ => 0) hweak pTail hpTail
      (by simpa only [show (16 / 7 : ℝ) / 2 = 8 / 7 by norm_num] using htail)
      (0 : Space d) 1 (by norm_num)
  obtain ⟨hParentAE, hParentMem2⟩ := hParentData
  let : IsFiniteMeasure (volume.restrict Iunit) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  have hParentInt : Integrable tailParent (volume.restrict Iunit) :=
    MemLp.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2) hParentMem2
  have hTparent0 : 0 ≤ Tparent := by
    dsimp only [Tparent, tailParent]
    exact integral_nonneg_of_ae
      (Filter.Eventually.of_forall fun _ => ENNReal.toReal_nonneg)
  have hParentTailNormOfReal : tailTimeNorm 1 Iunit s 1 (0 : Space d) u =
      ENNReal.ofReal Tparent := ordinary_tail_time_one_eq_integral hParentAE hParentInt
  have hHalfTailNormOfReal : tailTimeNorm 1 Iunit s (1 / 2) (0 : Space d) u =
      ENNReal.ofReal Thalf := ordinary_tail_time_one_eq_integral hHalfAE hHalfInt
  let Bunit : Set (Space d) := Metric.ball (0 : Space d) 1
  let μQ : Measure (SpaceTime d) :=
    (volume : Measure (SpaceTime d)).restrict Qunit
  have hQmeasure : μQ Set.univ < ⊤ := by
    change ((volume : Measure (SpaceTime d)).restrict
      (Iunit ×ˢ Bunit)) Set.univ < ⊤
    rw [spacetime_restrict_eq_prod Iunit Bunit]
    rw [← Set.univ_prod_univ, Measure.prod_prod]
    simp only [Measure.restrict_apply_univ]
    exact ENNReal.mul_lt_top measure_Ioo_lt_top measure_ball_lt_top
  have hum : AEStronglyMeasurable u
      (volume.restrict (Iunit ×ˢ (Set.univ : Set (Space d)))) :=
    hweak.2.2.2.1
  have huQ : AEStronglyMeasurable u μQ :=
    hum.mono_measure (Measure.restrict_mono
      (Set.prod_mono (Set.Subset.refl Iunit) (Set.subset_univ Bunit)) le_rfl)
  have hUmem2 : MemLp u (2 : ℝ≥0∞) μQ :=
    (memLp_two_iff_integrable_sq huQ).2 hAint
  have hJointL1Bound : eLpNorm u 1 μQ ≤ ENNReal.ofReal (Real.sqrt V * Real.sqrt A) :=
    local_l1_norm_le_of_l2_mass hQmeasure hUmem2
  have hsplit : tailTimeNorm 1 Iunit s (1 / 2) (0 : Space d) u ≤
      ENNReal.ofReal a * tailTimeNorm 1 Iunit s 1 (0 : Space d) u +
        ENNReal.ofReal b * eLpNorm u 1 μQ := by
    simpa only [Iunit, Qunit, μQ, a, b, div_one] using
      tailTimeNorm_one_le_radius_split_add_jointL1
        s (1 / 2) 1 hs0 (by norm_num) (by norm_num) (by norm_num)
        Iunit measurableSet_Ioo (0 : Space d) u hum
  have hsplitAfterJoint : ENNReal.ofReal Thalf ≤
      ENNReal.ofReal a * ENNReal.ofReal Tparent +
        ENNReal.ofReal b * ENNReal.ofReal (Real.sqrt V * Real.sqrt A) := by
    calc
      _ = tailTimeNorm 1 Iunit s (1 / 2) (0 : Space d) u :=
        hHalfTailNormOfReal.symm
      _ ≤ ENNReal.ofReal a * tailTimeNorm 1 Iunit s 1 (0 : Space d) u +
          ENNReal.ofReal b * eLpNorm u 1 μQ := hsplit
      _ = ENNReal.ofReal a * ENNReal.ofReal Tparent +
          ENNReal.ofReal b * eLpNorm u 1 μQ := by rw [hParentTailNormOfReal]
      _ ≤ ENNReal.ofReal a * ENNReal.ofReal Tparent +
          ENNReal.ofReal b * ENNReal.ofReal (Real.sqrt V * Real.sqrt A) :=
        add_le_add le_rfl
          (mul_le_mul_of_nonneg_left hJointL1Bound (by positivity))
  have hsplitRhs0 :
      0 ≤ a * Tparent + b * (Real.sqrt V * Real.sqrt A) :=
    add_nonneg (mul_nonneg ha0 hTparent0)
      (mul_nonneg hb0
        (mul_nonneg (Real.sqrt_nonneg V) (Real.sqrt_nonneg A)))
  have hsplitOfReal : ENNReal.ofReal Thalf ≤
      ENNReal.ofReal (a * Tparent + b * (Real.sqrt V * Real.sqrt A)) := by
    calc
      _ ≤ ENNReal.ofReal a * ENNReal.ofReal Tparent +
          ENNReal.ofReal b * ENNReal.ofReal (Real.sqrt V * Real.sqrt A) :=
        hsplitAfterJoint
      _ = _ := by
        rw [← ENNReal.ofReal_mul ha0, ← ENNReal.ofReal_mul hb0,
          ← ENNReal.ofReal_add (mul_nonneg ha0 hTparent0)
            (mul_nonneg hb0
              (mul_nonneg (Real.sqrt_nonneg V) (Real.sqrt_nonneg A)))]
  have hsplitReal : Thalf ≤ a * Tparent + b * (Real.sqrt V * Real.sqrt A) := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hsplitOfReal
    simpa only [ENNReal.toReal_ofReal hThalf0,
      ENNReal.toReal_ofReal hsplitRhs0] using h
  have hcoeffA : 1 + b * Real.sqrt V ≤ 1 + a + b * Real.sqrt V := by
    linarith only [ha0]
  have hcoeffT : a ≤ 1 + a + b * Real.sqrt V := by
    have hnonneg : 0 ≤ b * Real.sqrt V :=
      mul_nonneg hb0 (Real.sqrt_nonneg V)
    linarith only [hnonneg]
  have hhalfRhs : Real.sqrt A + Thalf ≤
      (1 + a + b * Real.sqrt V) * (Real.sqrt A + Tparent) := by
    calc
      _ ≤ Real.sqrt A + (a * Tparent + b * (Real.sqrt V * Real.sqrt A)) :=
        add_le_add le_rfl hsplitReal
      _ = (1 + b * Real.sqrt V) * Real.sqrt A + a * Tparent := by ring
      _ ≤ (1 + a + b * Real.sqrt V) * Real.sqrt A +
          (1 + a + b * Real.sqrt V) * Tparent :=
        add_le_add
          (mul_le_mul_of_nonneg_right hcoeffA (Real.sqrt_nonneg A))
          (mul_le_mul_of_nonneg_right hcoeffT hTparent0)
      _ = (1 + a + b * Real.sqrt V) * (Real.sqrt A + Tparent) := by ring
  have hbudget : Cbase * (Real.sqrt A + Thalf) ≤
      C * (Real.sqrt A + Tparent) := by
    calc
      _ ≤ Cbase *
          ((1 + a + b * Real.sqrt V) * (Real.sqrt A + Tparent)) :=
        mul_le_mul_of_nonneg_left hhalfRhs hCbase.le
      _ = C * (Real.sqrt A + Tparent) := by
        dsimp only [C]
        ring
  have hbound : eLpNorm u ∞ (volume.restrict Qquarter) ≤
      ENNReal.ofReal (C * (Real.sqrt A + Tparent)) := by
    calc
      _ ≤ ENNReal.ofReal (Cbase * (Real.sqrt A + Thalf)) := hbaseNorm
      _ ≤ ENNReal.ofReal (C * (Real.sqrt A + Tparent)) :=
        ENNReal.ofReal_le_ofReal hbudget
  have hbudget0 : 0 ≤ C * (Real.sqrt A + Tparent) :=
    mul_nonneg hC.le (add_nonneg (Real.sqrt_nonneg A) hTparent0)
  exact ⟨hAint, hParentAE, hParentMem2, hParentInt, hA0, hTparent0,
    hbudget0, hbound, hbound.trans_lt ENNReal.ofReal_lt_top⟩

end MathLeanDirichletHeatKernelBounds.Internal.Interior
