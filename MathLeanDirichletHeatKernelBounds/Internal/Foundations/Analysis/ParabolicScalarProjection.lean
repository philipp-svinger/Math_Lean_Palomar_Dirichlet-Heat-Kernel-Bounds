/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.MeasureBasics
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.ScalarLeastSquaresProjection
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.ScalarProjectionCoefficientBound
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The literal parabolic time-space projection formula and its orthogonality
and coefficient error estimate.  No source profile is selected here. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open MeasureTheory Set

/-- The time-normalized scalar projection on a backward parabolic cylinder is
the least-squares coefficient for the product space-time measure. -/
theorem parabolic_scalar_projection_properties
    {d : ℕ} {s r : ℝ} (_hs : 0 < s) (hr : 0 < r)
    (u : SpaceTime d → ℝ)
    (hu : MemLp u 2
      ((volume : Measure (SpaceTime d)).restrict
        (Ioo (-(r ^ (2 * s))) 0 ×ˢ Metric.ball (0 : Space d) r)))
    (ψ : Space d → ℝ)
    (hψ : MemLp ψ 2
      ((volume : Measure (Space d)).restrict (Metric.ball (0 : Space d) r)))
    (A : Set (Space d)) (hAmeas : MeasurableSet A)
    (hAsub : A ⊆ Metric.ball (0 : Space d) r)
    (hApos : 0 < (volume : Measure (Space d)) A)
    (m : ℝ) (hm : 0 < m)
    (hψlower : ∀ᵐ x ∂((volume : Measure (Space d)).restrict A), m ≤ ψ x) :
    let q : ℝ :=
      (∫ t in Ioo (-(r ^ (2 * s))) 0,
        ∫ x in Metric.ball (0 : Space d) r, u (t, x) * ψ x) /
        (r ^ (2 * s) *
          ∫ x in Metric.ball (0 : Space d) r, ψ x ^ 2)
    0 < r ^ (2 * s) *
        (∫ x in Metric.ball (0 : Space d) r, ψ x ^ 2) ∧
      Integrable (fun z : SpaceTime d => u z * ψ z.2)
        ((volume : Measure (SpaceTime d)).restrict
          (Ioo (-(r ^ (2 * s))) 0 ×ˢ Metric.ball (0 : Space d) r)) ∧
      Integrable (fun z : SpaceTime d => ψ z.2 ^ 2)
        ((volume : Measure (SpaceTime d)).restrict
          (Ioo (-(r ^ (2 * s))) 0 ×ˢ Metric.ball (0 : Space d) r)) ∧
      (∫ z, (u z - q * ψ z.2) * ψ z.2 ∂
        ((volume : Measure (SpaceTime d)).restrict
          (Ioo (-(r ^ (2 * s))) 0 ×ˢ Metric.ball (0 : Space d) r))) = 0 ∧
      (∀ b : ℝ, Integrable
        (fun z : SpaceTime d => (u z - b * ψ z.2) * ψ z.2)
        ((volume : Measure (SpaceTime d)).restrict
          (Ioo (-(r ^ (2 * s))) 0 ×ˢ Metric.ball (0 : Space d) r))) ∧
      (∀ b E : ℝ, 0 ≤ E →
        (∀ᵐ z ∂((volume : Measure (SpaceTime d)).restrict
          (Ioo (-(r ^ (2 * s))) 0 ×ˢ Metric.ball (0 : Space d) r)),
          |u z - b * ψ z.2| ≤ E) →
        |q - b| ≤ E *
          (∫ x in Metric.ball (0 : Space d) r, |ψ x|) /
          (∫ x in Metric.ball (0 : Space d) r, ψ x ^ 2)) := by
  dsimp only
  let τ : ℝ := r ^ (2 * s)
  let I : Set ℝ := Ioo (-τ) 0
  let B : Set (Space d) := Metric.ball (0 : Space d) r
  let μI : Measure ℝ := (volume : Measure ℝ).restrict I
  let μB : Measure (Space d) := (volume : Measure (Space d)).restrict B
  let μP : Measure (SpaceTime d) := μI.prod μB
  let ψT : SpaceTime d → ℝ := fun z => ψ z.2
  let Aprod : Set (SpaceTime d) := (Set.univ : Set ℝ) ×ˢ A
  let numP : ℝ := ∫ z, u z * ψT z ∂μP
  let denP : ℝ := ∫ z, ψT z ^ 2 ∂μP
  let qP : ℝ := numP / denP
  let numPaper : ℝ := ∫ t in Ioo (-(r ^ (2 * s))) 0,
    ∫ x in Metric.ball (0 : Space d) r, u (t, x) * ψ x
  let denSpace : ℝ := ∫ x in Metric.ball (0 : Space d) r, ψ x ^ 2
  let l1Space : ℝ := ∫ x in Metric.ball (0 : Space d) r, |ψ x|
  let qPaper : ℝ := numPaper / (τ * denSpace)
  have hτ : 0 < τ := by
    dsimp [τ]
    exact Real.rpow_pos_of_pos hr _
  have hIunivTop : μI Set.univ < ⊤ := by
    change ((volume : Measure ℝ).restrict I) Set.univ < ⊤
    rw [Measure.restrict_apply_univ]
    exact measure_Ioo_lt_top
  have hBunivTop : μB Set.univ < ⊤ := by
    change ((volume : Measure (Space d)).restrict B) Set.univ < ⊤
    rw [Measure.restrict_apply_univ]
    exact measure_ball_lt_top
  let : IsFiniteMeasure μI := ⟨hIunivTop⟩
  let : IsFiniteMeasure μB := ⟨hBunivTop⟩
  let : IsFiniteMeasure μP := inferInstance
  have hImeasure : μI Set.univ = ENNReal.ofReal τ := by
    change ((volume : Measure ℝ).restrict I) Set.univ = _
    rw [Measure.restrict_apply_univ, Real.volume_Ioo]
    congr 1
    dsimp [I, τ]
    ring
  have hIreal : μI.real Set.univ = τ := by
    change (μI Set.univ).toReal = τ
    rw [hImeasure, ENNReal.toReal_ofReal hτ.le]
  have hIpos : 0 < μI Set.univ := by
    rw [hImeasure]
    exact ENNReal.ofReal_pos.mpr hτ
  have hμBA : μB A = (volume : Measure (Space d)) A := by
    change ((volume : Measure (Space d)).restrict B) A = _
    rw [Measure.restrict_apply hAmeas]
    rw [Set.inter_eq_left.mpr hAsub]
  have hAprodMeas : MeasurableSet Aprod :=
    MeasurableSet.univ.prod hAmeas
  have hAprodPos : 0 < μP Aprod := by
    rw [show μP = μI.prod μB by rfl, Measure.prod_prod, hμBA]
    exact ENNReal.mul_pos hIpos.ne' hApos.ne'
  have hQprod :
      (volume : Measure (SpaceTime d)).restrict (I ×ˢ B) = μP := by
    dsimp [μP, μI, μB]
    exact spacetime_restrict_eq_prod I B
  have huP : MemLp u 2 μP := by
    rw [← hQprod]
    exact hu
  have hψP : MemLp ψT 2 μP := by
    simpa only [ψT, μP, μB] using hψ.comp_snd μI
  have hArestrict : μP.restrict Aprod = μI.prod
      ((volume : Measure (Space d)).restrict A) := by
    dsimp [μP, μB, Aprod]
    rw [← Measure.prod_restrict]
    simp only [Measure.restrict_univ]
    rw [Measure.restrict_restrict_of_subset hAsub]
  have hψlowerP : ∀ᵐ z ∂μP.restrict Aprod, m ≤ ψT z := by
    rw [hArestrict]
    exact (Measure.quasiMeasurePreserving_snd
      (μ := μI) (ν := (volume : Measure (Space d)).restrict A)).ae hψlower
  have hproj := scalar_least_squares_projection μP u ψT huP hψP
    Aprod hAprodMeas hAprodPos m hm hψlowerP
  dsimp only at hproj
  rcases hproj with ⟨_hnumInt, _hdenInt, _hresSq, hdenPpos,
    horthP, _hsquare, _hmin⟩
  have horthP' :
      (∫ z, (u z - qP * ψT z) * ψT z ∂μP) = 0 := by
    simpa only [qP, numP, denP, ψT] using horthP
  have hcoeff := scalar_projection_coefficient_error_bound μP u ψT huP hψP
    Aprod hAprodMeas hAprodPos m hm hψlowerP
  dsimp only at hcoeff
  rcases hcoeff with ⟨hψabsP, hcrossP, _hdenCoeff, hboundP, _hboundedBound⟩
  have hboundP' (b E : ℝ) (hE : 0 ≤ E)
      (hres : ∀ᵐ z ∂μP, |u z - b * ψT z| ≤ E) :
      |qP - b| ≤ E * (∫ z, |ψT z| ∂μP) / denP := by
    simpa only [qP, numP, denP, ψT] using hboundP b E hE hres
  have hnumEq : numP = numPaper := by
    change (∫ z, u z * ψT z ∂μI.prod μB) = _
    rw [integral_prod _ (show Integrable (fun z : SpaceTime d =>
      u z * ψT z) μP from huP.integrable_mul hψP)]
  have hdenEq : denP = τ * denSpace := by
    exact (integral_fun_snd (μ := μI) (ν := μB)
      (fun x : Space d => ψ x ^ 2)).trans (by
        change μI.real Set.univ * denSpace = τ * denSpace
        rw [hIreal])
  have hl1Eq : (∫ z, |ψT z| ∂μP) = τ * l1Space := by
    exact (integral_fun_snd (μ := μI) (ν := μB)
      (fun x : Space d => |ψ x|)).trans (by
        change μI.real Set.univ * l1Space = τ * l1Space
        rw [hIreal])
  have hqEq : qPaper = qP := by
    dsimp [qPaper, qP]
    rw [← hnumEq, ← hdenEq]
  have hdenSpacePos : 0 < denSpace := by
    have hprodPos : 0 < τ * denSpace := by
      rw [← hdenEq]
      exact hdenPpos
    exact (mul_pos_iff_of_pos_left hτ).mp hprodPos
  have hscaledDenPos : 0 < τ * denSpace := mul_pos hτ hdenSpacePos
  have hnumIntActual : Integrable (fun z : SpaceTime d => u z * ψ z.2)
      ((volume : Measure (SpaceTime d)).restrict (I ×ˢ B)) := by
    rw [hQprod]
    exact huP.integrable_mul hψP
  have hdenIntActual : Integrable (fun z : SpaceTime d => ψ z.2 ^ 2)
      ((volume : Measure (SpaceTime d)).restrict (I ×ˢ B)) := by
    rw [hQprod]
    exact hψP.integrable_sq
  have horthPaperP :
      (∫ z, (u z - qPaper * ψT z) * ψT z ∂μP) = 0 := by
    rw [hqEq]
    exact horthP'
  have horthActual :
      (∫ z, (u z - qPaper * ψT z) * ψT z ∂
        ((volume : Measure (SpaceTime d)).restrict (I ×ˢ B))) = 0 := by
    rw [hQprod]
    exact horthPaperP
  have hcrossActual (b : ℝ) :
      Integrable (fun z : SpaceTime d => (u z - b * ψ z.2) * ψ z.2)
        ((volume : Measure (SpaceTime d)).restrict (I ×ˢ B)) := by
    rw [hQprod]
    exact hcrossP b
  refine ⟨?_, hnumIntActual, hdenIntActual, ?_, hcrossActual, ?_⟩
  · simpa only [τ, denSpace] using hscaledDenPos
  · simpa only [qPaper, ψT] using horthActual
  · intro b E hE hres
    have hresP : ∀ᵐ z ∂μP, |u z - b * ψT z| ≤ E := by
      rw [← hQprod]
      exact hres
    have hb := hboundP' b E hE hresP
    rw [hl1Eq, hdenEq] at hb
    have hfinal : |qPaper - b| ≤ E * l1Space / denSpace := by
      calc
        |qPaper - b| = |qP - b| := by rw [hqEq]
        _ ≤ E * (τ * l1Space) / (τ * denSpace) := hb
        _ = E * l1Space / denSpace := by
          field_simp [hτ.ne', hdenSpacePos.ne']
    simpa only [qPaper, numPaper, τ, denSpace, I, B] using hfinal

end MathLeanDirichletHeatKernelBounds.Internal
