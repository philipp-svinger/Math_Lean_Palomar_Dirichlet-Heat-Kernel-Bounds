/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Interior.HalfScaleTailLocalData
public import MathLeanDirichletHeatKernelBounds.Internal.Interior.ShiftedTailLocalBound
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.KernelScaling
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! The intermediate-tail bound removes the annular mixed norm from the unit local boundedness
estimate. See `Kassmann2024-v2-main.tex`, lines 605–658 and 736–794. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open MeasureTheory Set Filter
open MathLeanDirichletHeatKernelBounds.Internal
open MathLeanDirichletHeatKernelBounds.Internal.Variational
open scoped ENNReal NNReal Interval

/-- Scalar absorption only, with no PDE or conclusion premise. -/
private theorem unit_l1_tail_scalar_budget
    (c cu cs x t : ℝ) (hc : 0 ≤ c) (hcu : 0 ≤ cu) (hcs : 0 ≤ cs)
    (hx : 0 ≤ x) (ht : 0 ≤ t) :
    c * (x + t) + cu * Real.sqrt c * x + cs * c * t ≤
      (c + cu * Real.sqrt c + cs * c + 1) * (x + t) := by
  have hcross₁ : 0 ≤ cu * Real.sqrt c * t :=
    mul_nonneg (mul_nonneg hcu (Real.sqrt_nonneg c)) ht
  have hcross₂ : 0 ≤ cs * c * x :=
    mul_nonneg (mul_nonneg hcs hc) hx
  nlinarith only [hcross₁, hcross₂, hx, ht]

/-- Improved time-L¹-tail local bound in the natural homogeneous symmetric
quadratic weak class. The output cylinder has radius one quarter. The original
extended p-tail is only a finiteness premise, including p = infinity; its size
does not enter the constant. Actual mass integrability and AE extended-tail
finiteness are produced internally before real-tail quantities are used. -/
theorem publicWeak_unit_l1_tail_local_bound_exists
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
    let Qunit : Set (SpaceTime d) := Iunit ×ˢ Metric.ball (0 : Space d) 1
    let A : ℝ := ∫ z in Qunit, u z ^ 2
    let tailHalf : ℝ → ℝ := fun t => (tail s (1 / 2) (0 : Space d) u t).toReal
    let T : ℝ := ∫ t in Iunit, tailHalf t
    let Qquarter : Set (SpaceTime d) :=
      Ioo (-(1 / 4 : ℝ) ^ (2 * s)) 0 ×ˢ Metric.ball (0 : Space d) (1 / 4)
    Integrable (fun z : SpaceTime d => u z ^ 2) (volume.restrict Qunit) ∧
    (∀ᵐ t ∂(volume : Measure ℝ).restrict Iunit,
      tail s (1 / 2) (0 : Space d) u t < ⊤) ∧
    MemLp tailHalf 2 (volume.restrict Iunit) ∧
    Integrable tailHalf (volume.restrict Iunit) ∧
    0 ≤ A ∧ 0 ≤ T ∧ 0 ≤ C * (Real.sqrt A + T) ∧
    eLpNorm u ∞ (volume.restrict Qquarter) ≤
      ENNReal.ofReal (C * (Real.sqrt A + T)) ∧
    eLpNorm u ∞ (volume.restrict Qquarter) < ⊤ := by
  -- Both factories, hence the final constant, precede K, u and pTail.
  obtain ⟨Csc, hCsc, hscale⟩ :=
    publicWeak_halfScale_tail_local_data_exists
      hd hs0 hs1 hds lambda Lambda hlambda hLambda
  obtain ⟨Cstatic, hCstatic, Cu, hCu, alpha, _halphaEq, _halpha, hlocal⟩ :=
    publicWeak_original_shiftedTail_local_bound_exists
      hd hs0 hs1 hds hlambda hLambda
  let C : ℝ := Csc + Cu * Real.sqrt Csc + Cstatic * Csc + 1
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro K hK u hweak hnonneg pTail hpTail htail
    Iunit Qunit A tailHalf T Qquarter
  let R : ℝ := 1 / 2
  let O : Space d ≃ₗᵢ[ℝ] Space d := LinearIsometryEquiv.refl ℝ (Space d)
  let P : SpaceTime d ≃ₜ SpaceTime d :=
    spacetimeAffine 0 (0 : Space d) R s (by dsimp only [R]; norm_num) O
  let uHalf : SpaceTime d → ℝ := fun z => u (P z)
  let Khalf : Kernel d :=
    rescaleKernel K s 0 0 R (by dsimp only [R]; norm_num) O
  let Nhalf : ℝ≥0∞ :=
    mixedLpNorm ∞ 2 Iunit (Metric.ball (0 : Space d) 1) uHalf
  let QouterHalf : Set (SpaceTime d) :=
    Ioo (-(3 / 4 : ℝ) ^ (2 * s)) 0 ×ˢ Metric.ball (0 : Space d) (3 / 4)
  let Ahalf : ℝ := ∫ z in QouterHalf, uHalf z ^ 2
  let Thalf : ℝ := ∫ t in Iunit, (tail s 1 (0 : Space d) uHalf t).toReal
  let QinnerHalf : Set (SpaceTime d) :=
    Ioo (-(1 / 2 : ℝ) ^ (2 * s)) 0 ×ˢ Metric.ball (0 : Space d) (1 / 2)
  -- Apply this exact factory once. No quantitative rescaled input is supplied.
  obtain ⟨hAint, htailFinite, htailTwo, hTint, hA0, hT0,
    hKhalf, hweakHalf, hnonnegHalf, htailHalfTwo, hNfinite, hNbound,
    _hAhalfInt, _hAhalf0, hAhalfBound, _hThalfInt, _htailHalfFinite,
    hThalf0, hThalfBound, htransport⟩ :=
    hscale K hK u hweak hnonneg pTail hpTail htail
  have hbudget0 : 0 ≤ C * (Real.sqrt A + T) :=
    mul_nonneg hC.le (add_nonneg (Real.sqrt_nonneg A) hT0)
  -- The extended bound is finite BEFORE converting Nhalf to a real number.
  have hNmajorantFinite : ENNReal.ofReal (Csc * (Real.sqrt A + T)) ≠ ⊤ :=
    ENNReal.ofReal_ne_top
  have hNreal : Nhalf.toReal ≤ Csc * (Real.sqrt A + T) := by
    change Nhalf ≤ ENNReal.ofReal (Csc * (Real.sqrt A + T)) at hNbound
    have h := ENNReal.toReal_mono hNmajorantFinite hNbound
    rw [ENNReal.toReal_ofReal
      (mul_nonneg hCsc.le (add_nonneg (Real.sqrt_nonneg A) hT0))] at h
    exact h
  have hsqrt : Real.sqrt Ahalf ≤ Real.sqrt Csc * Real.sqrt A := by
    calc
      Real.sqrt Ahalf ≤ Real.sqrt (Csc * A) := Real.sqrt_le_sqrt hAhalfBound
      _ = Real.sqrt Csc * Real.sqrt A := Real.sqrt_mul hCsc.le A
  -- Module 754 already proves all zero-mass/primitive/iteration branches.
  obtain ⟨_hNfinite', _hN0, _hAint', _hA0', _htailFinite', _htailTwo',
    _hTint', _hT0', hboundHalf⟩ :=
    hlocal Khalf hKhalf uHalf hweakHalf hnonnegHalf 2 (by norm_num) htailHalfTwo
  have hboundAtOne := hboundHalf 1 zero_lt_one le_rfl
  have hlocalNorm : eLpNorm uHalf ∞ (volume.restrict QinnerHalf) ≤
      ENNReal.ofReal (Nhalf.toReal + Cu * Real.sqrt Ahalf + Cstatic * Thalf) := by
    simpa only [one_mul, Real.one_rpow, mul_one] using hboundAtOne.2.1
  have hlocalRhs0 : 0 ≤ Nhalf.toReal + Cu * Real.sqrt Ahalf + Cstatic * Thalf :=
    add_nonneg (add_nonneg ENNReal.toReal_nonneg
      (mul_nonneg hCu.le (Real.sqrt_nonneg Ahalf)))
      (mul_nonneg hCstatic.le hThalf0)
  have habsorb : Nhalf.toReal + Cu * Real.sqrt Ahalf + Cstatic * Thalf ≤
      C * (Real.sqrt A + T) := by
    calc
      Nhalf.toReal + Cu * Real.sqrt Ahalf + Cstatic * Thalf ≤
          Csc * (Real.sqrt A + T) +
            Cu * (Real.sqrt Csc * Real.sqrt A) + Cstatic * (Csc * T) :=
        add_le_add (add_le_add hNreal (mul_le_mul_of_nonneg_left hsqrt hCu.le))
          (mul_le_mul_of_nonneg_left hThalfBound hCstatic.le)
      _ = Csc * (Real.sqrt A + T) +
          Cu * Real.sqrt Csc * Real.sqrt A + Cstatic * Csc * T := by
        rw [mul_assoc Cu, mul_assoc Cstatic]
      _ ≤ C * (Real.sqrt A + T) :=
        unit_l1_tail_scalar_budget Csc Cu Cstatic (Real.sqrt A) T
          hCsc.le hCu.le hCstatic.le (Real.sqrt_nonneg A) hT0
  have hnorm : eLpNorm u ∞ (volume.restrict Qquarter) ≤
      ENNReal.ofReal (C * (Real.sqrt A + T)) := by
    calc
      eLpNorm u ∞ (volume.restrict Qquarter) =
          eLpNorm uHalf ∞ (volume.restrict QinnerHalf) := htransport.symm
      _ ≤ ENNReal.ofReal
          (Nhalf.toReal + Cu * Real.sqrt Ahalf + Cstatic * Thalf) := hlocalNorm
      _ ≤ ENNReal.ofReal (C * (Real.sqrt A + T)) := ENNReal.ofReal_le_ofReal habsorb
  exact ⟨hAint, htailFinite, htailTwo, hTint, hA0, hT0, hbudget0,
    hnorm, hnorm.trans_lt ENNReal.ofReal_lt_top⟩

end MathLeanDirichletHeatKernelBounds.Internal.Interior
