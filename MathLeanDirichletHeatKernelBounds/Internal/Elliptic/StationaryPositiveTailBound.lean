/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.Stationary
public import MathLeanDirichletHeatKernelBounds.Internal.Interior.UnitPositiveTailWeakHarnack
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.MeasureBasics
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.Tails
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! A stationary elliptic consequence of the all-dimension positive-tail weak
Harnack estimate. -/

@[expose] public section
noncomputable section
namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open MeasureTheory Set Metric
open MathLeanDirichletHeatKernelBounds.Internal
open MathLeanDirichletHeatKernelBounds.Internal.Variational
open MathLeanDirichletHeatKernelBounds.Internal.Interior
open scoped ENNReal

private theorem stationary_positive_tailTimeNorm_eq
    {d : ℕ} (s R : ℝ) (u : Space d → ℝ) :
    tailTimeNorm ∞ (Ioo (-1 : ℝ) 1) s R 0
        (fun z : SpaceTime d => u z.2) =
      tail s R 0 (fun z : SpaceTime d => u z.2) 0 := by
  have hμ : (volume : Measure ℝ).restrict (Ioo (-1 : ℝ) 1) ≠ 0 := by
    rw [ne_eq, Measure.restrict_eq_zero]
    simpa only [Real.volume_Ioo, ENNReal.ofReal_eq_zero] using
      (not_le_of_gt (sub_pos.mpr (by norm_num : (-1 : ℝ) < 1)))
  unfold tailTimeNorm
  change eLpNorm
    (fun _ : ℝ => tail s R 0 (fun z : SpaceTime d => u z.2) 0) ∞ _ = _
  rw [eLpNorm_const _ ENNReal.top_ne_zero hμ]
  simp

/-- A stationary interaction lift with zero elliptic energy form has its
actual positive tail on a smaller ball bounded by its almost-everywhere
values there. The constant depends only on dimension, order, and ellipticity
data, including when `d = 1` and `2 * s ≥ d`. -/
theorem elliptic_stationary_positive_tail_bound_exists
    {d : ℕ} (hd : 0 < d) {s lambda Lambda : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1)
    (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (K0 : Space d → Space d → ℝ≥0∞),
      IsEllipticKernel s lambda Lambda (fun _ => K0) →
      ∀ (u : InteractionLift d s (ball (0 : Space d) (16 / 7))),
      (∀ p : HsZero d s (ball (0 : Space d) (16 / 7)),
        energyForm (fun _ => K0) 0 u (Hs.toL2 s (p : Hs d s)) = 0) →
      (∀ᵐ x ∂(volume : Measure (Space d)), 0 ≤ u x) →
      tail s (1 / 8) (0 : Space d) (fun z : SpaceTime d => u z.2) 0 < ∞ ∧
      ∀ᵐ x ∂(volume : Measure (Space d)).restrict
          (ball (0 : Space d) (1 / 8)),
        (tail s (1 / 8) (0 : Space d) (fun z : SpaceTime d => u z.2) 0).toReal
          ≤ C * u x := by
  obtain ⟨Cweak, hCweak, hweakFactory⟩ :=
    publicWeak_unit_positive_tail_weak_harnack_exists
      hd hs0 hs1 hlambda hLambda
  refine ⟨(8 / 3 : ℝ) * Cweak, mul_pos (by norm_num) hCweak, ?_⟩
  intro K0 hK u hform hnonneg
  have hf0 : MemLp (0 : Space d → ℝ) 2
      (volume.restrict (ball (0 : Space d) (16 / 7))) := MemLp.zero
  have hweak : IsWeakSolution s (fun _ => K0) (Ioo (-1 : ℝ) 1)
      (ball (0 : Space d) (16 / 7)) (fun z : SpaceTime d => u z.2) 0 := by
    apply stationary_isWeakSolution_of_energyForm_eq hd hs0 hs1
      (by norm_num : (-1 : ℝ) < 1)
      (ball (0 : Space d) (16 / 7)) isOpen_ball isBounded_ball
      K0 hK hlambda hLambda (0 : Space d → ℝ) hf0 u
    intro p
    have hz : hf0.toLp (0 : Space d → ℝ) = 0 := MemLp.toLp_zero hf0
    have hpivot :
        (energyTriple hd s hs0 hs1 (ball (0 : Space d) (16 / 7)) isOpen_ball).pivot
          (hf0.toLp (0 : Space d → ℝ)) p = 0 := by
      rw [hz]
      simp only [Variational.HilbertTriple.pivot_apply, inner_zero_left]
    exact (hform p).trans hpivot.symm
  have hnonnegST :
      ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict
        (Ioo (-1 : ℝ) 1 ×ˢ (univ : Set (Space d))),
        0 ≤ u z.2 := by
    rw [spacetime_restrict_eq_prod, Measure.restrict_univ]
    exact (Measure.quasiMeasurePreserving_snd
      (μ := (volume : Measure ℝ).restrict (Ioo (-1 : ℝ) 1))
      (ν := (volume : Measure (Space d)))).ae hnonneg
  have htailEight :
      tail s (8 / 7) (0 : Space d) (fun z : SpaceTime d => u z.2) 0 < ∞ :=
    tail_lt_top_of_weightedTailNorm_lt_top hd s hs0 u.tail
      (0 : Space d) (8 / 7) (by norm_num)
  have htailInput :
      tailTimeNorm ∞ (Ioo (-1 : ℝ) 1) s (8 / 7) 0
          (fun z : SpaceTime d => u z.2) < ∞ := by
    rw [stationary_positive_tailTimeNorm_eq s (8 / 7) u]
    exact htailEight
  have htailSmall :
      tail s (1 / 8) (0 : Space d) (fun z : SpaceTime d => u z.2) 0 < ∞ :=
    tail_lt_top_of_weightedTailNorm_lt_top hd s hs0 u.tail
      (0 : Space d) (1 / 8) (by norm_num)
  obtain ⟨_hTailIntegrable, hTailBound⟩ :=
    hweakFactory (fun _ => K0) hK (fun z : SpaceTime d => u z.2) hweak
      (⊤ : ℝ≥0∞) (by simp) htailInput hnonnegST
  let smallTail : ℝ :=
    (tail s (1 / 8) (0 : Space d) (fun z : SpaceTime d => u z.2) 0).toReal
  have hTailConstant :
      (fun t : ℝ =>
        (tail s (1 / 8) (0 : Space d) (fun z : SpaceTime d => u z.2) t).toReal) =
        fun _ => smallTail := by
    funext t
    dsimp [smallTail]
    rfl
  have hTailIntegralConstant :
      (∫ t in Ioo (-11 / 16 : ℝ) (-5 / 16),
        (tail s (1 / 8) (0 : Space d) (fun z : SpaceTime d => u z.2) t).toReal) =
        (3 / 8 : ℝ) * smallTail := by
    rw [hTailConstant, integral_const]
    simp only [smul_eq_mul, Measure.restrict_apply_univ, measureReal_def,
      Real.volume_Ioo]
    norm_num
  have hTailBoundSlices := ae_slices_of_ae_spacetime_restrict hTailBound
  have hgood :
      ∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioo (3 / 8 : ℝ) (5 / 8)),
        t ∈ Ioo (3 / 8 : ℝ) (5 / 8) ∧
          ∀ᵐ x ∂(volume : Measure (Space d)).restrict
              (ball (0 : Space d) (1 / 8)),
            (∫ t in Ioo (-11 / 16 : ℝ) (-5 / 16),
              (tail s (1 / 8) (0 : Space d)
                (fun z : SpaceTime d => u z.2) t).toReal) ≤ Cweak * u x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hTailBoundSlices]
      with t ht hs
    refine ⟨ht, ?_⟩
    filter_upwards [hs] with x hx
    change
      (∫ t in Ioo (-11 / 16 : ℝ) (-5 / 16),
        (tail s (1 / 8) (0 : Space d) (fun z : SpaceTime d => u z.2) t).toReal)
        ≤ Cweak * u x at hx
    exact hx
  have htimePositive : (3 / 8 : ℝ) < 5 / 8 := by norm_num
  have htimeMeasure :
      (volume : Measure ℝ).restrict (Ioo (3 / 8 : ℝ) (5 / 8)) ≠ 0 := by
    rw [ne_eq, Measure.restrict_eq_zero]
    simpa only [Real.volume_Ioo, ENNReal.ofReal_eq_zero] using
      (not_le_of_gt (sub_pos.mpr htimePositive))
  let : NeZero ((volume : Measure ℝ).restrict (Ioo (3 / 8 : ℝ) (5 / 8))) :=
    ⟨htimeMeasure⟩
  obtain ⟨t, _ht, hslice⟩ := Filter.Eventually.exists hgood
  have hspatialBound :
      ∀ᵐ x ∂(volume : Measure (Space d)).restrict
          (ball (0 : Space d) (1 / 8)),
        (3 / 8 : ℝ) * smallTail ≤ Cweak * u x := by
    filter_upwards [hslice] with x hx
    have hx' := hx
    rw [hTailIntegralConstant] at hx'
    exact hx'
  have hresult :
      ∀ᵐ x ∂(volume : Measure (Space d)).restrict
          (ball (0 : Space d) (1 / 8)),
        smallTail ≤ ((8 / 3 : ℝ) * Cweak) * u x := by
    filter_upwards [hspatialBound] with x hx
    calc
      smallTail = (8 / 3 : ℝ) * ((3 / 8 : ℝ) * smallTail) := by ring
      _ ≤ (8 / 3 : ℝ) * (Cweak * u x) :=
        mul_le_mul_of_nonneg_left hx (by norm_num)
      _ = ((8 / 3 : ℝ) * Cweak) * u x := by ring
  exact ⟨htailSmall, hresult⟩

/-- The stationary tail bound holds at every point where the supplied
representative is continuous on the inner open ball. -/
theorem elliptic_stationary_positive_tail_pointwise_bound_exists
    {d : ℕ} (hd : 0 < d) {s lambda Lambda : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1)
    (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (K0 : Space d → Space d → ℝ≥0∞),
      IsEllipticKernel s lambda Lambda (fun _ => K0) →
      ∀ (u : InteractionLift d s (ball (0 : Space d) (16 / 7))),
      (∀ p : HsZero d s (ball (0 : Space d) (16 / 7)),
        energyForm (fun _ => K0) 0 u (Hs.toL2 s (p : Hs d s)) = 0) →
      (∀ᵐ x ∂(volume : Measure (Space d)), 0 ≤ u x) →
      ContinuousOn (u : Space d → ℝ) (ball (0 : Space d) (1 / 8)) →
      tail s (1 / 8) (0 : Space d) (fun z : SpaceTime d => u z.2) 0 < ∞ ∧
      ∀ x ∈ ball (0 : Space d) (1 / 8),
        (tail s (1 / 8) (0 : Space d) (fun z : SpaceTime d => u z.2) 0).toReal
          ≤ C * u x := by
  obtain ⟨C, hC, hbound⟩ := elliptic_stationary_positive_tail_bound_exists
    hd hs0 hs1 hlambda hLambda
  refine ⟨C, hC, ?_⟩
  intro K0 hK u hform hn hc
  obtain ⟨hfinite, hae⟩ := hbound K0 hK u hform hn
  let T : ℝ :=
    (tail s (1 / 8) (0 : Space d) (fun z : SpaceTime d => u z.2) 0).toReal
  have heq : (fun x => max T (C * u x)) =ᵐ[
      (volume : Measure (Space d)).restrict (ball 0 (1 / 8))]
      (fun x => C * u x) := by
    filter_upwards [hae] with x hx
    exact max_eq_right hx
  have hevery := Measure.eqOn_open_of_ae_eq heq isOpen_ball
    (continuousOn_const.sup (continuousOn_const.mul hc)) (continuousOn_const.mul hc)
  refine ⟨hfinite, ?_⟩
  intro x hx
  exact max_eq_right_iff.mp (hevery hx)

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic
