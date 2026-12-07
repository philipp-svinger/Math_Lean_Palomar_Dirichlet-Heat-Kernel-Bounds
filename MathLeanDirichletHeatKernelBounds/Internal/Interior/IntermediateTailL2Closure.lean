/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Interior.IntermediateTailRecurrence
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.MixedL2Embedding
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.MixedNormRestriction
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.InterpolationIteration
import MathLeanDirichletHeatKernelBounds.Internal.Interior.PhysicalWeakTailL2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Radius iteration for the time-L² intermediate-tail bound, starting from the recurrence for the
local mixed norm. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open MeasureTheory Set Filter
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ENNReal NNReal Interval

private theorem intermediateTail_sqrt_budget {A T C x : ℝ} (hA : 0 ≤ A)
    (hT : 0 ≤ T) (hC : 0 ≤ C) (hx : 0 ≤ x) (h : x ^ 2 ≤ C * (A + T ^ 2)) :
    x ≤ Real.sqrt C * (Real.sqrt A + T) := by
  have hsumSq : A + T ^ 2 ≤ (Real.sqrt A + T) ^ 2 := by
    rw [add_sq, Real.sq_sqrt hA]
    nlinarith only [mul_nonneg (Real.sqrt_nonneg A) hT]
  refine (sq_le_sq₀ hx (by positivity)).1 (h.trans ?_)
  rw [mul_pow, Real.sq_sqrt hC]
  exact mul_le_mul_of_nonneg_left hsumSq hC

/-- The actual intermediate-tail L²-time estimate from the original weak PDE
and ordinary-tail data. Constants are fixed before the kernel, solution, and
tail exponent. The output records the actual local and tail integrability as
well as both the squared and square-root forms of the bound. -/
theorem publicWeak_intermediateTail_l2_closure_exists
    {d : ℕ} (hd : 0 < d) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hds : 2 * s < (d : ℝ)) :
    ∀ (lambda Lambda : ℝ), 0 < lambda → lambda ≤ Lambda →
      ∃ Cdata : ℝ, 0 < Cdata ∧
        ∀ (K : Kernel d), IsEllipticKernel s lambda Lambda K →
          ∀ (u : SpaceTime d → ℝ),
            IsWeakSolution s K (Ioo (-1) 0)
              (Metric.ball (0 : Space d) (16 / 7)) u (fun _ => 0) →
            (∀ᵐ z ∂volume.restrict
              (Ioo (-1 : ℝ) 0 ×ˢ (Set.univ : Set (Space d))), 0 ≤ u z) →
            ∀ (pTail : ℝ≥0∞), 2 ≤ pTail →
              tailTimeNorm pTail (Ioo (-1) 0) s (8 / 7)
                (0 : Space d) u < ⊤ →
              let Iouter : Set ℝ := Ioo (-1) 0
              let Bunit : Set (Space d) :=
                Metric.ball (0 : Space d) 1
              let Qunit : Set (SpaceTime d) := Iouter ×ˢ Bunit
              let A : ℝ := ∫ z in Qunit, u z ^ 2
              let tailHalf : ℝ → ℝ := fun t =>
                (tail s (1 / 2) (0 : Space d) u t).toReal
              let T : ℝ := ∫ t in Iouter, tailHalf t
              Integrable (fun z : SpaceTime d => u z ^ 2)
                (volume.restrict Qunit) ∧
              (∀ᵐ t ∂volume.restrict Iouter,
                tail s (1 / 2) (0 : Space d) u t < ⊤) ∧
              MemLp tailHalf 2 (volume.restrict Iouter) ∧
              Integrable tailHalf (volume.restrict Iouter) ∧
              0 ≤ A ∧ 0 ≤ T ∧
              let Ihalf : Set ℝ := Ioo (-(1 / 2 : ℝ) ^ (2 * s)) 0
              let Bhalf : Set (Space d) :=
                Metric.ball (0 : Space d) (1 / 2)
              mixedLpNorm ∞ 2 Ihalf Bhalf u < ⊤ ∧
              (mixedLpNorm ∞ 2 Ihalf Bhalf u).toReal ^ 2 ≤
                Cdata * (A + T ^ 2) ∧
              mixedLpNorm ∞ 2 Ihalf Bhalf u ≤
                ENNReal.ofReal (Cdata * (Real.sqrt A + T)) := by
  intro lambda Lambda hlambda hLambda
  obtain ⟨Cstep, hCstep, kappa, hkappa, eta, heta, hetaSmall, hcore⟩ :=
    publicWeak_intermediateTail_twoRadius_recurrence_exists
      hd hs0 hs1 hds lambda Lambda hlambda hLambda
  let Cbase : ℝ := 2 * Cstep * (1 / 4 : ℝ) ^ (-kappa)
  have hCbase : 0 < Cbase := by
    dsimp [Cbase]
    positivity
  let Cdata : ℝ := 1 + Cbase + Real.sqrt Cbase
  have hCdata : 0 < Cdata := by
    dsimp [Cdata]
    positivity
  have hCbaseLe : Cbase ≤ Cdata := by
    dsimp [Cdata]
    linarith [Real.sqrt_nonneg Cbase]
  have hsqrtCbaseLe : Real.sqrt Cbase ≤ Cdata := by
    dsimp [Cdata]
    linarith [hCbase.le]
  refine ⟨Cdata, hCdata, ?_⟩
  intro K hK u hweak hnonneg pTail hpTail htail
  let Iouter : Set ℝ := Ioo (-1) 0
  let Bparent : Set (Space d) := Metric.ball (0 : Space d) (16 / 7)
  let Bunit : Set (Space d) := Metric.ball (0 : Space d) 1
  let Ihalf : Set ℝ := Ioo (-(1 / 2 : ℝ) ^ (2 * s)) 0
  let Bhalf : Set (Space d) := Metric.ball (0 : Space d) (1 / 2)
  let Qunit : Set (SpaceTime d) := Iouter ×ˢ Bunit
  let A : ℝ := ∫ z in Qunit, u z ^ 2
  let tailHalf : ℝ → ℝ := fun t =>
    (tail s (1 / 2) (0 : Space d) u t).toReal
  let T : ℝ := ∫ t in Iouter, tailHalf t
  let M : ℝ := (mixedLpNorm ∞ 2 Iouter Bunit u).toReal ^ 2
  let F : ℝ → ℝ := fun r =>
    (mixedLpNorm ∞ 2 (Ioo (-r ^ (2 * s)) 0)
      (Metric.ball (0 : Space d) r) u).toReal ^ 2
  obtain ⟨hA0, hT0, hM0, hFdata, hstep⟩ :=
    hcore K hK u hweak hnonneg pTail hpTail htail
  have hum : AEStronglyMeasurable u
      (volume.restrict (Iouter ×ˢ (Set.univ : Set (Space d)))) :=
    hweak.2.2.2.1
  have hmixInf : mixedLpNorm ∞ 2 Iouter Bparent u < ⊤ :=
    hweak.2.2.2.2.2.1
  have hmixTwo : mixedLpNorm 2 2 Iouter Bparent u < ⊤ :=
    hweak.2.2.2.2.2.2.1
  have hBunitParent : Bunit ⊆ Bparent :=
    Metric.ball_subset_ball (by norm_num : (1 : ℝ) ≤ 16 / 7)
  have humParent : AEStronglyMeasurable u
      (volume.restrict (Iouter ×ˢ Bparent)) :=
    hum.mono_measure (Measure.restrict_mono
      (Set.prod_mono (Set.Subset.refl Iouter) (subset_univ Bparent)) le_rfl)
  have huL2Parent : MemLp u 2 (volume.restrict (Iouter ×ˢ Bparent)) :=
    memLp_two_of_finite_mixedLpNorm 2 2 le_rfl le_rfl Iouter
      measure_Ioo_lt_top Bparent measure_ball_lt_top u humParent hmixTwo
  have huL2Unit : MemLp u 2 (volume.restrict Qunit) :=
    huL2Parent.mono_measure (Measure.restrict_mono
      (Set.prod_mono (Set.Subset.refl Iouter) hBunitParent) le_rfl)
  have hAint : Integrable (fun z : SpaceTime d => u z ^ 2)
      (volume.restrict Qunit) := huL2Unit.integrable_sq
  have hunitNormFinite := (mixedLpNorm_mono_of_aestronglyMeasurable ∞ 2
    (Subset.rfl : Iouter ⊆ Iouter) hBunitParent humParent).trans_lt hmixInf
  have htimeHalf : Ihalf ⊆ Iouter := by
    intro t ht
    have hhalfPow : (1 / 2 : ℝ) ^ (2 * s) ≤ 1 := by
      simpa only [Real.one_rpow] using
        Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num : (1 / 2 : ℝ) ≤ 1)
          (by positivity : 0 ≤ 2 * s)
    exact ⟨lt_of_le_of_lt (neg_le_neg hhalfPow) ht.1, ht.2⟩
  have hspaceHalf : Bhalf ⊆ Bunit :=
    Metric.ball_subset_ball (by norm_num : (1 / 2 : ℝ) ≤ 1)
  have hhalfNormFinite := (mixedLpNorm_mono_of_aestronglyMeasurable ∞ 2 htimeHalf hspaceHalf
    (hum.mono_measure (Measure.restrict_mono_set _ (prod_mono_right (subset_univ Bunit))))).trans_lt
      hunitNormFinite
  have htailParent : tailTimeNorm pTail Iouter s
      ((16 / 7 : ℝ) / 2) (0 : Space d) u < ⊤ := by
    simpa only [Iouter, show (16 / 7 : ℝ) / 2 = 8 / 7 by norm_num]
      using htail
  obtain ⟨htailHalfFiniteAE, htailHalfL2⟩ :=
    publicWeak_physical_ordinaryTail_memLp_two hd hs0 (-1) 0
      (0 : Space d) (16 / 7) (by norm_num) K u (fun _ => 0) hweak
      pTail hpTail htailParent (0 : Space d) (1 / 2) (by norm_num)
  have htailHalfInt : Integrable tailHalf (volume.restrict Iouter) :=
    MemLp.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2) htailHalfL2
  have htimeTailNonneg : ∀ᵐ t ∂volume.restrict Iouter, 0 ≤ tailHalf t :=
    Filter.Eventually.of_forall (fun _ => ENNReal.toReal_nonneg)
  have hTnonneg : 0 ≤ T := by
    dsimp [T]
    exact integral_nonneg_of_ae htimeTailNonneg
  let Aparameter : ℝ := Cstep * (A + T ^ 2)
  have hAparameter : 0 ≤ Aparameter :=
    mul_nonneg hCstep.le (add_nonneg hA0 (sq_nonneg T))
  have hFnonneg : ∀ r, 1 / 2 ≤ r → r < 1 → 0 ≤ F r :=
    fun r hrhalf hr1 => (hFdata r hrhalf hr1).1
  have hFbound : ∀ r, 1 / 2 ≤ r → r < 1 → F r ≤ M :=
    fun r hrhalf hr1 => (hFdata r hrhalf hr1).2
  have hstepIter : ∀ x y, 1 / 2 ≤ x → x < y → y < 1 →
      F x ≤ eta * F y + Aparameter * (y - x) ^ (-kappa) + 0 := by
    intro x y hx hxy hy
    have h := hstep x y hx hxy hy
    calc
      F x ≤ eta * F y + Cstep * (y - x) ^ (-kappa) *
          (A + T ^ 2) := h
      _ = eta * F y + Aparameter * (y - x) ^ (-kappa) + 0 := by
        dsimp [Aparameter]
        ring
  have hiteration :=
    radius_interpolation_iteration kappa Aparameter 0 M
      (1 / 2) 1 eta F hkappa hAparameter (by norm_num) hM0
      (by norm_num) (by norm_num) heta.le hetaSmall
      hFnonneg hFbound hstepIter
  have hiterationQuarter : F (1 / 2) ≤
      2 * (Aparameter * (1 / 4 : ℝ) ^ (-kappa) + 0) := by
    have hquarter : ((1 : ℝ) - 1 / 2) / 2 = 1 / 4 := by norm_num
    simpa only [hquarter] using hiteration
  have hFhalf : F (1 / 2) ≤ Cbase * (A + T ^ 2) := by
    calc
      F (1 / 2) ≤ 2 * (Aparameter * (1 / 4 : ℝ) ^ (-kappa) + 0) :=
        hiterationQuarter
      _ = Cbase * (A + T ^ 2) := by
        dsimp [Cbase, Aparameter]
        ring
  have hrealSquaredBase :
      (mixedLpNorm ∞ 2 Ihalf Bhalf u).toReal ^ 2 ≤
        Cbase * (A + T ^ 2) := by
    simpa only [F, Ihalf, Bhalf] using hFhalf
  have hFhalfData : F (1 / 2) ≤ Cdata * (A + T ^ 2) := by
    calc
      F (1 / 2) ≤ Cbase * (A + T ^ 2) := hFhalf
      _ ≤ Cdata * (A + T ^ 2) :=
        mul_le_mul_of_nonneg_right hCbaseLe
          (add_nonneg hA0 (sq_nonneg T))
  have hrealSquared :
      (mixedLpNorm ∞ 2 Ihalf Bhalf u).toReal ^ 2 ≤
        Cdata * (A + T ^ 2) := by
    simpa only [F, Ihalf, Bhalf] using hFhalfData
  have hrealNormBound := (intermediateTail_sqrt_budget hA0 hTnonneg hCbase.le
    ENNReal.toReal_nonneg hrealSquaredBase).trans
      (mul_le_mul_of_nonneg_right hsqrtCbaseLe (add_nonneg (Real.sqrt_nonneg A) hTnonneg))
  have hnormExtendedBound :
      mixedLpNorm ∞ 2 Ihalf Bhalf u ≤
        ENNReal.ofReal (Cdata * (Real.sqrt A + T)) := by
    rw [← ENNReal.ofReal_toReal hhalfNormFinite.ne]
    exact ENNReal.ofReal_le_ofReal hrealNormBound
  refine ⟨hAint, htailHalfFiniteAE, htailHalfL2, htailHalfInt,
    hA0, hT0, hhalfNormFinite, hrealSquared, hnormExtendedBound⟩

end MathLeanDirichletHeatKernelBounds.Internal.Interior
