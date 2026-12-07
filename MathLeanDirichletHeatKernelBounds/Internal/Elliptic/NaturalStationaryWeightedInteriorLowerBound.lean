/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.NaturalStationaryPhysicalL1WeakHarnack
public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.NaturalStationaryPhysicalTailBound
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.QuantitativeWeightedTail
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Weighted interior lower control for nonnegative stationary natural-carrier
solutions. Mass and ordinary tail estimates are used on the same physical ball. -/

@[expose] public section
noncomputable section
namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open MeasureTheory Set Metric Filter
open MathLeanDirichletHeatKernelBounds.Internal
open MathLeanDirichletHeatKernelBounds.Internal.Variational
open scoped ENNReal

private theorem naturalInteriorLower_form_restrict
    {d : ℕ} {s : ℝ} (K : Kernel d) (u : Space d → ℝ)
    {D E : Set (Space d)} (hDE : D ⊆ E)
    (hform : ∀ p : HsZero d s E,
      energyForm K 0 u (Hs.toL2 s (p : Hs d s)) = 0) :
    ∀ p : HsZero d s D,
      energyForm K 0 u (Hs.toL2 s (p : Hs d s)) = 0 := by
  intro p
  have hcoe : (HsZero.mono s hDE p : Hs d s) = (p : Hs d s) := by
    unfold HsZero.mono
    exact Submodule.coe_inclusion _ p
  have h := hform (HsZero.mono s hDE p)
  rw [hcoe] at h
  exact h

/-- The weighted norm of a nonnegative natural-carrier harmonic profile is
controlled at every point of an interior ball. The constant precedes the
center, kernel and raw profile and depends only on structural data and rho. -/
theorem elliptic_natural_stationary_weighted_interior_lower_bound_exists
    {d : ℕ} (hd : 0 < d) {s lambda Lambda : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1)
    (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda)
    (rho : ℝ) (hrho : 0 < rho) (hrhoLe : rho ≤ 1 / 4) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (x₀ : Space d), ‖x₀‖ ≤ 1 / 2 →
      ∀ (K0 : Space d → Space d → ℝ≥0∞),
      IsEllipticKernel s lambda Lambda (fun _ => K0) →
      ∀ (u : Space d → ℝ), Continuous u →
      (∀ L : ℝ, 0 < L →
        MemLocalEnergy s (ball (0 : Space d) L) (ball (0 : Space d) L) u) →
      weightedTailNorm s u < ∞ →
      (∀ p : HsZero d s (ball x₀ (2 * rho)),
        energyForm (fun _ => K0) 0 u (Hs.toL2 s (p : Hs d s)) = 0) →
      (∀ᵐ x ∂(volume : Measure (Space d)), 0 ≤ u x) →
      ∀ x ∈ ball x₀ rho, (weightedTailNorm s u).toReal ≤ C * u x := by
  obtain ⟨Cm, hCm, hMass⟩ :=
    elliptic_natural_stationary_physical_l1_weak_harnack_exists hd hs0 hs1 hlambda hLambda
  obtain ⟨Ct, hCt, hTail⟩ :=
    elliptic_natural_stationary_physical_positive_tail_bound_exists hd hs0 hs1 hlambda hLambda
  obtain ⟨Q, hQ, hCompare⟩ :=
    weighted_tail_local_mass_and_tail_comparisons_exists hd hs0
  let R : ℝ := 7 * rho / 16
  let r : ℝ := R / 8
  have hR : 0 < R := div_pos (mul_pos (by norm_num) hrho) (by norm_num)
  have hr : 0 < r := div_pos hR (by norm_num)
  have hrLe : r ≤ 1 := by dsimp only [r, R]; linarith only [hrhoLe]
  have hscale : 16 * R / 7 = rho := by dsimp only [R]; ring
  have hmassRadius : r ≤ 9 * R / 20 := by dsimp only [r]; linarith only [hR]
  let C : ℝ := Cm * R ^ (d : ℝ) + Q * r ^ (-(2 * s)) * Ct
  have hC : 0 < C := add_pos
    (mul_pos hCm (Real.rpow_pos_of_pos hR _))
    (mul_pos (mul_pos hQ (Real.rpow_pos_of_pos hr _)) hCt)
  refine ⟨C, hC, ?_⟩
  intro x₀ hx₀ K0 hK u hucont huLocal hutail hform hn x hx
  have hxDist : dist x x₀ < rho := mem_ball.mp hx
  have hxNorm : ‖x‖ ≤ 1 := by
    have ht := dist_triangle x x₀ (0 : Space d)
    simp only [dist_zero_right] at ht
    linarith only [ht, hxDist, hx₀, hrhoLe]
  have hball : ball x rho ⊆ ball x₀ (2 * rho) := by
    intro y hy
    have hyDist := mem_ball.mp hy
    have ht := dist_triangle y x x₀
    exact mem_ball.mpr (by linarith only [ht, hyDist, hxDist])
  have hDE : ball x (16 * R / 7) ⊆ ball x₀ (2 * rho) := by
    rw [hscale]
    exact hball
  have hformSmall := naturalInteriorLower_form_restrict (fun _ : ℝ => K0) u hDE hform
  obtain ⟨hMassInt, _hMassNonneg, hMassBound⟩ :=
    hMass x R hR K0 hK u hucont huLocal hutail hformSmall hn
  obtain ⟨_hTailFinite, hTailBound⟩ :=
    hTail x R hR K0 hK u hucont huLocal hutail hformSmall hn
  obtain ⟨_hUnitInt, _hUnitMass, hComparisons⟩ :=
    hCompare u hucont.measurable.aemeasurable hutail
  have hreverse := (hComparisons x hxNorm r hr hrLe).2.2
  have hsmallLarge : ball x r ⊆ ball x (9 * R / 20) := ball_subset_ball hmassRadius
  have hSmallInt : Integrable u (volume.restrict (ball x r)) :=
    hMassInt.mono_measure (Measure.restrict_mono_set volume hsmallLarge)
  have hSmallAbsInt : Integrable (fun y => |u y|) (volume.restrict (ball x r)) :=
    hSmallInt.abs
  have hnonnegLarge : ∀ᵐ y ∂(volume : Measure (Space d)).restrict (ball x (9 * R / 20)),
      0 ≤ u y := ae_restrict_of_ae hn
  have hnonnegSmall : ∀ᵐ y ∂(volume : Measure (Space d)).restrict (ball x r),
      0 ≤ u y := ae_restrict_of_ae hn
  have hAbsLe : (∫ y in ball x r, |u y|) ≤ ∫ y in ball x r, u y := by
    apply integral_mono_ae hSmallAbsInt hSmallInt
    filter_upwards [hnonnegSmall] with y hy
    exact (abs_of_nonneg hy).le
  have hlocalMass : (∫ y in ball x r, |u y|) ≤
      ∫ y in ball x (9 * R / 20), u y := by
    exact hAbsLe.trans (setIntegral_mono_set hMassInt hnonnegLarge
      (Eventually.of_forall fun y hy => hsmallLarge hy))
  have hmassAE : ∀ᵐ y ∂(volume : Measure (Space d)).restrict (ball x r),
      (∫ z in ball x (9 * R / 20), u z) ≤ Cm * R ^ (d : ℝ) * u y := hMassBound
  have htailAE : ∀ᵐ y ∂(volume : Measure (Space d)).restrict (ball x r),
      (tail s r x (fun z : SpaceTime d => u z.2) 0).toReal ≤ Ct * u y := hTailBound
  have hcoef : 0 ≤ Q * r ^ (-(2 * s)) :=
    mul_nonneg hQ.le (Real.rpow_pos_of_pos hr _).le
  have hae : ∀ᵐ y ∂(volume : Measure (Space d)).restrict (ball x r),
      (weightedTailNorm s u).toReal ≤ C * u y := by
    filter_upwards [hmassAE, htailAE] with y hmy hty
    calc
      (weightedTailNorm s u).toReal ≤ (∫ z in ball x r, |u z|) +
          Q * r ^ (-(2 * s)) * (tail s r x (fun z : SpaceTime d => u z.2) 0).toReal :=
        hreverse
      _ ≤ (∫ z in ball x (9 * R / 20), u z) +
          Q * r ^ (-(2 * s)) * (tail s r x (fun z : SpaceTime d => u z.2) 0).toReal :=
        add_le_add hlocalMass le_rfl
      _ ≤ Cm * R ^ (d : ℝ) * u y + Q * r ^ (-(2 * s)) * (Ct * u y) :=
        add_le_add hmy (mul_le_mul_of_nonneg_left hty hcoef)
      _ = C * u y := by dsimp only [C]; ring
  have heq : (fun y => max (weightedTailNorm s u).toReal (C * u y)) =ᵐ[
      (volume : Measure (Space d)).restrict (ball x r)] (fun y => C * u y) := by
    filter_upwards [hae] with y hy
    exact max_eq_right hy
  have hc : Continuous (fun y => C * u y) := continuous_const.mul hucont
  have hevery := Measure.eqOn_open_of_ae_eq heq isOpen_ball
    (continuousOn_const.sup hc.continuousOn) hc.continuousOn
  exact max_eq_right_iff.mp (hevery (mem_ball_self hr))

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic
