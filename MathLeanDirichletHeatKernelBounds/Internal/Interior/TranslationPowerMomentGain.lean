/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Interior.TranslationSecondDifferenceGain
public import MathLeanDirichletHeatKernelBounds.Internal.Interior.TranslationSignedPowerTerminalBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A single signed-power gain from an actual first-difference moment bound.
This is the conditional induction step of Byun2023, EI/before1/step3,
not the finite PDE iteration or a Hölder theorem. -/

public section
noncomputable section
namespace MathLeanDirichletHeatKernelBounds.Internal.Interior
open MeasureTheory Set Metric
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ENNReal

/-- The original PDE converts the displayed first-difference induction bound
into a higher joint second-difference moment and a terminal first-difference
moment. Constants are selected before the actual solution and induction bound. -/
theorem publicWeak_translation_power_moment_gain
    {d : ℕ} (hd : 0 < d) {s lambda Lambda : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hlambda : 0 < lambda)
    (hLambda : lambda ≤ Lambda) (p β : ℝ) (hp : 2 ≤ p) (hβ : 0 < β) :
    ∃ C : ℝ, 0 < C ∧
    ∀ {K : Kernel d}, IsEllipticKernel s lambda Lambda K →
    ∀ {u : SpaceTime d → ℝ},
      IsWeakSolution s K (Ioo (-1 : ℝ) 0) (ball 0 2) u 0 →
      (∀ (t : ℝ) (x y a : Space d), K t (x + a) (y + a) = K t x y) →
      tailTimeNorm ∞ (Ioo (-1 : ℝ) 0) s 1 0 u < ∞ →
      (∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict
        (Ioo (-1 : ℝ) 0 ×ˢ ball (0 : Space d) 2), |u z| ≤ 1) →
      ∀ M : ℝ, 0 ≤ M →
      (∀ h : Space d, ‖h‖ ≤ (1 : ℝ) / 256 →
        (∫ t in Ioo (-1 : ℝ) 0, ∫ x in ball (0 : Space d) (1 / 2),
          |u (t, x + h) - u (t, x)| ^ p) ≤ M * ‖h‖ ^ (p * β)) →
      ∀ h : Space d, ‖h‖ ≤ (1 : ℝ) / 256 →
      let S : ℝ := (tailTimeNorm ∞ (Ioo (-1 : ℝ) 0) s 1 0 u).toReal
      let v : SpaceTime d → ℝ := fun z =>
        u (z.1, z.2 + (2 : ℝ) • h) - 2 * u (z.1, z.2 + h) + u z
      MemLp v (ENNReal.ofReal (p + 1))
        (volume.restrict (Ioo (-1 / 2 : ℝ) 0 ×ˢ ball (0 : Space d) (1 / 16))) ∧
      (eLpNorm v (ENNReal.ofReal (p + 1))
        (volume.restrict (Ioo (-1 / 2 : ℝ) 0 ×ˢ ball (0 : Space d) (1 / 16)))) ^
        (p + 1) ≤ ENNReal.ofReal
          (C * (1 + S) * M * ‖h‖ ^ (2 * s + p * β)) ∧
      (∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioo (-1 / 2 : ℝ) 0),
        MemLp (fun x => u (t, x + h) - u (t, x)) (ENNReal.ofReal (p + 1))
          (volume.restrict (ball (0 : Space d) (1 / 8))) ∧
        (eLpNorm (fun x => u (t, x + h) - u (t, x)) (ENNReal.ofReal (p + 1))
          (volume.restrict (ball (0 : Space d) (1 / 8)))) ^ (p + 1) ≤
          ENNReal.ofReal (C * (1 + S) * M * ‖h‖ ^ (p * β))) := by
  obtain ⟨C₂, hC₂, hsecond⟩ :=
    publicWeak_translation_second_difference_gain hd hs0 hs1 hlambda hLambda p hp
  obtain ⟨Cₜ, hCₜ, hterminal⟩ :=
    publicWeak_translation_signed_power_terminal_bound hd hs0 hs1 hlambda hLambda
  let C : ℝ := C₂ + Cₜ * (p + 1)
  have hq : 0 < p + 1 := by linarith only [hp]
  have hC : 0 < C := by dsimp [C]; positivity
  have hC₂le : C₂ ≤ C := by
    dsimp [C]
    linarith only [mul_pos hCₜ hq]
  have hCₜle : Cₜ * (p + 1) ≤ C := by dsimp [C]; linarith only [hC₂]
  refine ⟨C, hC, ?_⟩
  intro K hK u hu htrans htail hlocal M hM hmoment h hh
  let S : ℝ := (tailTimeNorm ∞ (Ioo (-1 : ℝ) 0) s 1 0 u).toReal
  let mass : ℝ := ∫ t in Ioo (-1 : ℝ) 0, ∫ x in ball (0 : Space d) (1 / 2),
    |u (t, x + h) - u (t, x)| ^ p
  have hS : 0 ≤ S := ENNReal.toReal_nonneg
  have hmass : 0 ≤ mass := integral_nonneg fun t =>
    integral_nonneg fun x => Real.rpow_nonneg (abs_nonneg _) _
  have hm : mass ≤ M * ‖h‖ ^ (p * β) := hmoment h hh
  have hh8 : ‖h‖ ≤ (1 : ℝ) / 8 := hh.trans (by norm_num)
  have hh16 : ‖h‖ ≤ (1 : ℝ) / 16 := hh.trans (by norm_num)
  obtain ⟨hmem, hbound⟩ := hsecond hK hu htrans htail hlocal h hh8 h hh16
  have hfun : (fun z : SpaceTime d =>
      (u (z.1, (z.2 + h) + h) - u (z.1, z.2 + h)) -
        (u (z.1, z.2 + h) - u z)) =
      (fun z : SpaceTime d =>
        u (z.1, z.2 + (2 : ℝ) • h) - 2 * u (z.1, z.2 + h) + u z) := by
    funext z
    rw [two_smul]
    simp only [add_assoc]
    ring
  change MemLp _ _ _ at hmem
  change (eLpNorm _ _ _) ^ (p + 1) ≤ ENNReal.ofReal
    (C₂ * ‖h‖ ^ (2 * s) * (1 + S) * mass) at hbound
  rw [hfun] at hmem hbound
  rw [show (-(1 / 2 : ℝ)) = (-1 / 2 : ℝ) by norm_num] at hmem hbound
  refine ⟨hmem, hbound.trans ?_, ?_⟩
  · apply ENNReal.ofReal_le_ofReal
    calc
      C₂ * ‖h‖ ^ (2 * s) * (1 + S) * mass ≤
          C * ‖h‖ ^ (2 * s) * (1 + S) * mass := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hC₂le (Real.rpow_nonneg (norm_nonneg _) _))
            (by positivity)) hmass
      _ ≤ C * ‖h‖ ^ (2 * s) * (1 + S) * (M * ‖h‖ ^ (p * β)) :=
        mul_le_mul_of_nonneg_left hm (by positivity)
      _ = C * (1 + S) * M * ‖h‖ ^ (2 * s + p * β) := by
        rw [Real.rpow_add' (norm_nonneg h) (by positivity : 2 * s + p * β ≠ 0)]
        ring
  · have ht := hterminal hK hu htrans htail hlocal h hh8 p hp
    filter_upwards [ht] with t ht
    refine ⟨ht.1, ht.2.trans ?_⟩
    apply ENNReal.ofReal_le_ofReal
    change Cₜ * (p + 1) * (1 + S) * mass ≤
      C * (1 + S) * M * ‖h‖ ^ (p * β)
    calc
      _ ≤ C * (1 + S) * mass :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hCₜle (by positivity)) hmass
      _ ≤ C * (1 + S) * (M * ‖h‖ ^ (p * β)) :=
        mul_le_mul_of_nonneg_left hm (by positivity)
      _ = _ := by ring

end MathLeanDirichletHeatKernelBounds.Internal.Interior
