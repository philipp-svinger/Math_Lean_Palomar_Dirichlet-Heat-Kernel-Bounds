/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Interior.HarnackChildLocalEstimate
import MathLeanDirichletHeatKernelBounds.Internal.Interior.HarnackLocalRadiusGeometry
import MathLeanDirichletHeatKernelBounds.Internal.Interior.HarnackRadiusYoung
import MathLeanDirichletHeatKernelBounds.Internal.Interior.FiniteCoverSupremum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Actual past-supremum radius recurrence for the original natural unforced
symmetric quadratic weak class. This assembles the genuine given-center
estimate, a finite quarter-cylinder cover, and scalar Young absorption.

The exponent precedes the absorption parameter; its constant precedes the
kernel, solution, original extended tail exponent, and both radii.
Reference: Kassmann2024-v2-main.tex:1177--1191, Step 3. Scalar iteration and
full Harnack assembly are subsequent obligations.
-/

@[expose] public section
noncomputable section
namespace MathLeanDirichletHeatKernelBounds.Internal.Interior
open MeasureTheory Set Metric Filter
open MathLeanDirichletHeatKernelBounds.Internal
open MathLeanDirichletHeatKernelBounds.Internal.Variational
open scoped ENNReal NNReal

/-- The actual original solution satisfies a quantitative radius recurrence.
All response data, extended finiteness, and real tail integrability are
conclusions. There is no supplied local height, child bound, or cover premise.
The extended covered norm bound is retained alongside its real conversion. -/
theorem publicWeak_harnack_radius_recurrence_exists
    {d : ℕ} (hd : 0 < d) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hds : 2 * s < (d : ℝ))
    (lambda Lambda : ℝ) (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda) :
    ∃ kappa : ℝ, 0 < kappa ∧
      ∀ eta : ℝ, 0 < eta →
        ∃ Ceta : ℝ, 0 < Ceta ∧
          ∀ K : Kernel d, IsEllipticKernel s lambda Lambda K →
          ∀ u : SpaceTime d → ℝ,
            IsWeakSolution s K (Ioo (-1) 1) (ball (0 : Space d) (16 / 7)) u 0 →
            (∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict
              (Ioo (-1) 1 ×ˢ (univ : Set (Space d))), 0 ≤ u z) →
            ∀ pTail : ℝ≥0∞, 2 ≤ pTail →
              tailTimeNorm pTail (Ioo (-1) 1) s (8 / 7) (0 : Space d) u < ⊤ →
              let Qpast : Set (SpaceTime d) :=
                Ioo (-(19 / 20 : ℝ)) (-(1 / 20 : ℝ)) ×ˢ
                  ball (0 : Space d) (9 / 20)
              let J : Set ℝ := Ioo (-(11 / 16 : ℝ)) (-(5 / 16 : ℝ))
              let L : ℝ := ∫ z in Qpast, u z
              let T : ℝ := ∫ t in J, (tail s (1 / 8) (0 : Space d) u t).toReal
              let S : ℝ → Set (SpaceTime d) := fun rho =>
                Ioo (-(1 / 2 : ℝ) - rho / 16) (-(1 / 2 : ℝ) + rho / 16) ×ˢ
                  ball (0 : Space d) (rho / 4)
              let F : ℝ → ℝ := fun rho => (eLpNorm u ∞ (volume.restrict (S rho))).toReal
              Integrable u (volume.restrict Qpast) ∧ 0 ≤ L ∧
              (∀ᵐ t ∂(volume : Measure ℝ).restrict J,
                tail s (1 / 8) (0 : Space d) u t < ⊤) ∧
              MemLp (fun t => (tail s (1 / 8) (0 : Space d) u t).toReal)
                2 (volume.restrict J) ∧
              Integrable (fun t => (tail s (1 / 8) (0 : Space d) u t).toReal)
                (volume.restrict J) ∧ 0 ≤ T ∧
              (∀ rho : ℝ, 1 / 2 ≤ rho → rho ≤ 1 →
                eLpNorm u ∞ (volume.restrict (S rho)) < ⊤) ∧
              ∀ rho sigma : ℝ, 1 / 2 ≤ rho → rho < sigma → sigma ≤ 1 →
                eLpNorm u ∞ (volume.restrict (S rho)) ≤ ENNReal.ofReal
                  (eta * F sigma + Ceta * (sigma - rho) ^ (-kappa) * (L + T)) ∧
                F rho ≤ eta * F sigma +
                  Ceta * (sigma - rho) ^ (-kappa) * (L + T) := by
  obtain ⟨c, beta, hc, hbeta, _hbetaTime, hgeometry⟩ :=
    harnack_local_radius_cover_exists (d := d) s hs0
  obtain ⟨Cchild, hCchild, hchildFactory⟩ :=
    publicWeak_harnack_child_local_estimate_exists hd hs0 hs1 hds
      lambda Lambda hlambda hLambda
  have hq : 0 < (d : ℝ) + 2 * s := by positivity
  obtain ⟨kappa, _hkappaEq, hkappa, hyoungFactory⟩ :=
    harnack_radius_young_exists hq hc hbeta hCchild
  refine ⟨kappa, hkappa, ?_⟩
  intro eta heta
  obtain ⟨Ceta, hCeta, hyoung⟩ := hyoungFactory eta heta
  refine ⟨Ceta, hCeta, ?_⟩
  intro K hK u hu hn pTail hpTail htail
  dsimp only
  let Qpast : Set (SpaceTime d) :=
    Ioo (-(19 / 20 : ℝ)) (-(1 / 20 : ℝ)) ×ˢ ball (0 : Space d) (9 / 20)
  let J : Set ℝ := Ioo (-(11 / 16 : ℝ)) (-(5 / 16 : ℝ))
  let L : ℝ := ∫ z in Qpast, u z
  let T : ℝ := ∫ t in J, (tail s (1 / 8) (0 : Space d) u t).toReal
  let S : ℝ → Set (SpaceTime d) := fun rho =>
    Ioo (-(1 / 2 : ℝ) - rho / 16) (-(1 / 2 : ℝ) + rho / 16) ×ˢ
      ball (0 : Space d) (rho / 4)
  let F : ℝ → ℝ := fun rho => (eLpNorm u ∞ (volume.restrict (S rho))).toReal
  -- Invoke the original PDE producer once, retaining its joint conclusions.
  obtain ⟨hLint, hL, hTailAE, hTailMem, hTint, hT, hchildren⟩ :=
    hchildFactory K hK u hu hn pTail hpTail htail
  have hfinite (rho : ℝ) (hrho : 1 / 2 ≤ rho) (hrho1 : rho ≤ 1) :
      eLpNorm u ∞ (volume.restrict (S rho)) < ⊤ :=
    (hchildren rho hrho hrho1).1
  refine ⟨hLint, hL, hTailAE, hTailMem, hTint, hT, hfinite, ?_⟩
  intro rho sigma hrho hrs hsigma
  have hsigma0 : 1 / 2 ≤ sigma := hrho.trans hrs.le
  have hrho1 : rho ≤ 1 := hrs.le.trans hsigma
  let R : ℝ := c * (sigma - rho) ^ beta
  obtain ⟨hR, _hRspace, _hRtime, C, hcenter, htime, hspace, hcoverClosed⟩ :=
    hgeometry rho sigma hrho hrs hsigma
  let P : (ℝ × Space d) → Set (SpaceTime d) := fun a =>
    centeredCylinder s (univ : Set (Space d)) a.1 a.2 (R / 4)
  let B : ℝ := eta * F sigma + Ceta * (sigma - rho) ^ (-kappa) * (L + T)
  have hF : 0 ≤ F sigma := ENNReal.toReal_nonneg
  have hB : 0 ≤ B := by
    exact add_nonneg (mul_nonneg heta.le hF)
      (mul_nonneg (mul_nonneg hCeta.le (Real.rpow_nonneg (sub_pos.mpr hrs).le _))
        (add_nonneg hL hT))
  have hP : ∀ a ∈ C, MeasurableSet (P a) := by
    intro a _ha
    change MeasurableSet (backwardInterval s a.1 (R / 4) ×ˢ
      (univ ∩ ball a.2 (R / 4)))
    exact measurableSet_Ioo.prod (MeasurableSet.univ.inter measurableSet_ball)
  have hS : MeasurableSet (S rho) := measurableSet_Ioo.prod measurableSet_ball
  have hcover : S rho ⊆ ⋃ a ∈ C, P a :=
    (Set.prod_mono Ioo_subset_Icc_self ball_subset_closedBall).trans hcoverClosed
  have hSrhoPast : S rho ⊆ Qpast :=
    (harnack_local_outer_box_buffers (d := d) hrho1).1
  have hum : AEStronglyMeasurable u (volume.restrict (S rho)) :=
    hLint.aestronglyMeasurable.mono_measure (Measure.restrict_mono hSrhoPast le_rfl)
  have hbudget : Cchild *
      (R ^ (-((d : ℝ) + 2 * s) / 2) * Real.sqrt (F sigma * L) +
        R ^ (-((d : ℝ) + 2 * s)) * L +
        ((sigma - rho) / sigma) ^ (-((d : ℝ) + 2 * s)) * T) ≤ B :=
    hyoung rho sigma (F sigma) L T hrho hrs hsigma hF hL hT
  have hlocal : ∀ a ∈ C,
      eLpNorm u ∞ (volume.restrict (P a)) ≤ ENNReal.ofReal B := by
    intro a ha
    obtain ⟨_hAint, _hChildAE, _hChildMem, _hTcInt, _hA, _hTc,
        _hAFL, _hTailBound, hnorm, _hInnerFinite⟩ :=
      (hchildren sigma hsigma0 hsigma).2 rho hrho hrs a.1 a.2 R hR
        (hcenter a ha) (htime a ha) (hspace a ha)
    have hnormRaw := hnorm.trans (ENNReal.ofReal_le_ofReal hbudget)
    simpa only [P, centeredCylinder, Set.univ_inter] using hnormRaw
  have hnorm : eLpNorm u ∞ (volume.restrict (S rho)) ≤ ENNReal.ofReal B :=
    eLpNorm_top_le_of_finite_cover volume C P (S rho) hP hS hcover u hum B hB hlocal
  -- Actual extended finiteness precedes every real-norm conversion here.
  have _hActualFinite : eLpNorm u ∞ (volume.restrict (S rho)) < ⊤ :=
    hnorm.trans_lt ENNReal.ofReal_lt_top
  have hreal : F rho ≤ B := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hnorm
    simpa only [ENNReal.toReal_ofReal hB] using h
  exact ⟨hnorm, hreal⟩

end MathLeanDirichletHeatKernelBounds.Internal.Interior
