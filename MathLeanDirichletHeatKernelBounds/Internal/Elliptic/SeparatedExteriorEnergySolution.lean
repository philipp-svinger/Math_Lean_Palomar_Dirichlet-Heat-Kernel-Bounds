/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.ZeroExteriorSpace
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.EnergyForm
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.SeparatedExteriorHarmonicInteriorLowerBound
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.SmoothExteriorHarmonic
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.SmoothSeparatedExteriorData
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! The energy exterior problem for the fixed radial datum, on a supplied
auxiliary domain contained in the double ball. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open MeasureTheory Metric Set
open scoped ENNReal

/-- For every supplied open auxiliary domain inside `B₂`, the fixed radial
exterior datum gives a unique AE finite-energy harmonic profile. It vanishes
pointwise on `B₃ \ D` and has a quantitative lower bound on interior balls. -/
theorem separated_exterior_energy_solution_exists
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hlower : 0 < lower) (hupper : lower ≤ upper) :
    ∃ (g : Space d → ℝ) (c : ℝ), 0 < c ∧ ContDiff ℝ (↑(⊤ : ℕ∞)) g ∧
      HasCompactSupport g ∧ tsupport g ⊆ {x | 4 < ‖x‖ ∧ ‖x‖ < 5} ∧
      (∀ x y, ‖x‖ = ‖y‖ → g x = g y) ∧ (∀ x, 0 ≤ g x ∧ g x ≤ 1) ∧ g ≠ 0 ∧
      ∀ (K₀ : Space d → Space d → ℝ≥0∞),
        IsEllipticKernel s lower upper (fun _ : ℝ => K₀) →
        (∀ x y a : Space d, K₀ (x + a) (y + a) = K₀ x y) →
      ∀ (D : Set (Space d)), IsOpen D → D ⊆ ball (0 : Space d) 2 →
      ∃ u : Space d → ℝ, MemHs s u ∧ ContinuousOn u D ∧
        (∀ x ∉ D, u x = g x) ∧ (∀ x ∈ ball (0 : Space d) 3 \ D, u x = 0) ∧
        (∀ x, 0 ≤ u x ∧ u x ≤ 1) ∧
        (∃ q : HsZero d s D, u =ᵐ[volume] (fun x => g x + Hs.toL2 s (q : Hs d s) x)) ∧
        (∀ p : HsZero d s D, energyForm (fun _ : ℝ => K₀) 0 u (Hs.toL2 s (p : Hs d s)) = 0) ∧
        (∀ v : Space d → ℝ, MemHs s v → v =ᵐ[volume.restrict Dᶜ] g →
          (∀ p : HsZero d s D, energyForm (fun _ : ℝ => K₀) 0 v (Hs.toL2 s (p : Hs d s)) = 0) →
          v =ᵐ[volume] u) ∧
        ∀ x ∈ D, ∀ R : ℝ, 0 < R → R ≤ 1 → ball x (16 * R / 7) ⊆ D → c * R ^ (2 * s) ≤ u x := by
  obtain ⟨q, g, hq, hg, hgCompact, hgSupport, hgRadial, hgRange, hgPlateau, hgNonzero⟩ :=
    exists_smooth_separated_exterior_data hd
  obtain ⟨c, hc, hLower⟩ := separated_exterior_harmonic_interior_lower_bound_exists hd hs hs₁
    hlower hupper
  refine ⟨g, c, hc, hg, hgCompact, hgSupport, hgRadial, hgRange, hgNonzero, ?_⟩
  intro K₀ hK htrans D hD hsub
  obtain ⟨u, hu, huCont, huExt, huRange, huAffine, huForm, huUnique⟩ :=
    smooth_compact_exterior_harmonic_exists_unique_ae hd hs hs₁ hlower hupper K₀ hK htrans D hD
      (isBounded_ball.subset hsub) g hg hgCompact hgRange
  refine ⟨u, hu, huCont, huExt, ?_, huRange, huAffine, huForm, huUnique, ?_⟩
  · intro x hx
    rw [huExt x hx.2]
    by_contra hne
    have hLarge := (hgSupport (subset_tsupport g hne)).1
    have hSmall : ‖x‖ < 3 := by simpa only [mem_ball, dist_zero_right] using hx.1
    linarith only [hLarge, hSmall]
  · have hExtPlateau (y : Space d) (hy : y ∈ ball q (1 / 4)) : u y = 1 := by
      have hNot : y ∉ D := by
        intro hyD
        have hSmall : ‖y‖ < 2 := by simpa only [mem_ball, dist_zero_right] using hsub hyD
        have hNear : dist y q < 1 / 4 := mem_ball.mp hy
        have h := dist_triangle q y (0 : Space d)
        rw [dist_zero_right, dist_zero_right, hq, dist_comm q y] at h
        linarith only [h, hSmall, hNear]
      exact (huExt y hNot).trans (hgPlateau y (ball_subset_closedBall hy))
    intro x hx R hR hR₁ hBall
    exact hLower K₀ hK D u hu huCont (fun y => (huRange y).1) huForm q hq hExtPlateau x (hsub hx)
      R hR hR₁ hBall

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic
