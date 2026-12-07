/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.DistanceIntegrals

/-! Reusable mathematical consequences and concrete adapters. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.DistanceIntegrals

open Set Metric MeasureTheory
open scoped NNReal

/-- Apply the interior local distance estimate to the three exponents appearing
in the Morrey and moving-barrier arguments. The strict condition on the added
exponent is exactly what puts the sum below the excluded endpoint one. -/
theorem moving_barrier_interior_exponents
    {d : ℕ} (hd : 0 < d) (Ω : Set (Space d)) (hopen : IsOpen Ω)
    (x : Space d) (R ε s εtilde : ℝ) (hR : 0 < R)
    (hε : ε ∈ Ioo 0 1) (hs : s ∈ Ioo 0 1)
    (hεtilde : εtilde ∈ Ioo 0 (1 - s))
    (hcenter : 2 * R ≤ boundaryDistance Ω x) :
    ∀ η ∈ ({ε, s, s + εtilde} : Set ℝ),
      η < 1 ∧
      IntegrableOn (fun y => boundaryDistance Ω y ^ (-η)) (Ω ∩ ball x R) volume ∧
      ∫ y in Ω ∩ ball x R, boundaryDistance Ω y ^ (-η) ∂volume ≤
        ((2 : ℝ) ^ η * (volume : Measure (Space d)).real (ball (0 : Space d) 1)) *
          R ^ d * (max R (boundaryDistance Ω x)) ^ (-η) := by
  intro η hη
  have hηpos : 0 < η := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hη
    rcases hη with rfl | rfl | rfl
    · exact hε.1
    · exact hs.1
    · linarith [hs.1, hεtilde.1]
  have hηlt : η < 1 := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hη
    rcases hη with rfl | rfl | rfl
    · exact hε.2
    · exact hs.2
    · linarith [hεtilde.2]
  exact ⟨hηlt,
    integral_boundaryDistance_neg_rpow_interior_max hd Ω hopen x R η hR hηpos hcenter⟩

/-- The distance integral in the proof of `Lem:MorreyEstimateTranslInvariant`:
the actual loss satisfies `0 < ε < s < 1`, and the maximum-distance estimate
implies the radius-only bound needed there. -/
theorem morrey_distance_integral
    {d : ℕ} (hd : 0 < d) {Ω : Set (Space d)} {α : ℝ}
    (hΩ : IsC1AlphaDomain α Ω) (hα : α ∈ Ioo 0 1) (hne : Ωᶜ.Nonempty)
    (p : Space d) (L s ε : ℝ) (hs : s ∈ Ioo 0 1) (hε : ε ∈ Ioo 0 s) :
    ∃ δ > 0, ∃ C > 0, ∀ x ∈ ball p L, ∀ R : ℝ, 0 < R → R ≤ δ →
      IntegrableOn (fun q => boundaryDistance Ω q ^ (-ε)) (Ω ∩ ball x R) volume ∧
      ∫ q in Ω ∩ ball x R, boundaryDistance Ω q ^ (-ε) ∂volume ≤
        C * R ^ d * R ^ (-ε) := by
  obtain ⟨δ, hδ, C, hC, hbound⟩ := integral_boundaryDistance_neg_rpow
    hd hΩ hα hne p L ε ⟨hε.1, hε.2.trans hs.2⟩
  refine ⟨δ, hδ, C, hC, ?_⟩
  intro x hx R hR hRδ
  obtain ⟨hi, hb⟩ := hbound x hx R hR hRδ
  refine ⟨hi, hb.trans ?_⟩
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos hR (le_max_left _ _) (neg_nonpos.mpr hε.1.le))
    (by positivity)

/-- The three distance powers in the moving-barrier error share a radius and
constant chosen before the center and scale. `εtilde < 1 - s` is used to prove
`s + εtilde < 1` before invoking the distance-integral theorem; exponent one
is therefore unavailable. -/
theorem moving_barrier_distance_integrals
    {d : ℕ} (hd : 0 < d) {Ω : Set (Space d)} {α : ℝ}
    (hΩ : IsC1AlphaDomain α Ω) (hα : α ∈ Ioo 0 1) (hne : Ωᶜ.Nonempty)
    (p : Space d) (L s εtilde : ℝ) (hs : s ∈ Ioo 0 1)
    (hεtilde : εtilde ∈ Ioo 0 (1 - s)) :
    ∃ δ > 0, ∃ C > 0, ∀ x ∈ ball p L, ∀ R : ℝ, 0 < R → R ≤ δ →
      ∀ η ∈ ({s, εtilde, s + εtilde} : Set ℝ), η < 1 ∧
      IntegrableOn (fun q => boundaryDistance Ω q ^ (-η)) (Ω ∩ ball x R) volume ∧
      ∫ q in Ω ∩ ball x R, boundaryDistance Ω q ^ (-η) ∂volume ≤
        C * R ^ d * (max R (boundaryDistance Ω x)) ^ (-η) := by
  have ht : εtilde ∈ Ioo 0 1 := ⟨hεtilde.1, by linarith [hs.1, hεtilde.2]⟩
  have hsum : s + εtilde ∈ Ioo 0 1 :=
    ⟨add_pos hs.1 hεtilde.1, by linarith [hεtilde.2]⟩
  obtain ⟨δs, hδs, Cs, hCs, hBs⟩ := integral_boundaryDistance_neg_rpow hd hΩ hα hne p L s hs
  obtain ⟨δt, hδt, Ct, hCt, hBt⟩ := integral_boundaryDistance_neg_rpow hd hΩ hα hne p L εtilde ht
  obtain ⟨δu, hδu, Cu, hCu, hBu⟩ := integral_boundaryDistance_neg_rpow hd hΩ hα hne p L (s +
    εtilde) hsum
  refine ⟨min δs (min δt δu), lt_min hδs (lt_min hδt hδu),
    Cs + Ct + Cu, by positivity, ?_⟩
  intro x hx R hR hRδ η hη
  have hRs : R ≤ δs := hRδ.trans (min_le_left _ _)
  have hRt : R ≤ δt := (hRδ.trans (min_le_right _ _)).trans (min_le_left _ _)
  have hRu : R ≤ δu := (hRδ.trans (min_le_right _ _)).trans (min_le_right _ _)
  have hweaken (η D : ℝ) (hD : D ≤ Cs + Ct + Cu)
      (hi : IntegrableOn (fun q => boundaryDistance Ω q ^ (-η)) (Ω ∩ ball x R) volume)
      (hb : ∫ q in Ω ∩ ball x R, boundaryDistance Ω q ^ (-η) ∂volume ≤
        D * R ^ d * (max R (boundaryDistance Ω x)) ^ (-η)) :
      IntegrableOn (fun q => boundaryDistance Ω q ^ (-η)) (Ω ∩ ball x R) volume ∧
      ∫ q in Ω ∩ ball x R, boundaryDistance Ω q ^ (-η) ∂volume ≤
        (Cs + Ct + Cu) * R ^ d * (max R (boundaryDistance Ω x)) ^ (-η) := by
    refine ⟨hi, hb.trans ?_⟩
    gcongr
  simp only [mem_insert_iff, mem_singleton_iff] at hη
  rcases hη with rfl | rfl | rfl
  · obtain ⟨hi, hb⟩ := hBs x hx R hR hRs
    exact ⟨hs.2, hweaken _ Cs (by linarith) hi hb⟩
  · obtain ⟨hi, hb⟩ := hBt x hx R hR hRt
    exact ⟨ht.2, hweaken _ Ct (by linarith) hi hb⟩
  · obtain ⟨hi, hb⟩ := hBu x hx R hR hRu
    exact ⟨hsum.2, hweaken (s + εtilde) Cu (by linarith) hi hb⟩

end MathLeanDirichletHeatKernelBounds.Internal.DistanceIntegrals
