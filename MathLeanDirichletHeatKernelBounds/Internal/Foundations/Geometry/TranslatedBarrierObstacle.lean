/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.IntersectionDensity
import Mathlib.Topology.Algebra.Group.ContinuousDiv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Translate a closed complementary cap away from the physical boundary. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open Filter MeasureTheory Metric Set
open scoped InnerProductSpace Topology

/-- Exterior density is unchanged by translation of its entire domain. -/
theorem exteriorMeasureDensity_translate_preimage
    {d : ℕ} {D : Set (Space d)} {c r₀ : ℝ}
    (hD : MeasurableSet D) (hDensity : ExteriorMeasureDensity D c r₀) (a : Space d) :
    ExteriorMeasureDensity ((Homeomorph.addLeft a) ⁻¹' D) c r₀ := by
  let S := Homeomorph.addLeft a
  refine ⟨hDensity.1, hDensity.2.1, ?_⟩
  intro w hw r hr hr₀
  have hw' : S w ∈ frontier D := by
    change w ∈ frontier (S ⁻¹' D) at hw
    rw [← S.preimage_frontier] at hw
    exact hw
  have hball : S ⁻¹' ball (S w) r = ball w r := by
    ext y
    simp only [mem_preimage, mem_ball]
    change dist (a + y) (a + w) < r ↔ dist y w < r
    rw [dist_add_left]
  have hSet : S ⁻¹' (Dᶜ ∩ ball (S w) r) = (S ⁻¹' D)ᶜ ∩ ball w r := by
    rw [preimage_inter, preimage_compl, hball]
  have hMeasure : MeasurePreserving S (volume : Measure (Space d)) volume :=
    measurePreserving_add_left volume a
  have hEq : (volume : Measure (Space d)) ((S ⁻¹' D)ᶜ ∩ ball w r) =
      (volume : Measure (Space d)) (Dᶜ ∩ ball (S w) r) := by
    rw [← hSet]
    exact hMeasure.measure_preimage (hD.compl.inter measurableSet_ball).nullMeasurableSet
  rw [hEq]
  exact hDensity.2.2 (S w) hw' r hr hr₀

/-- The open ball with one translated closed obstacle removed has a
single all-scale exterior density constant for all translations. -/
theorem exteriorMeasureDensityAllScales_ball_sdiff_translate
    {d : ℕ} (hd : 0 < d) (F : Set (Space d)) (hF : IsClosed F) {c r₀ R : ℝ}
    (hR : 0 < R) (hDensity : ExteriorMeasureDensity Fᶜ c r₀) :
    ∀ a : Space d,
      ExteriorMeasureDensityAllScales (ball 0 R \ (Homeomorph.addLeft a) ⁻¹' F)
        (min (min c (1 / 4) * min r₀ R / (4 * R)) (1 / 8)) := by
  let c₀ : ℝ := min c (1 / 4)
  have hc₀ : 0 < c₀ := lt_min hDensity.1 (by norm_num)
  have hδ := hDensity.2.1
  intro a
  let P := (Homeomorph.addLeft a) ⁻¹' Fᶜ
  have hTranslate := exteriorMeasureDensity_translate_preimage hF.measurableSet.compl hDensity a
  have hLocal : ExteriorMeasureDensity (P ∩ ball 0 R) c₀ r₀ :=
    intersection_exteriorMeasureDensity hd 0 R hR c₀ r₀ hc₀ (min_le_right _ _) hδ (by
      intro w hw r hr hr₀
      exact (measure_mono (ball_subset_ball
        (mul_le_mul_of_nonneg_right (min_le_left c (1 / 4)) hr.le))).trans
        (hTranslate.2.2 w hw.1 r hr hr₀))
  have hAll := ExteriorMeasureDensity.allScales_of_subset_ball hd 0 R hR inter_subset_right hLocal
  simpa only [sdiff_eq, ← preimage_compl, inter_comm (ball (0 : Space d) R), ← show
    (Homeomorph.addLeft a) ⁻¹' Fᶜ = P from rfl] using hAll

/-- Translating the closed exterior cap in the outward direction gives a
strict buffer around the original comparison domain. The shell stays
at uniformly positive distance, and on the smaller cap the new distance
is at most the original depth plus the translation amount. -/
theorem translated_closed_obstacle_barrier_geometry
    {d : ℕ} (H : Set (Space d)) (hH : IsOpen H) (h₀ : (0 : Space d) ∈ frontier H)
    (ν : Space d) (hν : ‖ν‖ = 1)
    (g : Space d → ℝ) (hLip : LipschitzOnWith (1 / 2) g (ball 0 1))
    (hGraph : ∀ x ∈ ball (0 : Space d) 1, x ∈ H ↔ g x < inner ℝ x ν)
    (F : Set (Space d)) (hF : IsClosed F) (hSmall : F ⊆ closedBall 0 (31 / 128))
    (hBelow : ∀ x ∈ F, inner ℝ x ν ≤ g x)
    (hNear : Hᶜ ∩ ball (0 : Space d) (1 / 8) ⊆ F)
    (t : ℝ) (ht : 0 < t) (htSmall : t ≤ 1 / 512) :
    let Z := (Homeomorph.addLeft (t • ν)) ⁻¹' F
    let Ω := ball (0 : Space d) 2 \ Z
    IsOpen Ω ∧ Bornology.IsBounded Ω ∧ Ωᶜ.Nonempty ∧
      closure (H ∩ ball (0 : Space d) (1 / 4)) ⊆ Ω ∧
      (∀ x ∈ ball (0 : Space d) (3 / 4), x ∉ ball (0 : Space d) (1 / 4) →
        (1 / 256 : ℝ) ≤ boundaryDistance Ω x) ∧
      ∀ x ∈ H ∩ ball (0 : Space d) (1 / 16),
        boundaryDistance Ω x ≤ boundaryDistance H x + t := by
  intro Z Ω
  have hZ : IsClosed Z := hF.preimage (Homeomorph.addLeft (t • ν)).continuous
  have hΩ : IsOpen Ω := isOpen_ball.sdiff hZ
  have hBound : Bornology.IsBounded Ω := isBounded_ball.subset sdiff_subset
  have htν : ‖t • ν‖ = t := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht, hν, mul_one]
  have hFar : (3 : ℝ) • ν ∈ Ωᶜ := by
    intro h
    have hNorm : ‖(3 : ℝ) • ν‖ = 3 := by simp [norm_smul, hν]
    exact (by norm_num : ¬ (3 : ℝ) < 2) (hNorm ▸ mem_ball_zero_iff.mp h.1)
  have hZnorm (x : Space d) (hx : x ∈ Z) : ‖x‖ ≤ 31 / 128 + t := by
    have hY : t • ν + x ∈ F := hx
    have hYnorm := mem_closedBall_zero_iff.mp (hSmall hY)
    have h := norm_sub_le (t • ν + x) (t • ν)
    rw [add_sub_cancel_left, htν] at h
    exact h.trans (add_le_add hYnorm le_rfl)
  have hClosedH (x : Space d) (hx : x ∈ closure H) (hxB : x ∈ ball 0 1) :
      g x ≤ inner ℝ x ν := by
    have : (𝓝[H] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hx
    have hG := hLip.continuousOn.continuousAt (isOpen_ball.mem_nhds hxB)
    have hInner : Continuous (fun x : Space d => inner ℝ x ν) := continuous_id.inner
      continuous_const
    have hGlim : Tendsto g (𝓝[H] x) (𝓝 (g x)) := hG.continuousWithinAt
    have hHlim : Tendsto (fun y => inner ℝ y ν) (𝓝[H] x) (𝓝 (inner ℝ x ν)) :=
      hInner.continuousWithinAt
    apply le_of_tendsto_of_tendsto hGlim hHlim
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds hxB)] with y hy hyB
    exact ((hGraph y hyB).mp hy).le
  have hBuffer : closure (H ∩ ball (0 : Space d) (1 / 4)) ⊆ Ω := by
    intro x hx
    have hxCl : x ∈ closure H := closure_mono inter_subset_left hx
    have hxSmall : ‖x‖ ≤ 1 / 4 := mem_closedBall_zero_iff.mp
      (closure_ball_subset_closedBall (closure_mono inter_subset_right hx))
    have hxOne : x ∈ ball (0 : Space d) 1 := mem_ball_zero_iff.mpr (hxSmall.trans_lt (by norm_num))
    refine ⟨mem_ball_zero_iff.mpr (hxSmall.trans_lt (by norm_num)), ?_⟩
    intro hxZ
    let y := t • ν + x
    have hy : y ∈ F := hxZ
    have hyNorm := mem_closedBall_zero_iff.mp (hSmall hy)
    have hyOne : y ∈ ball (0 : Space d) 1 := mem_ball_zero_iff.mpr (hyNorm.trans_lt (by norm_num))
    have hDist : dist y x = t := by
      dsimp only [y]
      rw [dist_eq_norm, add_sub_cancel_right, htν]
    have hDiff := hLip.dist_le_mul y hyOne x hxOne
    rw [Real.dist_eq, hDist] at hDiff
    have hLip' : g y - g x ≤ t / 2 := (le_abs_self _).trans
      (hDiff.trans_eq (by norm_num; ring))
    have hHeight : inner ℝ y ν = t + inner ℝ x ν := by
      dsimp only [y]
      rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hν]
      ring
    have h := hBelow y hy
    rw [hHeight] at h
    linarith only [h, hLip', hClosedH x hxCl hxOne, ht]
  refine ⟨hΩ, hBound, ⟨_, hFar⟩, hBuffer, ?_, ?_⟩
  · intro x hx hxSmall
    have hxn : ‖x‖ < 3 / 4 := mem_ball_zero_iff.mp hx
    have hxs : 1 / 4 ≤ ‖x‖ := le_of_not_gt fun h => hxSmall (mem_ball_zero_iff.mpr h)
    apply (le_infDist ⟨_, hFar⟩).mpr
    intro y hy
    by_cases hyZ : y ∈ Z
    · have hYn := hZnorm y hyZ
      have h := norm_sub_norm_le x y
      rw [dist_eq_norm]
      linarith only [hxs, h, hYn, htSmall]
    · have hyN : 2 ≤ ‖y‖ := le_of_not_gt fun h => hy ⟨mem_ball_zero_iff.mpr h, hyZ⟩
      have h := norm_sub_norm_le y x
      rw [norm_sub_rev y x] at h
      rw [dist_eq_norm]
      linarith only [hyN, hxn, h]
  · intro x hx
    have hOut0 : (0 : Space d) ∈ Hᶜ := by rw [hH.frontier_eq] at h₀; exact h₀.2
    obtain ⟨z, hz, hDist⟩ := exists_nearest_compl_frontier hH hx.1 ⟨0, hOut0⟩
    have hxNorm := mem_ball_zero_iff.mp hx.2
    have hxD : boundaryDistance H x ≤ ‖x‖ := by
      simpa only [boundaryDistance, dist_zero_right] using infDist_le_dist_of_mem hOut0
    have hzNorm : ‖z‖ < 1 / 8 := by
      have h := dist_triangle z x (0 : Space d)
      rw [dist_zero_right, dist_zero_right, dist_comm z x, ← hDist] at h
      linarith only [h, hxNorm, hxD]
    let y := z - t • ν
    have hy : y ∈ Z := by
      change t • ν + (z - t • ν) ∈ F
      rw [add_comm, sub_add_cancel]
      exact hNear ⟨hz.2, mem_ball_zero_iff.mpr hzNorm⟩
    have hzy : dist z y = t := by
      dsimp only [y]
      rw [dist_eq_norm, sub_sub_cancel, htν]
    calc
      boundaryDistance Ω x ≤ dist x y := infDist_le_dist_of_mem (fun h => h.2 hy)
      _ ≤ dist x z + dist z y := dist_triangle _ _ _
      _ = _ := by rw [← hDist, hzy]

end MathLeanDirichletHeatKernelBounds.Internal
