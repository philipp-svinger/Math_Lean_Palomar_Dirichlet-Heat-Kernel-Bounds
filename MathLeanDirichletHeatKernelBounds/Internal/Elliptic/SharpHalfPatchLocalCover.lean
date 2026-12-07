/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.SharpBoundaryPhysicalCap
public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.SharpInteriorPhysicalCap
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.AffineAuxiliaryCap
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.CompactHolderGluing

/-! Physical neighborhoods of a sharp closed inner patch. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Metric Set
open scoped ENNReal

private theorem backward_window_at_inner_patch_point
    {d : ℕ} {s R a η : ℝ} (hR : 0 < R) (ha : 0 < a)
    (hTime : R ^ (2 * s) ≤ 1 - η ^ (2 * s))
    (Ω : Set (Space d)) (z : SpaceTime d)
    (hz : z.1 ∈ Icc (-(η ^ (2 * s))) 0) :
    ∃ t₀ : ℝ, ∃ W : Set (SpaceTime d), IsOpen W ∧ z ∈ W ∧
      backwardInterval s t₀ R ⊆ Ioo (-1 : ℝ) 0 ∧
      cylinder s Ω η ∩ W ⊆ centeredCylinder s Ω t₀ z.2 (R * a) := by
  let b := (R * a) ^ (2 * s)
  have hb : 0 < b := Real.rpow_pos_of_pos (mul_pos hR ha) _
  let t₀ := min 0 (z.1 + b / 2)
  let T := if t₀ = 0 then (1 : ℝ) else t₀
  have hzt : z.1 ≤ t₀ := le_min hz.2 (by linarith only [hb])
  have ht₀ : t₀ ≤ 0 := min_le_left _ _
  have hPast : t₀ - b < z.1 := by
    have h := min_le_right (0 : ℝ) (z.1 + b / 2)
    linarith only [h, hb]
  have hFut : z.1 < T := by
    by_cases h : t₀ = 0
    · rw [show T = 1 by simp only [T, h, ite_true]]
      exact hz.2.trans_lt zero_lt_one
    · have ht : t₀ < 0 := lt_of_le_of_ne ht₀ h
      have hst : z.1 + b / 2 < 0 := by
        by_contra! hc
        exact h (min_eq_left hc)
      rw [show T = t₀ by simp only [T, h, ite_false],
        show t₀ = z.1 + b / 2 from min_eq_right hst.le]
      linarith only [hb]
  let W := Ioo (t₀ - b) T ×ˢ ball z.2 (R * a)
  refine ⟨t₀, W, isOpen_Ioo.prod isOpen_ball,
    ⟨⟨hPast, hFut⟩, mem_ball_self (mul_pos hR ha)⟩, ?_, ?_⟩
  · exact Ioo_subset_Ioo (by linarith only [hz.1, hzt, hTime]) ht₀
  · intro w hw
    have hTop : w.1 < t₀ := by
      by_cases h : t₀ = 0
      · rw [h]
        exact hw.1.1.2
      · have ht : w.1 < T := hw.2.1.2
        simpa only [T, h, ite_false] using ht
    exact ⟨⟨hw.2.1.1, hTop⟩, hw.1.2.1, hw.2.2⟩

/-- Each point of a closed inner patch has a relative neighborhood covered
by a single genuine sharp estimate. Geometry and its bound are fixed before
the kernel and weak data, including at the terminal time. -/
theorem sharp_inner_patch_local_cover_exists
    {d : ℕ} {s α σ lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hα : 0 < α) (hαs : α < s) (hσ : 0 < σ) (hσs : σ < s)
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    {q r : ℝ≥0∞} (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hGap : (d : ℝ) * invExponent r + 2 * s * invExponent q < s)
    (Ω : Set (Space d)) (hΩ : IsC1AlphaDomain α Ω)
    {η : ℝ} (hη : 0 < η) (hη₁ : η < 1) :
    let J := Ioo (-1 : ℝ) 0
    let A := cylinder s Ω η
    ∀ z ∈ closure A, ∃ (W P : Set (SpaceTime d)) (C : ℝ),
      IsOpen W ∧ z ∈ W ∧ A ∩ W ⊆ P ∧ 0 < C ∧
      ∀ K : Kernel d, IsEllipticKernel s lower upper K →
        IsHolderKernelOn s σ upper (J ×ˢ univ) K →
      ∀ (u f : SpaceTime d → ℝ),
        let B := Ω ∩ ball (0 : Space d) 1
        let M := eLpNorm u ∞ (volume.restrict (J ×ˢ univ))
        let F := mixedLpNorm q r J B f
        let N := M.toReal + F.toReal
        IsWeakSolution s K J B u f →
        u =ᵐ[volume.restrict (J ×ˢ (ball (0 : Space d) 1 \ Ω))] 0 →
        M < ∞ → F < ∞ →
        ∃ v : SpaceTime d → ℝ,
          IsContinuousRepresentativeOn P u v ∧ ContinuousOn v (closure P) ∧
          parabolicHolderNorm s s (closure P) v ≤ ENNReal.ofReal (C * N) ∧
          (z.2 ∈ frontier Ω → v z = 0) := by
  intro J A
  have hs₂ : 0 < 2 * s := by positivity
  have hd : 0 < d := by exact_mod_cast hs₂.trans hds
  let a := η ^ (2 * s)
  have ha : a < 1 := Real.rpow_lt_one hη.le hη₁ hs₂
  let b := (1 - a) ^ (2 * s)⁻¹
  have hb : 0 < b := Real.rpow_pos_of_pos (sub_pos.mpr ha) _
  have hbPow : b ^ (2 * s) = 1 - a := Real.rpow_inv_rpow (sub_nonneg.mpr ha.le) hs₂.ne'
  let E := frontier Ω ∩ closedBall (0 : Space d) η
  have hE : IsCompact E := (isCompact_closedBall _ _).of_isClosed_subset
    (isClosed_frontier.inter isClosed_closedBall) inter_subset_right
  obtain ⟨Rgeo, hRgeo, hCaps⟩ := DomainClosing.compact_patch_affine_auxiliary_cap_exists
    hd hα (hαs.trans hs₁).le hΩ hE inter_subset_left
  let R₀ := min ((1 - η) / 2) (min Rgeo b)
  have hR₀ : 0 < R₀ := lt_min (half_pos (sub_pos.mpr hη₁)) (lt_min hRgeo hb)
  have hR₀geo : R₀ ≤ Rgeo := (min_le_right _ _).trans (min_le_left _ _)
  have hR₀b : R₀ ≤ b := (min_le_right _ _).trans (min_le_right _ _)
  have hR₀small : R₀ ≤ (1 - η) / 2 := min_le_left _ _
  have hGeom (z : SpaceTime d) (hz : z ∈ closure A) :
      z.1 ∈ Icc (-a) 0 ∧ z.2 ∈ closure Ω ∧ z.2 ∈ closedBall (0 : Space d) η := by
    apply closure_minimal (t := Icc (-a) 0 ×ˢ (closure Ω ∩ closedBall (0 : Space d) η)) _ _ hz
    · exact Set.prod_mono (fun _ ht => ⟨ht.1.le, ht.2.le⟩)
        (inter_subset_inter subset_closure ball_subset_closedBall)
    · exact isClosed_Icc.prod (isClosed_closure.inter isClosed_closedBall)
  have hRfit (z : SpaceTime d) (hz : z ∈ closure A) (R : ℝ) (hR : 0 < R) (hRR : R ≤ R₀) :
      R ≤ 1 ∧ R ^ (2 * s) ≤ 1 - a ∧ ball z.2 R ⊆ ball (0 : Space d) 1 := by
    have hRbuffer : R ≤ (1 - η) / 2 := hRR.trans hR₀small
    refine ⟨hRbuffer.trans (by linarith only [hη]),
      (Real.rpow_le_rpow hR.le (hRR.trans hR₀b) hs₂.le).trans_eq hbPow, ?_⟩
    apply ball_subset_of_center_distance
    have hx := mem_closedBall.mp (hGeom z hz).2.2
    rw [dist_eq_norm] at hx
    linarith only [hx, hRbuffer, hη₁]
  obtain ⟨Ci, hCi, hInt⟩ := sharp_interior_holder_at_physical_cap_exists
    hs hs₁ hds hσ hσs hlower hupper hq hr hGap
  intro z hz
  obtain ⟨ht, hxC, hxB⟩ := hGeom z hz
  by_cases hx : z.2 ∈ Ω
  · obtain ⟨ε, hε, hεΩ⟩ := Metric.isOpen_iff.mp hΩ.1 z.2 hx
    let R := min R₀ ε
    have hR : 0 < R := lt_min hR₀ hε
    obtain ⟨hR₁, hTime, hB⟩ := hRfit z hz R hR (min_le_left _ _)
    have hBall : ball z.2 R ⊆ Ω ∩ ball 0 1 :=
      subset_inter ((ball_subset_ball (min_le_right _ _)).trans hεΩ) hB
    obtain ⟨t₀, W, hW, hzW, hIJ, hFit⟩ := backward_window_at_inner_patch_point
      hR (a := 1 / 2) (by norm_num) hTime Ω z ht
    let P := centeredCylinder s (univ : Set (Space d)) t₀ z.2 (R * (1 / 2))
    have hSub : A ∩ W ⊆ P := hFit.trans
      (Set.prod_mono le_rfl (inter_subset_inter_left _ (subset_univ _)))
    refine ⟨W, P, Ci * R ^ (-s), hW, hzW, hSub, mul_pos hCi (Real.rpow_pos_of_pos hR _), ?_⟩
    intro K hK hKH u f B M F N hu huZero hM hF
    obtain ⟨v, hv, hvC, hvN⟩ :=
      hInt Ω hΩ.1 t₀ z.2 R hR hR₁ hIJ hBall K hK hKH u f hu huZero hM hF
    refine ⟨v, hv, hvC, hvN, ?_⟩
    intro hFront
    rw [hΩ.1.frontier_eq] at hFront
    exact (hFront.2 hx).elim
  · have hxFront : z.2 ∈ frontier Ω := by rw [hΩ.1.frontier_eq]; exact ⟨hxC, hx⟩
    obtain ⟨O, _, _, D, hD, hIn, hOut, _⟩ := hCaps z.2 ⟨hxFront, hxB⟩ R₀ hR₀ hR₀geo
    obtain ⟨hR₁, hTime, hB⟩ := hRfit z hz R₀ hR₀ le_rfl
    obtain ⟨C, hC, hBoundary⟩ := sharp_boundary_holder_at_physical_cap_exists
      hs hs₁ hds hα hαs hσ hσs hlower hupper hq hr hGap Ω D hΩ hD z.2 hxFront R₀
      hR₀ hR₁ O hIn hOut hB
    obtain ⟨t₀, W, hW, hzW, hIJ, hFit⟩ := backward_window_at_inner_patch_point
      hR₀ (a := 1 / 16) (by norm_num) hTime Ω z ht
    refine ⟨W, centeredCylinder s Ω t₀ z.2 (R₀ * (1 / 16)), C, hW, hzW, hFit, hC, ?_⟩
    intro K hK hKH u f B M F N hu huZero hM hF
    obtain ⟨v, hv, hvC, hvN, hGrowth⟩ := hBoundary t₀ hIJ K hK hKH u f hu huZero hM hF
    refine ⟨v, hv, hvC, hvN, ?_⟩
    intro hFront
    have hzP : z ∈ closure (centeredCylinder s Ω t₀ z.2 (R₀ * (1 / 16))) :=
      closure_mono hFit (closure_inter_open_subset_closure_inter hW ⟨hz, hzW⟩)
    have h := hGrowth z hzP
    rw [boundaryDistance_zero_of_frontier hFront, Real.zero_rpow hs.ne', mul_zero] at h
    exact abs_eq_zero.mp (le_antisymm h (abs_nonneg _))

/-- A physical-coordinate cover and local Hölder estimates on the half-patch. -/
theorem sharp_half_patch_local_cover_exists
    {d : ℕ} {s α σ lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hα : 0 < α) (hαs : α < s) (hσ : 0 < σ) (hσs : σ < s)
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    {q r : ℝ≥0∞} (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hGap : (d : ℝ) * invExponent r + 2 * s * invExponent q < s)
    (Ω : Set (Space d)) (hΩ : IsC1AlphaDomain α Ω) :
    let J := Ioo (-1 : ℝ) 0
    let A := cylinder s Ω (1 / 2)
    ∀ z ∈ closure A, ∃ (W P : Set (SpaceTime d)) (C : ℝ),
      IsOpen W ∧ z ∈ W ∧ A ∩ W ⊆ P ∧ 0 < C ∧
      ∀ K : Kernel d, IsEllipticKernel s lower upper K →
        IsHolderKernelOn s σ upper (J ×ˢ univ) K →
      ∀ (u f : SpaceTime d → ℝ),
        let B := Ω ∩ ball (0 : Space d) 1
        let M := eLpNorm u ∞ (volume.restrict (J ×ˢ univ))
        let F := mixedLpNorm q r J B f
        let N := M.toReal + F.toReal
        IsWeakSolution s K J B u f →
        u =ᵐ[volume.restrict (J ×ˢ (ball (0 : Space d) 1 \ Ω))] 0 →
        M < ∞ → F < ∞ →
        ∃ v : SpaceTime d → ℝ,
          IsContinuousRepresentativeOn P u v ∧ ContinuousOn v (closure P) ∧
          parabolicHolderNorm s s (closure P) v ≤ ENNReal.ofReal (C * N) := by
  intro J A z hz
  obtain ⟨W, P, C, hW, hzW, hFit, hC, h⟩ := sharp_inner_patch_local_cover_exists
    hs hs₁ hds hα hαs hσ hσs hlower hupper hq hr hGap Ω hΩ
    (η := 1 / 2) (by norm_num) (by norm_num) z hz
  refine ⟨W, P, C, hW, hzW, hFit, hC, ?_⟩
  intro K hK hKH u f B M F N hu hZero hM hF
  obtain ⟨v, hv, hvC, hvN, _⟩ := h K hK hKH u f hu hZero hM hF
  exact ⟨v, hv, hvC, hvN⟩

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic

end
