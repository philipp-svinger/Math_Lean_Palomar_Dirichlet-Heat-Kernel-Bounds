/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Interface.Definitions
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.CurvedParabolicPhysicalHolder
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.UniformSmallSlopeBoundaryChart
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.SubcriticalGrowthWeightedTail
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.MeasureBasics

/-! One representative of the original bounded parabolic solution on
a common neighborhood of the boundary center and terminal time. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Metric Set
open scoped ENNReal InnerProductSpace Topology

/-- The bounded parabolic weak problem supplies a continuous closed-top
representative on a cap whose radius is uniform over the kernel and
the bounded data. The representative agrees globally almost everywhere
throughout the original open time strip. -/
theorem parabolic_bounded_closed_top_representative_of_chart_exists
    {d : ℕ} {s lower upper : ℝ}
    (hd : 0 < d) (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    {R₀ : ℝ} (hR₀ : 0 < R₀) (hR₁ : R₀ ≤ 1) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧
      ∀ (Ω : Set (Space d)), IsOpen Ω → (0 : Space d) ∈ frontier Ω →
      ∀ (ν : Space d), ‖ν‖ = 1 →
      ∀ (g : Space d → ℝ), g 0 = 0 → LipschitzOnWith (1 / 32) g (ball 0 1) →
      (∀ x ∈ ball (0 : Space d) 1, (0 : Space d) + R₀ • x ∈ Ω ↔ g x < inner ℝ x ν) →
      ∀ (K : Space d → Space d → ℝ≥0∞),
        IsEllipticKernel s lower upper (fun _ : ℝ => K) →
        (∀ x y a, K (x + a) (y + a) = K x y) →
      ∀ (u f : SpaceTime d → ℝ),
      let J := Ioo (-1 : ℝ) 0
      let B := ball (0 : Space d) 1
      IsWeakSolution s (fun _ => K) J (Ω ∩ B) u f →
      u =ᵐ[volume.restrict (J ×ˢ (B \ Ω))] 0 →
      (∀ᵐ z ∂(volume.restrict (J ×ˢ univ)), |u z| ≤ 1) →
      (∀ᵐ z ∂(volume.restrict (J ×ˢ (Ω ∩ B))), |f z| ≤ 1) →
      ∃ U : SpaceTime d → ℝ, u =ᵐ[volume.restrict (J ×ˢ univ)] U ∧
        ContinuousOn U (Ioc (-(δ ^ (2 * s))) 0 ×ˢ ball (0 : Space d) δ) ∧
        (∀ z ∈ Ioc (-(δ ^ (2 * s))) 0 ×ˢ ball (0 : Space d) δ, z.2 ∉ Ω → U z = 0) ∧
        IsWeakSolution s (fun _ => K) J (Ω ∩ B) U f := by
  classical
  have h2s : 0 < 2 * s := by positivity
  have hPow : 0 < R₀ ^ (2 * s) := Real.rpow_pos_of_pos hR₀ _
  let ρ := ((1 / 4 : ℝ) * R₀ ^ (2 * s)) ^ (2 * s)⁻¹
  let δ := min (R₀ / 32) ρ
  have hρ : 0 < ρ := Real.rpow_pos_of_pos (by positivity) _
  have hδ : 0 < δ := lt_min (div_pos hR₀ (by norm_num)) hρ
  have hδ₁ : δ ≤ 1 / 2 := (min_le_left _ _).trans (by linarith only [hR₁])
  have hδPower : δ ^ (2 * s) ≤ (1 / 4 : ℝ) * R₀ ^ (2 * s) :=
    (Real.rpow_le_rpow hδ.le (min_le_right _ _) h2s.le).trans_eq
      (Real.rpow_inv_rpow (by positivity) h2s.ne')
  obtain ⟨κ, C, _, _, _, hHolder⟩ :=
    parabolic_boundary_holder_on_physical_graph_exists (d := d) hs hs₁ hds hlower hupper
  let w₀ (_ : Space d) := (1 : ℝ)
  have hWT : weightedTailNorm s w₀ < ⊤ :=
    weightedTailNorm_lt_top_of_ae_subcritical_growth hd s 0 1 hs le_rfl h2s zero_le_one
      aemeasurable_const (Eventually.of_forall fun _ => by simp [w₀])
  let T := (weightedTailNorm s w₀).toReal
  refine ⟨δ, hδ, hδ₁, ?_⟩
  intro Ω hΩ h₀ ν hν g hg₀ hgLip hgGraph K hK hTrans u f J B hWeak hZero hBound hF
  let I := Ioo (-(R₀ ^ (2 * s))) (0 : ℝ)
  let D := Ω ∩ ball (0 : Space d) R₀
  have hI : I ⊆ J := Ioo_subset_Ioo_left (neg_le_neg (Real.rpow_le_one hR₀.le hR₁ h2s.le))
  have hD : D ⊆ Ω ∩ B := inter_subset_inter_right Ω (ball_subset_ball hR₁)
  have hWeak' := IsWeakSolution.restrict_time s (fun _ => K) J I D u f
    (IsWeakSolution.restrict_space s (fun _ => K) J (Ω ∩ B) D u f hWeak
      (hΩ.inter isOpen_ball) hD) isOpen_Ioo hI
  have hZero' : u =ᵐ[volume.restrict (I ×ˢ (ball (0 : Space d) R₀ \ Ω))] 0 :=
    ae_restrict_of_ae_restrict_of_subset
      (Set.prod_mono hI (sdiff_subset_sdiff_left (ball_subset_ball hR₁))) hZero
  have hF' := ae_restrict_of_ae_restrict_of_subset (Set.prod_mono hI hD) hF
  have hHeight := ae_restrict_of_ae_restrict_of_subset
    (Set.prod_mono hI (subset_univ (ball (0 : Space d) (R₀ * (3 / 4))))) hBound
  have hTail : ∀ᵐ t ∂(volume : Measure ℝ).restrict I,
      weightedTailNorm s (fun x => u (t, x)) ≤ ENNReal.ofReal T := by
    have h := ae_slices_of_ae_spacetime_restrict
      (ae_restrict_of_ae_restrict_of_subset (Set.prod_mono_left hI) hBound)
    filter_upwards [h] with t ht
    rw [show ENNReal.ofReal T = weightedTailNorm s w₀ from ENNReal.ofReal_toReal hWT.ne]
    unfold weightedTailNorm
    apply lintegral_mono_ae
    rw [Measure.restrict_univ] at ht
    filter_upwards [ht] with x hx
    exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
      (by simpa only [w₀, abs_one] using hx) (by positivity))
  have hgGraph' (x : Space d) (hx : x ∈ ball 0 1) :
      (0 : Space d) + R₀ • x ∈ Ω ↔ g x < inner ℝ x ν := hgGraph x hx
  obtain ⟨v, hv, hvAE, hvZero, _, _⟩ :=
    hHolder K hK hTrans Ω hΩ 0 h₀ 0 R₀ hR₀ ν hν g hg₀ hgLip hgGraph'
      u f (by simpa only [zero_sub] using hWeak') (by simpa only [zero_sub] using hZero')
      1 T 1 zero_le_one ENNReal.toReal_nonneg zero_le_one
      (by simpa only [zero_sub] using hHeight) (by simpa only [zero_sub] using hTail)
      (by simpa only [zero_sub] using hF')
  let S := Ioc (0 - (1 / 4 : ℝ) * R₀ ^ (2 * s)) 0 ×ˢ ball (0 : Space d) (R₀ / 32)
  have hS : MeasurableSet S := measurableSet_Ioc.prod measurableSet_ball
  let U := S.piecewise v u
  have hAE : u =ᵐ[volume.restrict (J ×ˢ univ)] U := by
    have hvAE' : ∀ᵐ z ∂(volume : Measure (SpaceTime d)), z ∈ S → u z = v z :=
      (ae_restrict_iff' hS).mp hvAE
    filter_upwards [ae_restrict_of_ae hvAE'] with z hz
    by_cases h : z ∈ S
    · exact (hz h).trans (piecewise_eq_of_mem S v u h).symm
    · exact (piecewise_eq_of_notMem S v u h).symm
  have hSub : Ioc (-(δ ^ (2 * s))) 0 ×ˢ ball (0 : Space d) δ ⊆ S :=
    Set.prod_mono (Ioc_subset_Ioc_left (by linarith only [hδPower]))
      (ball_subset_ball (min_le_left _ _))
  have hU : EqOn U v S := fun _ hx => piecewise_eq_of_mem S v u hx
  refine ⟨U, hAE, (hv.congr hU).mono hSub, ?_, ?_⟩
  · intro z hz hx
    exact (hU (hSub hz)).trans (hvZero z (hSub hz) hx)
  · exact IsWeakSolution.congr_ae s (fun _ => K) J (Ω ∩ B)
      u U f f hWeak hAE EventuallyEq.rfl

/-- The bounded parabolic weak problem supplies a continuous closed-top
representative on a cap whose radius is uniform over the kernel and
the bounded data. The representative agrees globally almost everywhere
throughout the original open time strip. -/
theorem parabolic_bounded_closed_top_representative_exists
    {d : ℕ} {s lower upper α : ℝ}
    (hd : 0 < d) (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hlower : 0 < lower) (hupper : lower ≤ upper) (hα : 0 < α)
    (Ω : Set (Space d)) (hΩ : IsC1AlphaDomain α Ω) (h₀ : (0 : Space d) ∈ frontier Ω) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧
      ∀ (K : Space d → Space d → ℝ≥0∞),
        IsEllipticKernel s lower upper (fun _ : ℝ => K) →
        (∀ x y a, K (x + a) (y + a) = K x y) →
      ∀ (u f : SpaceTime d → ℝ),
      let J := Ioo (-1 : ℝ) 0
      let B := ball (0 : Space d) 1
      IsWeakSolution s (fun _ => K) J (Ω ∩ B) u f →
      u =ᵐ[volume.restrict (J ×ˢ (B \ Ω))] 0 →
      (∀ᵐ z ∂(volume.restrict (J ×ˢ univ)), |u z| ≤ 1) →
      (∀ᵐ z ∂(volume.restrict (J ×ˢ (Ω ∩ B))), |f z| ≤ 1) →
      ∃ U : SpaceTime d → ℝ, u =ᵐ[volume.restrict (J ×ˢ univ)] U ∧
        ContinuousOn U (Ioc (-(δ ^ (2 * s))) 0 ×ˢ ball (0 : Space d) δ) ∧
        (∀ z ∈ Ioc (-(δ ^ (2 * s))) 0 ×ˢ ball (0 : Space d) δ, z.2 ∉ Ω → U z = 0) ∧
        IsWeakSolution s (fun _ => K) J (Ω ∩ B) U f := by
  obtain ⟨R₀, hR₀, hR₁, hCharts⟩ :=
    DomainClosing.compact_patch_uniform_small_slope_dilation (K := {(0 : Space d)}) hΩ hα
      isCompact_singleton (singleton_subset_iff.mpr h₀)
  obtain ⟨_, _, ν, hν, g, hg₀, hgLip, hgGraph⟩ :=
    hCharts 0 (mem_singleton _) R₀ hR₀ le_rfl
  obtain ⟨δ, hδ, hδHalf, hRep⟩ :=
    parabolic_bounded_closed_top_representative_of_chart_exists
      hd hs hs₁ hds hlower hupper hR₀ hR₁
  exact ⟨δ, hδ, hδHalf, hRep Ω hΩ.1 h₀ ν hν g hg₀ hgLip hgGraph⟩

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic
