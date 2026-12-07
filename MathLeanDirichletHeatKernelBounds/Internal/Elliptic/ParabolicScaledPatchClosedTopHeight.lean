/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.ParabolicScaledPatchAlmostS
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.ParabolicClosedTopRepresentative
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.ParabolicClosedTopExpansion
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.UniformSmallSlopeBoundaryChart
import MathLeanDirichletHeatKernelBounds.Internal.Interior.ActualLpInterpolation

/-! The subcritical height estimate gives the same power for the
continuous representative at the terminal time. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Metric Set
open scoped ENNReal InnerProductSpace

/-- A uniform compact-patch representative reaches the actual terminal
face with the subcritical height bound. The representative preserves the
original weak equation and its almost-everywhere class on the old strip. -/
theorem parabolic_scaled_patch_closed_top_height_almost_s_exists
    {d : ℕ} (hd : 0 < d) {s lower upper α β : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (hα : 0 < α) (hβ₀ : 0 < β) (hβ : β < s)
    (Ω : Set (Space d)) (hΩ : IsC1AlphaDomain α Ω)
    (E : Set (Space d)) (hE : IsCompact E) (hEfront : E ⊆ frontier Ω) :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ δ ≤ 1 / 2 ∧
      ∀ c ∈ E, ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 →
      let D := {x : Space d | c + ρ • x ∈ Ω}
      ∀ (K : Space d → Space d → ℝ≥0∞),
        IsEllipticKernel s lower upper (fun _ : ℝ => K) →
        (∀ x y a, K (x + a) (y + a) = K x y) →
      ∀ (u f : SpaceTime d → ℝ),
        let I := Ioo (-1 : ℝ) 0
        let B := ball (0 : Space d) 1
        let Q := Ioc (-(δ ^ (2 * s))) 0 ×ˢ ball (0 : Space d) δ
        IsWeakSolution s (fun _ => K) I (D ∩ B) u f →
        u =ᵐ[volume.restrict (I ×ˢ (B \ D))] 0 →
        (∀ᵐ z ∂volume.restrict (I ×ˢ univ), |u z| ≤ 1) →
        (∀ᵐ z ∂volume.restrict (I ×ˢ (D ∩ B)), |f z| ≤ 1) →
        ∃ v : SpaceTime d → ℝ,
          u =ᵐ[volume.restrict (I ×ˢ univ)] v ∧
          IsWeakSolution s (fun _ => K) I (D ∩ B) v f ∧
          ContinuousOn v Q ∧ (∀ z ∈ Q, z.2 ∉ D → v z = 0) ∧
          ∀ z ∈ Q, |v z| ≤ C * (max ‖z.2‖ (|z.1| ^ (2 * s)⁻¹)) ^ β := by
  obtain ⟨C, hC, hHeight⟩ := parabolic_scaled_patch_boundary_height_almost_s_exists
    hd hs hs₁ hds hlower hupper hα hβ₀ hβ Ω hΩ E hE hEfront
  obtain ⟨R₀, hR₀, hR₁, hCharts⟩ :=
    DomainClosing.compact_patch_uniform_small_slope_dilation hΩ hα hE hEfront
  obtain ⟨δ, hδ, hδHalf, hRep⟩ := parabolic_bounded_closed_top_representative_of_chart_exists
    hd hs hs₁ hds hlower hupper hR₀ hR₁
  refine ⟨C, δ, hC, hδ, hδHalf, ?_⟩
  intro c hc ρ hρ hρ₁ D K hK hTrans u f I B Q hWeak hZero hBound hSource
  have hOpen : IsOpen D := hΩ.1.preimage (continuous_const.add (continuous_id.const_smul ρ))
  have hFront : (0 : Space d) ∈ frontier D := by
    let F := (Homeomorph.smulOfNeZero ρ hρ.ne').trans (Homeomorph.addLeft c)
    change (0 : Space d) ∈ frontier (F ⁻¹' Ω)
    rw [← F.preimage_frontier]
    simpa [F] using hEfront hc
  obtain ⟨_, _, ν, hν, g, hg₀, hgLip, hg⟩ :=
    hCharts c hc (ρ * R₀) (mul_pos hρ hR₀) (mul_le_of_le_one_left hR₀.le hρ₁)
  have hGraph (x : Space d) (hx : x ∈ ball 0 1) :
      (0 : Space d) + R₀ • x ∈ D ↔ g x < inner ℝ x ν := by
    change c + ρ • ((0 : Space d) + R₀ • x) ∈ Ω ↔ _
    simpa only [zero_add, smul_smul, mem_preimage] using hg x hx
  obtain ⟨v, hEq, hCont, hZeroV, hWeakV⟩ := hRep D hOpen hFront ν hν g hg₀ hgLip hGraph
    K hK hTrans u f hWeak hZero hBound hSource
  refine ⟨v, hEq, hWeakV, hCont, hZeroV, ?_⟩
  apply parabolic_closed_top_pointwise_power_of_ae_cylinders hs hβ₀ hδ v hCont
  intro r hr hrδ
  have hr₁ : r < 1 := hrδ.trans_lt (hδHalf.trans_lt (by norm_num))
  have hNorm := hHeight c hc ρ hρ hρ₁ K hK hTrans u f hWeak hZero hBound hSource r hr hr₁
  let Qr := Ioo (-(r ^ (2 * s))) 0 ×ˢ ball (0 : Space d) r
  have hQ : Qr ⊆ I ×ˢ (univ : Set (Space d)) := prod_mono
    (Ioo_subset_Ioo_left (neg_le_neg (Real.rpow_le_one hr.le hr₁.le (by positivity))))
    (subset_univ _)
  have hNorm' : eLpNorm u ∞ (volume.restrict Qr) ≤ ENNReal.ofReal (C * r ^ β) := by
    simpa only [Qr, cylinder, univ_inter] using hNorm
  have hFin := hNorm'.trans_lt ENNReal.ofReal_lt_top
  have haeb := Interior.ae_abs_le_eLpNorm_top_toReal (volume.restrict Qr) u hFin
  have hReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hNorm'
  rw [ENNReal.toReal_ofReal (mul_nonneg hC.le (Real.rpow_nonneg hr.le _))] at hReal
  filter_upwards [haeb, ae_restrict_of_ae_restrict_of_subset hQ hEq] with z hz heq
  rw [← heq]
  exact hz.trans hReal

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic
