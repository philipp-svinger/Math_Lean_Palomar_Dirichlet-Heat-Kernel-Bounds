/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.SharpBoundaryGrowthOnFixedCap
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.SharpBoundaryCampanato
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.EighthPatchCampanatoHolder
import MathLeanDirichletHeatKernelBounds.Internal.Interior.ActualLpInterpolation

/-! Sharp boundary Hölder regularity on a fixed cap for the global kernel condition. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Metric Set
open scoped ENNReal

/-- The sharp boundary estimate on a smaller original patch with a supplied
fixed cap. The representative preserves the actual weak data and has sharp
growth through the boundary and terminal face. -/
theorem sharp_boundary_holder_on_closed_fixed_cap_exists
    {d : ℕ} {s α σ lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hα : 0 < α) (hαs : α < s) (hσ : 0 < σ) (hσs : σ < s)
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    {q r : ℝ≥0∞} (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hGap : (d : ℝ) * invExponent r + 2 * s * invExponent q < s)
    (Ω D : Set (Space d)) (hΩ : IsC1AlphaDomain α Ω) (hD : IsC1AlphaDomain α D)
    (h₀ : (0 : Space d) ∈ frontier Ω) (hIn : Ω ∩ ball 0 1 ⊆ D) (hOut : D ⊆ Ω ∩ ball 0 2) :
    ∃ C : ℝ, 0 < C ∧
      let J := Ioo (-1 : ℝ) 0
      let A := cylinder s Ω (1 / 16)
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
        ∃ v : SpaceTime d → ℝ, IsContinuousRepresentativeOn A u v ∧ ContinuousOn v (closure A) ∧
          parabolicHolderNorm s s (closure A) v ≤ ENNReal.ofReal (C * N) ∧
          ∀ z ∈ closure A, |v z| ≤ C * N * boundaryDistance Ω z.2 ^ s := by
  have hs₂ : 0 < 2 * s := by positivity
  have hd : 0 < d := by exact_mod_cast (hs₂.trans hds)
  have hΩc : Ωᶜ.Nonempty := by
    have h := h₀
    rw [hΩ.1.frontier_eq] at h
    exact ⟨0, h.2⟩
  obtain ⟨A₀, hA₀, hGrowth⟩ := sharp_boundary_growth_on_fixed_cap_exists
    hs hs₁ hds hα hαs hσ hσs hlower hupper hq hr hGap Ω D hΩ hD h₀ hIn hOut
  obtain ⟨B₀, R, hB₀, hR, hOsc⟩ := sharp_boundary_campanato_on_sixteenth_patch_exists
    hs hs₁ hds hσ hσs hlower hupper hA₀ hq hr hGap
  obtain ⟨E, hE, hEmbed⟩ := campanato_holder_on_closed_origin_patch_exists
    (inner := 1 / 16) (outer := 1 / 8) hd hs hs hs₁ (by linarith only [hs])
    hα hR (by norm_num) (by norm_num) Ω hΩ hΩc
  let V := (volume : Measure (Space d)).real (ball 0 1)
  have hV : 0 < V := unit_ball_volume_real_pos hd
  let C := A₀ + E * (B₀ + V)
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro J A K hK hKH u f B M F N hu huZero hM hF
  obtain ⟨hPower, U, hU, hGrowthU⟩ := hGrowth K hK hKH u f hu huZero hM hF
  let P := cylinder s Ω (1 / 8)
  have hP_J : P ⊆ J ×ˢ (univ : Set (Space d)) := by
    intro z hz
    have h := hz.1.1
    have hPow : (1 / 8 : ℝ) ^ (2 * s) < 1 :=
      Real.rpow_lt_one (by norm_num) (by norm_num) hs₂
    exact ⟨⟨by linarith only [h, hPow], hz.1.2⟩, mem_univ _⟩
  have hHeight := Interior.ae_abs_le_eLpNorm_top_toReal (volume.restrict (J ×ˢ univ)) u hM
  have hMeas := hu.2.2.2.1.mono_measure (Measure.restrict_mono hP_J le_rfl)
  have hM₀ : 0 ≤ M.toReal := ENNReal.toReal_nonneg
  have hN : 0 ≤ N := add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  have hEq : centeredCylinder s Ω 0 0 (1 / 8) = P := centeredCylinder_zero_eq s Ω (1 / 8)
  obtain ⟨hInt, hMass⟩ := cylinder_abs_mass_le_of_ae_height hd s 0 0
    (show (0 : ℝ) < 1 / 8 by norm_num) Ω u
    (by simpa only [hEq] using hMeas) hM₀
    (by rw [hEq]; exact ae_restrict_of_ae_restrict_of_subset hP_J hHeight)
  rw [hEq] at hInt hMass
  have hPmass : (∫ z in P, |u z|) ≤ V * N := by
    refine hMass.trans ((mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hV.le
      (Real.rpow_le_one (by norm_num) (by norm_num)
        (show 0 ≤ (d : ℝ) + 2 * s by positivity))) hM₀).trans ?_)
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right ENNReal.toReal_nonneg) hV.le
  obtain ⟨v, hv, hvCont, hvNorm⟩ := hEmbed u (B₀ * N) (V * N)
    (mul_nonneg hB₀.le hN) (mul_nonneg hV.le hN) hInt hPmass
    (hOsc Ω hΩ.1 h₀ K hK hKH u f hu hM hF hPower)
  have hBound : E * (B₀ * N + V * N) ≤ C * N := by
    calc
      _ = (E * (B₀ + V)) * N := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hA₀.le) hN
  refine ⟨v, hv, hvCont, hvNorm.trans (ENNReal.ofReal_le_ofReal hBound), ?_⟩
  have hAP : A ⊆ P := by
    change cylinder s Ω (1 / 16) ⊆ cylinder s Ω (1 / 8)
    rw [← centeredCylinder_zero_eq s Ω (1 / 16), ← centeredCylinder_zero_eq s Ω (1 / 8)]
    exact centeredCylinder_mono hs (by norm_num) (by norm_num)
  have hAOpen : IsOpen A := isOpen_Ioo.prod (hΩ.1.inter isOpen_ball)
  have hUEq : u =ᵐ[volume.restrict A] U := ae_restrict_of_ae_restrict_of_subset hAP hU.2
  have hEqOn := Measure.eqOn_open_of_ae_eq (hv.2.symm.trans hUEq)
    hAOpen hv.1 (hU.1.mono hAP)
  have hClosed (z : SpaceTime d) (hz : z ∈ A) : |v z| ≤ C * N * boundaryDistance Ω z.2 ^ s := by
    rw [hEqOn hz]
    exact (hGrowthU z (hAP hz)).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hN)
      (Real.rpow_nonneg (boundaryDistance_nonneg _ _) _))
  have hδ : Continuous (fun z : SpaceTime d => boundaryDistance Ω z.2 ^ s) :=
    (Real.continuous_rpow_const hs.le).comp ((continuous_infDist_pt Ωᶜ).comp continuous_snd)
  exact fun z hz => le_on_closure hClosed hvCont.abs (continuous_const.mul hδ).continuousOn hz

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic

end
