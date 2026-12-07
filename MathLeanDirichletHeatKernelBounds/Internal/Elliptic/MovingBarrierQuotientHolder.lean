/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.MovingBarrierQuotientCampanato
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.EighthPatchCampanatoHolder

/-! The actual moving quotient has a Hölder representative on the closed eighth patch. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Metric Set
open Variational.Applications
open scoped ENNReal

/-- The moving-quotient estimate on the supplied fixed cap. The barrier at
each space-time point is the actual solution for the frozen kernel and the
common separated datum. The original weak quotient has one Hölder
representative on the closure, including the terminal face. -/
theorem moving_frozen_barrier_quotient_holder_on_fixed_cap_exists
    {d : ℕ} {s α σ β lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hα : 0 < α) (hαs : α < s) (hβ : 0 < β) (hβσ : β < σ) (hσs : σ < s)
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    {q r : ℝ≥0∞} (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hβk : β ≤ s - ((d : ℝ) * invExponent r + 2 * s * invExponent q))
    (Ω D : Set (Space d)) (hΩ : IsC1AlphaDomain α Ω) (hD : IsC1AlphaDomain α D)
    (h₀ : (0 : Space d) ∈ frontier Ω) (hIn : Ω ∩ ball 0 1 ⊆ D) (hOut : D ⊆ Ω ∩ ball 0 2) :
    ∃ (g : Space d → ℝ) (b H C : ℝ), 0 < b ∧ 0 < H ∧ 0 < C ∧
      ContDiff ℝ (↑(⊤ : ℕ∞)) g ∧ HasCompactSupport g ∧
      tsupport g ⊆ {x | 4 < ‖x‖ ∧ ‖x‖ < 5} ∧
      (∀ x y, ‖x‖ = ‖y‖ → g x = g y) ∧ (∀ x, 0 ≤ g x ∧ g x ≤ 1) ∧ g ≠ 0 ∧
      let J := Ioo (-1 : ℝ) 0
      let A := cylinder s Ω (1 / 8)
      ∀ K : Kernel d, IsEllipticKernel s lower upper K →
        IsHolderKernelOn s σ upper (J ×ˢ univ) K →
      ∃ ψ : SpaceTime d → Space d → ℝ,
        (∀ z, MemHs s (ψ z) ∧ Continuous (ψ z) ∧ (∀ x ∉ D, ψ z x = g x) ∧
          (∀ x ∈ ball (0 : Space d) 3 \ D, ψ z x = 0) ∧
          (∀ x, 0 ≤ ψ z x ∧ ψ z x ≤ 1) ∧
          (∀ w : HsZero d s D,
            energyForm (frozenKernel K z.1 z.2) 0 (ψ z) (Hs.toL2 s (w : Hs d s)) = 0) ∧
          (∀ v : Space d → ℝ, MemHs s v → v =ᵐ[volume.restrict Dᶜ] g →
            (∀ w : HsZero d s D,
              energyForm (frozenKernel K z.1 z.2) 0 v (Hs.toL2 s (w : Hs d s)) = 0) →
            v =ᵐ[volume] ψ z) ∧
          (∀ x y, |ψ z x - ψ z y| ≤ H * ‖x - y‖ ^ s) ∧
          (∀ x ∈ Ω ∩ ball (0 : Space d) (1 / 4),
            b * boundaryDistance Ω x ^ s ≤ ψ z x ∧ ψ z x ≤ H * boundaryDistance Ω x ^ s)) ∧
        ContinuousOn (fun z => ψ z z.2) (cylinder s Ω (1 / 4)) ∧
        ∀ (u f : SpaceTime d → ℝ),
          let B := Ω ∩ ball (0 : Space d) 1
          let M := eLpNorm u ∞ (volume.restrict (J ×ˢ univ))
          let F := mixedLpNorm q r J B f
          IsWeakSolution s K J B u f →
          u =ᵐ[volume.restrict (J ×ˢ (ball (0 : Space d) 1 \ Ω))] 0 →
          M < ∞ → F < ∞ →
          ∃ v : SpaceTime d → ℝ, IsContinuousRepresentativeOn A (fun z => u z / ψ z z.2) v ∧
            ContinuousOn v (closure A) ∧ parabolicHolderNorm s β (closure A) v ≤
              ENNReal.ofReal (C * (M.toReal + F.toReal)) := by
  have hd : 0 < d := by exact_mod_cast (lt_trans (show 0 < 2 * s by positivity) hds)
  have hΩc : Ωᶜ.Nonempty := by
    have h := h₀
    rw [hΩ.1.frontier_eq] at h
    exact ⟨0, h.2⟩
  have hβs : β < s := hβσ.trans hσs
  obtain ⟨g, b, H, A₀, R, hb, hH, hA₀, hR, _, hg, hgComp, hgSupp, hgRad, hgRange, hgNZ, hFamily⟩ :=
    moving_frozen_barrier_quotient_campanato_on_fixed_cap_exists hs hs₁ hds hα hαs
      hβ hβσ hσs hlower hupper hq hr hβk Ω D hΩ hD h₀ hIn hOut
  obtain ⟨B₀, hB₀, hEmbed⟩ := campanato_holder_on_closed_eighth_patch_exists hd hs hβ
    (hβs.trans hs₁) (hβs.trans (by linarith only [hs])) hα hR Ω hΩ hΩc
  let C := 2 * B₀ * A₀
  refine ⟨g, b, H, C, hb, hH, by dsimp only [C]; positivity,
    hg, hgComp, hgSupp, hgRad, hgRange, hgNZ, ?_⟩
  intro J A K hK hKH
  obtain ⟨ψ, hψ, hCont, hCamp⟩ := hFamily K hK hKH
  refine ⟨ψ, hψ, hCont, ?_⟩
  intro u f B M F hu huZero hM hF
  let N := M.toReal + F.toReal
  have hN : 0 ≤ N := add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  have hAN : 0 ≤ A₀ * N := mul_nonneg hA₀.le hN
  obtain ⟨hInt, hMass, hOsc⟩ := hCamp u f hu huZero hM hF
  obtain ⟨v, hv, hvCont, hNorm⟩ :=
    hEmbed (fun z => u z / ψ z z.2) (A₀ * N) (A₀ * N) hAN hAN hInt hMass
      (fun z hz ρ hρ hρR => (hOsc z hz ρ hρ hρR).2)
  refine ⟨v, hv, hvCont, hNorm.trans_eq (congrArg ENNReal.ofReal ?_)⟩
  dsimp only [C, N]
  ring

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic

end
